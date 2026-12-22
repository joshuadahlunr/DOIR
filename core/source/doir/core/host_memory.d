/// Comptime memory, heap, stack, and pointer `HostServices` hooks used by `doir.core.host`, backed by `doir.core.std.memory.ComptimeMemory` (`MEM-Heap`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`, `MEM-Comptime`, `IL-Memory`).
module doir.core.host_memory;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.std.memory;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;

@nogc nothrow:



// --- shared helpers ----------------------------------------------------------

private ref doir.core.evaluation.Evaluation evaluationOf(void* host) @trusted {
	assert(host !is null, "host evaluation pointer is non-null");
	return *cast(doir.core.evaluation.Evaluation*) host;
}

private ref doir.core.std.memory.ComptimeMemory memoryOf(ref doir.core.evaluation.Evaluation evaluation) @trusted {
	return evaluation.activeComptimeMemory !is null ? *evaluation.activeComptimeMemory : evaluation.comptimeMemory;
}

private const(doir.core.components.semantics.Comptime)[] argumentsOf(const(doir.core.components.semantics.Comptime)* arguments, size_t count) @trusted {
	return arguments is null ? null : arguments[0 .. count];
}

private doir.core.host.HookResult answer(doir.core.components.semantics.Comptime* result, doir.core.components.semantics.Comptime value) @trusted {
	*result = value;
	return doir.core.host.HookResult.done;
}

private doir.core.positions.Position positionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, site);
	return key is null ? doir.core.positions.end : key.at;
}

private ecrs.registry.EntityId destinationType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
	if (declared is null) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId resolved = doir.core.types.demandThrough(evaluation, declared.type);
	if (evaluation.typeHook !is null) resolved = evaluation.typeHook(evaluation.typeContext, resolved);
	return resolved;
}

private ecrs.registry.EntityId prototypeReturnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId prototype) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, prototype);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType);
	return returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type);
}

private doir.core.host.HookResult reportMemoryFault(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	const memory = &memoryOf(evaluation);
	const detail = memory.faultDetail.length != 0 ? memory.faultDetail : "MEM-Access: comptime memory violation";
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, detail, "check allocation lifetimes, pointer bounds, alignment, and writability during comptime");
	return doir.core.host.HookResult.failed;
}

private size_t pointerByteWidth(ref const doir.core.evaluation.Evaluation evaluation) {
	immutable bits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
	return cast(size_t) (bits / 8);
}

/// Reports whether `entity` refers to thread-local static or external storage (`MEM-TLS`).
package(doir.core) bool isThreadLocalEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, entity))
		return slot.role == doir.core.components.types.StaticRole.threadLocal;
	return (doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end) & doir.core.components.ast.Flags.ThreadLocal) != 0;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
/// Registers `slotEntity` in `memory` with its locality and seeds any pre-existing `StaticRelocation`s (`MEM-Static`, `O-Reloc`).
package(doir.core) bool materializeStaticSlot(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.std.memory.ComptimeMemory memory, ecrs.registry.EntityId slotEntity, ref ubyte* base, size_t depth = 0) @trusted {
	if (depth >= doir.core.limits.maxNesting || slotEntity == ecrs.registry.invalidEntity) return false;
	const existing = doir.core.std.memory.findStaticBytes(memory, slotEntity);
	if (existing.length != 0) {
		base = cast(ubyte*) existing.ptr;
		return true;
	}
	const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, slotEntity);
	if (slot is null) return false;
	immutable access = slot.role == doir.core.components.types.StaticRole.readOnly
		? doir.core.std.memory.AccessMode.readOnly : doir.core.std.memory.AccessMode.readWrite;
	immutable locality = slot.role == doir.core.components.types.StaticRole.threadLocal
		? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
	base = doir.core.std.memory.registerStatic(memory, slotEntity, fp.dynarray.slice(slot.bytes), cast(size_t) slot.sizeBytes, cast(size_t) slot.alignBytes, access, locality);
	if (base is null) return false;
	foreach (ref reloc; fp.dynarray.slice(slot.relocations)) {
		ulong targetBase;
		targetBase = 0;
		if (!resolveStaticTargetBase(evaluation, memory, reloc.target, targetBase, depth + 1)) return false;
		immutable entry = doir.core.std.memory.ComptimeRelocation(cast(size_t) reloc.offset, reloc.target, reloc.addend, cast(size_t) reloc.widthBytes);
		if (!doir.core.std.memory.seedStaticRelocation(memory, slotEntity, entry, targetBase)) return false;
	}
	return true;
}

private bool resolveStaticTargetBase(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.std.memory.ComptimeMemory memory, ecrs.registry.EntityId target, ref ulong targetBase, size_t depth) @trusted {
	if (target == ecrs.registry.invalidEntity) return false;
	if (ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, target)) {
		ubyte* subBase = null;
		if (!materializeStaticSlot(evaluation, memory, target, subBase, depth)) return false;
		targetBase = cast(ulong) cast(size_t) subBase;
		return true;
	}
	immutable locality = isThreadLocalEntity(evaluation, target)
		? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
	targetBase = doir.core.std.memory.registerSymbolicTarget(memory, target, locality);
	return targetBase != 0;
}

/// Resolves a storable scalar or pointer `Comptime` value to its comptime register bits (`MEM-Static`, `MEM-Escape`).
package(doir.core) bool resolveStorableBits(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.std.memory.ComptimeMemory memory, const doir.core.components.semantics.Comptime value, ref ulong bits) @trusted {
	if (value.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		ulong targetBase;
		targetBase = 0;
		if (!resolveStaticTargetBase(evaluation, memory, value.entity, targetBase, 0)) return false;
		bits = cast(ulong) (cast(long) targetBase + cast(long) value.bits);
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.bytes && evaluation.strings !is null) {
		const text = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.bits));
		const strPtr = doir.core.std.memory.registerString(memory, text);
		if (strPtr is null) return false;
		bits = cast(ulong) cast(size_t) strPtr;
		return true;
	}
	bits = value.bits;
	return true;
}

// Materializes a `Comptime` pointer, `staticPointer`, or `bytes` literal into a live host address inside `ComptimeMemory`.
private bool resolveAddress(ref doir.core.evaluation.Evaluation evaluation, const doir.core.components.semantics.Comptime value, ref ubyte* address) @trusted {
	auto memory = &memoryOf(evaluation);
	if (value.kind == doir.core.components.semantics.ComptimeKind.pointer) {
		address = cast(ubyte*) cast(size_t) value.bits;
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		ubyte* base = null;
		if (!materializeStaticSlot(evaluation, *memory, value.entity, base)) return false;
		address = base + cast(ptrdiff_t) value.bits;
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.bytes && evaluation.strings !is null) {
		const text = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.bits));
		address = doir.core.std.memory.registerString(*memory, text);
		return address !is null;
	}
	return false;
}

private doir.core.components.semantics.ComptimeKind scalarKindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.components.semantics.ComptimeKind.integer;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, typeEntity);
	if (shape == doir.core.types.Shape.pointer) return doir.core.components.semantics.ComptimeKind.pointer;
	immutable flags = doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end);
	if (shape == doir.core.types.Shape.base && (flags & doir.core.components.ast.Flags.Float) != 0)
		return doir.core.components.semantics.ComptimeKind.float_;
	return doir.core.components.semantics.ComptimeKind.integer;
}

private size_t scalarByteWidth(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return 0;
	immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
	if (layout.isNull || layout.get.size == 0) return 0;
	immutable bytes = cast(size_t) ((layout.get.size + 7) / 8);
	return bytes <= 8 ? bytes : 0;
}


// --- comptime heap (`std.os.heap.*`) -----------------------------------------

/// Package-internal `HostServices` hook `heapAllocateHook`.
package(doir.core) extern(C) doir.core.host.HookResult heapAllocateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ubyte* block = doir.core.std.memory.heapAllocate(*memory, cast(size_t) given[0].bits, cast(size_t) given[1].bits);
	if (block is null) return reportMemoryFault(*evaluation, site);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) block, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `heapReallocateHook`.
package(doir.core) extern(C) doir.core.host.HookResult heapReallocateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer || given[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	ubyte* existing = null;
	if (!resolveAddress(*evaluation, given[0], existing)) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ubyte* block = doir.core.std.memory.heapReallocate(*memory, existing, cast(size_t) given[1].bits, cast(size_t) given[2].bits);
	if (block is null) return reportMemoryFault(*evaluation, site);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) block, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `heapFreeHook`.
package(doir.core) extern(C) doir.core.host.HookResult heapFreeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	ubyte* existing = null;
	if (!resolveAddress(*evaluation, given[0], existing)) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.heapFree(*memory, existing)) return reportMemoryFault(*evaluation, site);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none));
}


// --- comptime stack (`std.stack.*`) ------------------------------------------

/// Package-internal `HostServices` hook `stackAllocateHook` (`alignment = 0` uses natural alignment).
package(doir.core) extern(C) doir.core.host.HookResult stackAllocateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length == 0 || given.length > 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	ulong minAlign = 1;
	if (given.length == 2) {
		if (given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
			return doir.core.host.HookResult.pending;
		immutable reqAlign = given[1].bits;
		if (reqAlign != 0) {
			if ((reqAlign & (reqAlign - 1)) != 0) {
				cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "MEM-Stack: stack allocation alignment must be zero or a power of two", "pass 0 for natural alignment or a power-of-two byte alignment such as 16, 32, or 64");
				return doir.core.host.HookResult.failed;
			}
			minAlign = reqAlign;
		}
	}
	return stackAllocateWithMinAlign(host, site, call, given[0 .. 1], minAlign, result);
}

private doir.core.host.HookResult stackAllocateWithMinAlign(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ulong minAlignBytes, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable typeEntity = doir.core.types.demandThrough(*evaluation, given[0].entity);
	immutable layout = doir.core.types.layoutOf(*evaluation, typeEntity);
	if (layout.isNull) return doir.core.host.HookResult.failed;
	immutable rawBytes = layout.get.size == 0 ? 1UL : doir.core.types.storage(layout.get) / 8;
	immutable rawAlign = layout.get.alignment == 0 ? 1UL : doir.core.types.storedAlignment(layout.get) / 8;
	immutable typeAlign = rawAlign == 0 ? 1UL : rawAlign;
	immutable effectiveAlign = minAlignBytes > typeAlign ? minAlignBytes : typeAlign;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ubyte* slot = doir.core.std.memory.stackAllocate(*memory, cast(size_t) (rawBytes == 0 ? 1 : rawBytes), cast(size_t) effectiveAlign);
	if (slot is null) return reportMemoryFault(*evaluation, site);
	immutable destType = destinationType(*evaluation, call);
	return answer(result, doir.core.components.semantics.Comptime([destType], cast(ulong) cast(size_t) slot, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `stackPushHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackPushHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ubyte* slot = doir.core.std.memory.stackPush(*memory, cast(size_t) given[0].bits, cast(size_t) given[1].bits);
	if (slot is null) return reportMemoryFault(*evaluation, site);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) slot, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `stackRestoreHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackRestoreHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	ubyte* pointer = null;
	if (!resolveAddress(*evaluation, given[0], pointer)) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.stackRestore(*memory, pointer)) return reportMemoryFault(*evaluation, site);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none));
}

/// Package-internal `HostServices` hook `stackTopHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackTopHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	if (count != 0) return doir.core.host.HookResult.pending;
	ubyte* top = doir.core.std.memory.stackTop(memoryOf(*evaluation));
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) top, doir.core.components.semantics.ComptimeKind.pointer));
}

private bool isWideScalarType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ref bool isFloatOut) {
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.base) return false;
	immutable layout = doir.core.types.layoutOf(evaluation, resolved);
	if (layout.isNull || layout.get.size != 128) return false;
	immutable flags = doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end);
	isFloatOut = (flags & doir.core.components.ast.Flags.Float) != 0;
	return true;
}

private doir.core.host.HookResult loadWideFromAddress(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ref doir.core.std.memory.ComptimeMemory memory, const(ubyte)* address, ecrs.registry.EntityId destType, bool isFloat, doir.core.components.semantics.Comptime* result) @trusted {
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	ubyte[16] raw = 0;
	doir.core.std.memory.resetFault(memory);
	if (!doir.core.std.memory.checkedLoad(memory, address, raw.ptr, 16)) return reportMemoryFault(evaluation, site);
	ulong idBits;
	idBits = 0;
	if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, raw, idBits)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	immutable kind = isFloat ? doir.core.components.semantics.ComptimeKind.wideFloat : doir.core.components.semantics.ComptimeKind.wideInteger;
	return answer(result, doir.core.components.semantics.Comptime([destType], idBits, kind));
}

private doir.core.host.HookResult storeWideToAddress(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ref doir.core.std.memory.ComptimeMemory memory, ubyte* address, const doir.core.components.semantics.Comptime value, doir.core.components.semantics.Comptime* result) @trusted {
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	ubyte[16] raw;
	if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, value.bits, raw)) return doir.core.host.HookResult.pending;
	doir.core.std.memory.resetFault(memory);
	if (!doir.core.std.memory.checkedStore(memory, address, raw.ptr, 16)) return reportMemoryFault(evaluation, site);
	return answer(result, value);
}

/// Package-internal `HostServices` hook `stackLoadHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackLoadHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	immutable destType = destinationType(*evaluation, call);
	auto memory = &memoryOf(*evaluation);
	const top = doir.core.std.memory.stackTop(*memory);
	const target = top is null ? null : top + cast(size_t) given[0].bits;
	doir.core.std.vector.VectorDescriptor vecDesc;
	if (doir.core.std.vector.describeVector(*evaluation, destType, vecDesc)) {
		ubyte[doir.core.std.vector.maxVectorBytes] raw;
		immutable size_t byteLength = cast(size_t) vecDesc.totalBytes;
		doir.core.std.memory.resetFault(*memory);
		if (!doir.core.std.memory.checkedLoad(*memory, target, raw.ptr, byteLength)) return reportMemoryFault(*evaluation, site);
		doir.core.components.semantics.Comptime loadedVec;
		if (!doir.core.std.vector.writeVectorValue(*evaluation, vecDesc.vectorType, raw[0 .. byteLength], loadedVec))
			return doir.core.host.HookResult.failed;
		return answer(result, loadedVec);
	}
	bool wideIsFloat;
	wideIsFloat = false;
	if (isWideScalarType(*evaluation, destType, wideIsFloat))
		return loadWideFromAddress(*evaluation, site, *memory, target, destType, wideIsFloat, result);
	immutable bytes = scalarByteWidth(*evaluation, destType);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	ulong loaded;
	loaded = 0;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedLoadScalar(*memory, target, bytes, loaded)) return reportMemoryFault(*evaluation, site);
	return answer(result, doir.core.components.semantics.Comptime([destType], loaded, scalarKindOf(*evaluation, destType)));
}

/// Package-internal `HostServices` hook `stackStoreHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackStoreHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	ubyte* target = doir.core.std.memory.stackTop(*memory);
	if (target !is null) target += cast(size_t) given[1].bits;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.vector) {
		doir.core.std.vector.VectorDescriptor vecDesc;
		if (!doir.core.std.vector.describeVector(*evaluation, given[0].entity, vecDesc)) return doir.core.host.HookResult.pending;
		ubyte[doir.core.std.vector.maxVectorBytes] raw;
		immutable size_t byteLength = cast(size_t) vecDesc.totalBytes;
		if (!doir.core.std.vector.readVectorBytes(*evaluation, given[0], raw[0 .. byteLength])) return doir.core.host.HookResult.pending;
		doir.core.std.memory.resetFault(*memory);
		if (!doir.core.std.memory.checkedStore(*memory, target, raw.ptr, byteLength)) return reportMemoryFault(*evaluation, site);
		return answer(result, given[0]);
	}
	if (doir.core.components.semantics.isWideNumberKind(given[0].kind))
		return storeWideToAddress(*evaluation, site, *memory, target, given[0], result);
	immutable isPtrOrBytes = given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer
		|| given[0].kind == doir.core.components.semantics.ComptimeKind.bytes;
	immutable bytes = isPtrOrBytes ? pointerByteWidth(*evaluation) : scalarByteWidth(*evaluation, given[0].entity);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	ulong storeBits;
	storeBits = 0;
	if (!resolveStorableBits(*evaluation, *memory, given[0], storeBits)) return doir.core.host.HookResult.pending;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, target, bytes, storeBits)) return reportMemoryFault(*evaluation, site);
	return answer(result, given[0]);
}


// --- comptime pointers (`std.pointers.*`) ------------------------------------

/// Package-internal `HostServices` hook `pointersNullHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersNullHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (count != 0) return doir.core.host.HookResult.pending;
	immutable destType = destinationType(*evaluation, call);
	return answer(result, doir.core.components.semantics.Comptime([destType], 0, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `pointersIsNullHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersIsNullHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], address is null ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

private bool isExternStaticPointer(ref const doir.core.evaluation.Evaluation evaluation, const doir.core.components.semantics.Comptime value) {
	return value.kind == doir.core.components.semantics.ComptimeKind.staticPointer
		&& value.entity != ecrs.registry.invalidEntity
		&& !ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, value.entity)
		&& !ecrs.context.hasComponent!(doir.core.components.types.SectionPointer)(*evaluation.store, value.entity);
}

private doir.core.host.HookResult reportExternComptimeAccess(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Extern: cannot read or write external global data at comptime", "convert the external pointer with `std.comptime_to_runtime` and access it at runtime");
	return doir.core.host.HookResult.failed;
}

/// Package-internal `HostServices` hook `pointersOffsetHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersOffsetHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer)
		return answer(result, doir.core.components.semantics.Comptime([given[0].entity], given[0].bits + given[1].bits, doir.core.components.semantics.ComptimeKind.staticPointer));
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	immutable delta = cast(ptrdiff_t) given[1].bits;
	ubyte* moved = address + delta;
	return answer(result, doir.core.components.semantics.Comptime([given[0].entity], cast(ulong) cast(size_t) moved, doir.core.components.semantics.ComptimeKind.pointer));
}

private ecrs.registry.EntityId elementPointeeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const doir.core.components.semantics.Comptime baseArg) {
	immutable destType = destinationType(evaluation, call);
	if (const destPtr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, destType))
		return destPtr.pointee;
	if (baseArg.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, baseArg.entity)) {
			immutable slotType = doir.core.types.demandThrough(evaluation, slot.type);
			if (const arrayInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, slotType))
				return arrayInfo.pointee;
			return slotType;
		}
	}
	return ecrs.registry.invalidEntity;
}

/// Package-internal `HostServices` hook `pointersElementPointerHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersElementPointerHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		immutable pointee = elementPointeeOf(*evaluation, call, given[0]);
		if (pointee == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
		immutable elemLayout = doir.core.types.layoutOf(*evaluation, pointee);
		if (elemLayout.isNull) return doir.core.host.HookResult.failed;
		immutable strideBytes = cast(ulong) (doir.core.types.stride(elemLayout.get) / 8);
		return answer(result, doir.core.components.semantics.Comptime([given[0].entity], given[0].bits + given[1].bits * strideBytes, doir.core.components.semantics.ComptimeKind.staticPointer));
	}
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	ecrs.registry.EntityId ptrType = given[0].entity;
	if (ptrType == ecrs.registry.invalidEntity) ptrType = destinationType(*evaluation, call);
	const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, ptrType);
	if (pointer is null) return doir.core.host.HookResult.pending;
	immutable elemLayout = doir.core.types.layoutOf(*evaluation, pointer.pointee);
	if (elemLayout.isNull) return doir.core.host.HookResult.failed;
	immutable strideBytes = cast(size_t) (doir.core.types.stride(elemLayout.get) / 8);
	ubyte* moved = address + cast(size_t) given[1].bits * strideBytes;
	return answer(result, doir.core.components.semantics.Comptime([ptrType], cast(ulong) cast(size_t) moved, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `pointersDifferenceHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersDifferenceHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0]) || isExternStaticPointer(*evaluation, given[1]))
		return reportExternComptimeAccess(*evaluation, site);
	ubyte* left = null;
	ubyte* right = null;
	if (!resolveAddress(*evaluation, given[0], left) || !resolveAddress(*evaluation, given[1], right))
		return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ptrdiff_t diff = 0;
	if (!doir.core.std.memory.checkedDifference(*memory, left, right, diff)) return reportMemoryFault(*evaluation, site);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) diff, doir.core.components.semantics.ComptimeKind.integer));
}

private doir.core.host.HookResult checkOptionalAccessAlignment(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, size_t alignIndex, const(ubyte)* address) @trusted {
	if (given.length <= alignIndex) return doir.core.host.HookResult.done;
	if (given[alignIndex].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	immutable reqAlign = given[alignIndex].bits;
	if (reqAlign == 0) return doir.core.host.HookResult.done;
	if ((reqAlign & (reqAlign - 1)) != 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Access: explicit access alignment must be zero or a power of two", "pass 0 for natural alignment, 1 for unaligned access, or a power-of-two byte alignment");
		return doir.core.host.HookResult.failed;
	}
	if (reqAlign > 1 && (cast(size_t) address & cast(size_t) (reqAlign - 1)) != 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Access: pointer address does not satisfy explicit access alignment", "align the pointer or pass a smaller alignment such as 1");
		return doir.core.host.HookResult.failed;
	}
	return doir.core.host.HookResult.done;
}

/// Package-internal `HostServices` hook `pointersLoadHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersLoadHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length == 0 || given.length > 2) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	immutable alignOk = checkOptionalAccessAlignment(*evaluation, site, given, 1, address);
	if (alignOk != doir.core.host.HookResult.done) return alignOk;
	immutable destType = destinationType(*evaluation, call);
	auto memory = &memoryOf(*evaluation);
	doir.core.std.vector.VectorDescriptor vecDesc;
	if (doir.core.std.vector.describeVector(*evaluation, destType, vecDesc)) {
		ubyte[doir.core.std.vector.maxVectorBytes] raw;
		immutable size_t byteLength = cast(size_t) vecDesc.totalBytes;
		doir.core.std.memory.resetFault(*memory);
		if (!doir.core.std.memory.checkedLoad(*memory, address, raw.ptr, byteLength)) return reportMemoryFault(*evaluation, site);
		doir.core.components.semantics.Comptime loadedVec;
		if (!doir.core.std.vector.writeVectorValue(*evaluation, vecDesc.vectorType, raw[0 .. byteLength], loadedVec))
			return doir.core.host.HookResult.failed;
		return answer(result, loadedVec);
	}
	bool wideIsFloat;
	wideIsFloat = false;
	if (isWideScalarType(*evaluation, destType, wideIsFloat))
		return loadWideFromAddress(*evaluation, site, *memory, address, destType, wideIsFloat, result);
	immutable bytes = scalarByteWidth(*evaluation, destType);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	ulong loaded;
	loaded = 0;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedLoadScalar(*memory, address, bytes, loaded)) return reportMemoryFault(*evaluation, site);
	immutable loadedKind = scalarKindOf(*evaluation, destType);
	if (loadedKind == doir.core.components.semantics.ComptimeKind.pointer) {
		doir.core.std.memory.ComptimeRelocation foundReloc;
		if (doir.core.std.memory.findRelocationAt(*memory, address, bytes, foundReloc))
			return answer(result, doir.core.components.semantics.Comptime([foundReloc.target], cast(ulong) foundReloc.addend, doir.core.components.semantics.ComptimeKind.staticPointer));
	}
	return answer(result, doir.core.components.semantics.Comptime([destType], loaded, loadedKind));
}

private void writeBitsLittleEndian(ubyte[] payload, ulong bitOffset, ulong bitWidth, ulong bits) {
	foreach (bit; 0 .. bitWidth) {
		immutable pos = bitOffset + bit;
		immutable byteIdx = cast(size_t) (pos / 8);
		if (byteIdx >= payload.length) break;
		immutable shift = cast(ubyte) (pos % 8);
		if (((bits >> bit) & 1UL) != 0) payload[byteIdx] |= cast(ubyte) (1U << shift);
		else payload[byteIdx] &= cast(ubyte) ~(1U << shift);
	}
}

/// Validates and appends a `StaticRelocation` for a comptime pointer or `staticPointer` value (`MEM-Static`, `MEM-Escape`, `MEM-TLS`).
package(doir.core) bool serializeRelocatablePointer(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const doir.core.components.semantics.Comptime value,
	ulong byteOffset,
	ulong ptrBytes,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
) {
	if (value.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		if (isThreadLocalEntity(evaluation, value.entity)) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-TLS: cannot store a thread-local address in static storage", "thread-local addresses vary per thread and must be loaded at runtime");
			return false;
		}
		if (!fp.dynarray.pushBack(relocs, doir.core.components.types.StaticRelocation([value.entity], byteOffset, cast(long) value.bits, ptrBytes))) {
			evaluation.refused = true;
			return false;
		}
		return true;
	}
	if (value.bits == 0) return true;
	const memory = &memoryOf(evaluation);
	immutable resolved = doir.core.std.memory.resolvePointerTarget(*memory, value.bits);
	if (resolved.kind == doir.core.std.memory.PointerTargetKind.threadLocal) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-TLS: cannot store a thread-local address in static storage", "thread-local addresses vary per thread and must be loaded at runtime");
		return false;
	}
	if (resolved.kind != doir.core.std.memory.PointerTargetKind.relocatable || resolved.target == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Escape: cannot store a stack, heap, or unallocated string pointer in static storage", "allocate persistent data with `std.static.allocate` or `std.static.allocate_read_only`");
		return false;
	}
	if (!fp.dynarray.pushBack(relocs, doir.core.components.types.StaticRelocation([resolved.target], byteOffset, resolved.addend, ptrBytes))) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private bool serializeFieldValue(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const doir.core.components.semantics.Comptime fieldValue,
	ecrs.registry.EntityId fieldType,
	ulong bitOffset,
	ulong bitWidth,
	ubyte[] payload,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
	size_t depth,
) {
	alias Kind = doir.core.components.semantics.ComptimeKind;
	if (fieldValue.kind == Kind.integer || fieldValue.kind == Kind.float_) {
		writeBitsLittleEndian(payload, bitOffset, bitWidth, fieldValue.bits);
		return true;
	}
	if (fieldValue.kind == Kind.vector) {
		doir.core.std.vector.VectorDescriptor vecDesc;
		if (bitOffset % 8 != 0 || !doir.core.std.vector.describeVector(evaluation, fieldValue.entity, vecDesc)) return false;
		immutable byteOff = cast(size_t) (bitOffset / 8);
		immutable byteLen = cast(size_t) vecDesc.totalBytes;
		if (byteOff > payload.length || payload.length - byteOff < byteLen) return false;
		return doir.core.std.vector.readVectorBytes(evaluation, fieldValue, payload[byteOff .. byteOff + byteLen]);
	}
	if (doir.core.components.semantics.isWideNumberKind(fieldValue.kind)) {
		if (bitOffset % 8 != 0 || evaluation.strings is null) return false;
		immutable byteOff = cast(size_t) (bitOffset / 8);
		if (byteOff > payload.length || payload.length - byteOff < 16) return false;
		ubyte[16] raw;
		if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, fieldValue.bits, raw)) return false;
		foreach (i; 0 .. 16) payload[byteOff + i] = raw[i];
		return true;
	}
	if (fieldValue.kind == Kind.staticPointer || fieldValue.kind == Kind.pointer) {
		immutable ptrBytes = bitWidth / 8;
		if (bitOffset % 8 != 0 || (ptrBytes != 4 && ptrBytes != 8)) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: relocatable pointer fields must be byte-aligned", "align pointer fields to a byte boundary in static aggregates");
			return false;
		}
		return serializeRelocatablePointer(evaluation, site, fieldValue, bitOffset / 8, ptrBytes, relocs);
	}
	if (fieldValue.kind == Kind.bytes) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-String: raw string literal inside static aggregate has no static address", "allocate the string with `std.static.allocate_read_only(...)` first");
		return false;
	}
	if (fieldValue.kind == Kind.entity && fieldValue.entity != ecrs.registry.invalidEntity
		&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, fieldValue.entity))
		return serializeComptimeAggregateInto(evaluation, site, fieldValue.entity, fieldType, bitOffset, payload, relocs, depth + 1);
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Escape: this aggregate field value cannot be stored in static storage", "store only scalars, vectors, nested aggregates, or static/function pointers");
	return false;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
/// Serializes a `ComptimeAggregate` entity into `payload` and `relocs` at `baseBitOffset` (`MEM-Static`, `O-Reloc`).
package(doir.core) bool serializeComptimeAggregateInto(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ecrs.registry.EntityId aggEntity,
	ecrs.registry.EntityId aggType,
	ulong baseBitOffset,
	ubyte[] payload,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
	size_t depth = 0,
) {
	if (depth >= doir.core.limits.maxNesting) return false;
	const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, aggEntity);
	if (agg is null) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, aggType, fields)) return false;
	const fieldSlice = fp.dynarray.slice(fields);
	const items = fp.dynarray.slice(agg.items);
	if (items.length > fieldSlice.length) return false;
	fp.dynarray.DynamicArray!ulong offsets;
	scope(exit) fp.dynarray.free(offsets);
	if (fieldSlice.length != 0 && !fp.dynarray.resize(offsets, fieldSlice.length)) {
		evaluation.refused = true;
		return false;
	}
	if (fieldSlice.length != 0 && !doir.core.types.offsetsOf(evaluation, aggType, fp.dynarray.slice(offsets))) return false;
	foreach (i, item; items) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldSlice[i]);
		if (declared is null) return false;
		immutable fType = doir.core.types.demandThrough(evaluation, declared.type);
		immutable fLayout = doir.core.types.layoutOf(evaluation, fType);
		if (fLayout.isNull) return false;
		if (!serializeFieldValue(evaluation, site, item, fType, baseBitOffset + offsets[i], fLayout.get.size, payload, relocs, depth))
			return false;
	}
	return true;
}

private doir.core.host.HookResult storeComptimeAggregate(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ubyte* address,
	ecrs.registry.EntityId aggEntity,
	const doir.core.components.semantics.Comptime value,
	doir.core.components.semantics.Comptime* result,
) @trusted {
	const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, aggEntity);
	if (typeComp is null) return doir.core.host.HookResult.pending;
	immutable aggType = doir.core.types.demandThrough(evaluation, typeComp.type);
	immutable layout = doir.core.types.layoutOf(evaluation, aggType);
	if (layout.isNull) return doir.core.host.HookResult.failed;
	immutable byteLen = cast(size_t) (doir.core.types.storage(layout.get) / 8);
	fp.dynarray.DynamicArray!ubyte payload;
	scope(exit) fp.dynarray.free(payload);
	fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs;
	scope(exit) fp.dynarray.free(relocs);
	if (byteLen != 0 && !fp.dynarray.resize(payload, byteLen)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	foreach (ref byteVal; fp.dynarray.slice(payload)) byteVal = 0;
	if (!serializeComptimeAggregateInto(evaluation, site, aggEntity, aggType, 0, fp.dynarray.slice(payload), relocs))
		return doir.core.host.HookResult.failed;
	auto memory = &memoryOf(evaluation);
	doir.core.std.memory.resetFault(*memory);
	if (byteLen != 0 && !doir.core.std.memory.checkedStore(*memory, address, payload.ptr, byteLen))
		return reportMemoryFault(evaluation, site);
	foreach (ref reloc; fp.dynarray.slice(relocs)) {
		ulong targetBase;
		targetBase = 0;
		if (!resolveStaticTargetBase(evaluation, *memory, reloc.target, targetBase, 0))
			return doir.core.host.HookResult.failed;
		immutable patched = cast(ulong) (cast(long) targetBase + reloc.addend);
		if (!doir.core.std.memory.checkedStoreScalar(*memory, address + cast(size_t) reloc.offset, cast(size_t) reloc.widthBytes, patched))
			return reportMemoryFault(evaluation, site);
	}
	return answer(result, value);
}

/// Package-internal `HostServices` hook `pointersStoreHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersStoreHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length < 2 || given.length > 3) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	immutable alignOk = checkOptionalAccessAlignment(*evaluation, site, given, 2, address);
	if (alignOk != doir.core.host.HookResult.done) return alignOk;
	auto memory = &memoryOf(*evaluation);
	if (given[1].kind == doir.core.components.semantics.ComptimeKind.vector) {
		doir.core.std.vector.VectorDescriptor vecDesc;
		if (!doir.core.std.vector.describeVector(*evaluation, given[1].entity, vecDesc)) return doir.core.host.HookResult.pending;
		ubyte[doir.core.std.vector.maxVectorBytes] raw;
		immutable size_t byteLength = cast(size_t) vecDesc.totalBytes;
		if (!doir.core.std.vector.readVectorBytes(*evaluation, given[1], raw[0 .. byteLength])) return doir.core.host.HookResult.pending;
		doir.core.std.memory.resetFault(*memory);
		if (!doir.core.std.memory.checkedStore(*memory, address, raw.ptr, byteLength)) return reportMemoryFault(*evaluation, site);
		return answer(result, given[1]);
	}
	if (doir.core.components.semantics.isWideNumberKind(given[1].kind))
		return storeWideToAddress(*evaluation, site, *memory, address, given[1], result);
	if (given[1].kind == doir.core.components.semantics.ComptimeKind.entity && given[1].entity != ecrs.registry.invalidEntity
		&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, given[1].entity))
		return storeComptimeAggregate(*evaluation, site, address, given[1].entity, given[1], result);
	immutable isPtrOrBytes = given[1].kind == doir.core.components.semantics.ComptimeKind.staticPointer
		|| given[1].kind == doir.core.components.semantics.ComptimeKind.bytes;
	immutable bytes = isPtrOrBytes ? pointerByteWidth(*evaluation) : scalarByteWidth(*evaluation, given[1].entity);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	ulong storeBits;
	storeBits = 0;
	if (!resolveStorableBits(*evaluation, *memory, given[1], storeBits)) return doir.core.host.HookResult.pending;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, address, bytes, storeBits)) return reportMemoryFault(*evaluation, site);
	return answer(result, given[1]);
}

private ecrs.registry.EntityId aggregateOfObjectArg(ref doir.core.evaluation.Evaluation evaluation, const doir.core.components.semantics.Comptime objectArg, ecrs.registry.EntityId fieldEntity) {
	if (const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, objectArg.entity)) {
		immutable pointee = doir.core.types.demandThrough(evaluation, pointer.pointee);
		if (doir.core.types.shapeOf(*evaluation.store, pointee) == doir.core.types.Shape.aggregate) return pointee;
	}
	if (objectArg.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, objectArg.entity)) {
			immutable slotType = doir.core.types.demandThrough(evaluation, slot.type);
			if (doir.core.types.shapeOf(*evaluation.store, slotType) == doir.core.types.Shape.aggregate) return slotType;
			if (const arrayInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, slotType)) {
				immutable elementType = doir.core.types.demandThrough(evaluation, arrayInfo.pointee);
				if (doir.core.types.shapeOf(*evaluation.store, elementType) == doir.core.types.Shape.aggregate) return elementType;
			}
		}
	}
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, fieldEntity)) {
		immutable owner = doir.core.types.demandThrough(evaluation, parent.parent);
		if (doir.core.types.shapeOf(*evaluation.store, owner) == doir.core.types.Shape.aggregate) return owner;
	}
	return ecrs.registry.invalidEntity;
}

private bool fieldBitLayout(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const doir.core.components.semantics.Comptime objectArg, ecrs.registry.EntityId fieldEntity, ref ulong bitOffset, ref ulong bitWidth, ref ecrs.registry.EntityId fieldType) {
	immutable aggregate = aggregateOfObjectArg(evaluation, objectArg, fieldEntity);
	if (aggregate == ecrs.registry.invalidEntity) return false;
	immutable offset = doir.core.types.fieldOffsetOf(evaluation, aggregate, fieldEntity, positionOf(evaluation, site));
	if (offset.isNull) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
	if (declared is null) return false;
	fieldType = doir.core.types.demandThrough(evaluation, declared.type);
	immutable layout = doir.core.types.layoutOf(evaluation, fieldType);
	if (layout.isNull || layout.get.size == 0 || (layout.get.size > 64 && layout.get.size != 128)) return false;
	bitOffset = offset.get;
	bitWidth = layout.get.size;
	return true;
}

/// Package-internal `HostServices` hook `pointersLoadFieldHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersLoadFieldHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* base = null;
	if (!resolveAddress(*evaluation, given[0], base)) return doir.core.host.HookResult.pending;
	ulong bitOffset;
	ulong bitWidth;
	bitOffset = 0;
	bitWidth = 0;
	ecrs.registry.EntityId fieldType = ecrs.registry.invalidEntity;
	if (!fieldBitLayout(*evaluation, site, given[0], given[1].entity, bitOffset, bitWidth, fieldType)) return doir.core.host.HookResult.pending;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	bool wideIsFloat;
	wideIsFloat = false;
	if (bitShift == 0 && bitWidth == 128 && isWideScalarType(*evaluation, fieldType, wideIsFloat))
		return loadWideFromAddress(*evaluation, site, memoryOf(*evaluation), base + byteStart, fieldType, wideIsFloat, result);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	if (spanBytes == 0 || spanBytes > 8) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	ulong raw;
	raw = 0;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedLoadScalar(*memory, base + byteStart, spanBytes, raw)) return reportMemoryFault(*evaluation, site);
	immutable loadedKind = scalarKindOf(*evaluation, fieldType);
	if (bitShift == 0 && bitWidth % 8 == 0 && loadedKind == doir.core.components.semantics.ComptimeKind.pointer) {
		doir.core.std.memory.ComptimeRelocation foundReloc;
		if (doir.core.std.memory.findRelocationAt(*memory, base + byteStart, spanBytes, foundReloc))
			return answer(result, doir.core.components.semantics.Comptime([foundReloc.target], cast(ulong) foundReloc.addend, doir.core.components.semantics.ComptimeKind.staticPointer));
	}
	immutable mask = bitWidth == 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable extracted = (raw >> bitShift) & mask;
	return answer(result, doir.core.components.semantics.Comptime([fieldType], extracted, loadedKind));
}

/// Package-internal `HostServices` hook `pointersStoreFieldHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersStoreFieldHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[1].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* base = null;
	if (!resolveAddress(*evaluation, given[0], base)) return doir.core.host.HookResult.pending;
	ulong bitOffset;
	ulong bitWidth;
	bitOffset = 0;
	bitWidth = 0;
	ecrs.registry.EntityId fieldType = ecrs.registry.invalidEntity;
	if (!fieldBitLayout(*evaluation, site, given[0], given[1].entity, bitOffset, bitWidth, fieldType)) return doir.core.host.HookResult.pending;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	if (bitShift == 0 && bitWidth == 128 && doir.core.components.semantics.isWideNumberKind(given[2].kind))
		return storeWideToAddress(*evaluation, site, memoryOf(*evaluation), base + byteStart, given[2], result);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	if (spanBytes == 0 || spanBytes > 8) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	ulong storeBits;
	storeBits = 0;
	if (!resolveStorableBits(*evaluation, *memory, given[2], storeBits)) return doir.core.host.HookResult.pending;
	ulong current = 0;
	doir.core.std.memory.resetFault(*memory);
	if (bitShift != 0 || bitWidth % 8 != 0) {
		if (!doir.core.std.memory.checkedLoadScalar(*memory, base + byteStart, spanBytes, current)) return reportMemoryFault(*evaluation, site);
	}
	immutable mask = bitWidth == 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable updated = (current & ~(mask << bitShift)) | ((storeBits & mask) << bitShift);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, base + byteStart, spanBytes, updated)) return reportMemoryFault(*evaluation, site);
	return answer(result, given[2]);
}

private doir.core.primitives.Number integerNumberOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.primitives.Number.init;
	immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
	if (layout.isNull || doir.core.types.shapeOf(*evaluation.store, typeEntity) != doir.core.types.Shape.base)
		return doir.core.primitives.Number.init;
	immutable flags = doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end);
	return doir.core.primitives.Number(layout.get.size, (flags & doir.core.components.ast.Flags.Signed) != 0, (flags & doir.core.components.ast.Flags.Float) != 0);
}

/// Package-internal `HostServices` hook for `std.integer.add_with_carry` / `subtract_with_borrow`.
package(doir.core) extern(C) doir.core.host.HookResult carryBorrowHook(bool isSub)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 4 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer
		|| given[1].kind != doir.core.components.semantics.ComptimeKind.integer
		|| given[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[3])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* flagAddress = null;
	if (!resolveAddress(*evaluation, given[3], flagAddress)) return doir.core.host.HookResult.pending;
	immutable number = integerNumberOf(*evaluation, given[0].entity);
	immutable carryIn = (given[2].bits & 1) != 0 ? doir.core.primitives.CarryFlag.set : doir.core.primitives.CarryFlag.clear;
	immutable stepped = isSub
		? doir.core.primitives.evaluateSubtractWithBorrow(number, given[0].bits, given[1].bits, carryIn)
		: doir.core.primitives.evaluateAddWithCarry(number, given[0].bits, given[1].bits, carryIn);
	if (stepped.answer.status != doir.core.primitives.Status.defined) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, flagAddress, 1, stepped.carry ? 1UL : 0UL))
		return reportMemoryFault(*evaluation, site);
	return answer(result, doir.core.components.semantics.Comptime([given[0].entity], stepped.answer.bits, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook for `std.memory.copy` and `std.memory.move`.
package(doir.core) extern(C) doir.core.host.HookResult memoryCopyMoveHook(bool allowOverlap)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[2].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	immutable size_t length = cast(size_t) given[2].bits;
	if (length == 0) return answer(result, given[0]);
	if (isExternStaticPointer(*evaluation, given[0]) || isExternStaticPointer(*evaluation, given[1]))
		return reportExternComptimeAccess(*evaluation, site);
	ubyte* dstAddr = null;
	ubyte* srcAddr = null;
	if (!resolveAddress(*evaluation, given[0], dstAddr) || !resolveAddress(*evaluation, given[1], srcAddr))
		return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	fp.dynarray.DynamicArray!ubyte scratch;
	scope(exit) fp.dynarray.free(scratch);
	if (!fp.dynarray.resize(scratch, length)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	if (!doir.core.std.memory.checkedLoad(*memory, srcAddr, scratch.ptr, length)
		|| !doir.core.std.memory.checkedStore(*memory, dstAddr, scratch.ptr, length))
		return reportMemoryFault(*evaluation, site);
	return answer(result, given[0]);
}

/// Package-internal `HostServices` hook for `std.memory.set`.
package(doir.core) extern(C) doir.core.host.HookResult memorySetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer
		|| given[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable size_t length = cast(size_t) given[2].bits;
	if (length == 0) return answer(result, given[0]);
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* dstAddr = null;
	if (!resolveAddress(*evaluation, given[0], dstAddr)) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	fp.dynarray.DynamicArray!ubyte fill;
	scope(exit) fp.dynarray.free(fill);
	if (!fp.dynarray.resize(fill, length)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	immutable ubyte fillByte = cast(ubyte) (given[1].bits & 0xFF);
	foreach (ref entry; fp.dynarray.slice(fill)) entry = fillByte;
	if (!doir.core.std.memory.checkedStore(*memory, dstAddr, fill.ptr, length))
		return reportMemoryFault(*evaluation, site);
	return answer(result, given[0]);
}

/// Package-internal `HostServices` hook for `std.memory.compare`.
package(doir.core) extern(C) doir.core.host.HookResult memoryCompareHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[2].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	immutable size_t length = cast(size_t) given[2].bits;
	ecrs.registry.EntityId retType = ecrs.registry.invalidEntity;
	if (const protoType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, prototype)) {
		immutable fnType = doir.core.types.demandThrough(*evaluation, protoType.type);
		if (const fnRet = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType))
			retType = doir.core.types.demandThrough(*evaluation, fnRet.type);
	}
	if (length == 0)
		return answer(result, doir.core.components.semantics.Comptime([retType], 0, doir.core.components.semantics.ComptimeKind.integer));
	if (isExternStaticPointer(*evaluation, given[0]) || isExternStaticPointer(*evaluation, given[1]))
		return reportExternComptimeAccess(*evaluation, site);
	ubyte* leftAddr = null;
	ubyte* rightAddr = null;
	if (!resolveAddress(*evaluation, given[0], leftAddr) || !resolveAddress(*evaluation, given[1], rightAddr))
		return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	fp.dynarray.DynamicArray!ubyte leftBytes, rightBytes;
	scope(exit) {
		fp.dynarray.free(leftBytes);
		fp.dynarray.free(rightBytes);
	}
	if (!fp.dynarray.resize(leftBytes, length) || !fp.dynarray.resize(rightBytes, length)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	if (!doir.core.std.memory.checkedLoad(*memory, leftAddr, leftBytes.ptr, length)
		|| !doir.core.std.memory.checkedLoad(*memory, rightAddr, rightBytes.ptr, length))
		return reportMemoryFault(*evaluation, site);
	long cmp = 0;
	foreach (i; 0 .. length) {
		if (leftBytes[i] != rightBytes[i]) {
			cmp = leftBytes[i] < rightBytes[i] ? -1 : 1;
			break;
		}
	}
	immutable diffBits = pointerByteWidth(*evaluation) * 8;
	immutable mask = diffBits == 64 ? ulong.max : (1UL << diffBits) - 1;
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cmp & mask, doir.core.components.semantics.ComptimeKind.integer));
}
