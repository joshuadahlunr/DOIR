/// Comptime memory, heap, stack, and pointer `HostServices` hooks used by `doir.core.host`, backed by `doir.core.std.memory.ComptimeMemory` (`MEM-Heap`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`, `MEM-Comptime`, `IL-Memory`).
module doir.core.host_memory;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.positions;
static import doir.core.std.memory;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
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

// Materializes a `Comptime` pointer, `staticPointer`, or `bytes` literal into a live host address inside `ComptimeMemory`.
private bool resolveAddress(ref doir.core.evaluation.Evaluation evaluation, const doir.core.components.semantics.Comptime value, ref ubyte* address) @trusted {
	auto memory = &memoryOf(evaluation);
	if (value.kind == doir.core.components.semantics.ComptimeKind.pointer) {
		address = cast(ubyte*) cast(size_t) value.bits;
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, value.entity);
		if (slot is null) return false;
		immutable access = slot.role == doir.core.components.types.StaticRole.readOnly ? doir.core.std.memory.AccessMode.readOnly : doir.core.std.memory.AccessMode.readWrite;
		ubyte* base = doir.core.std.memory.registerStatic(*memory, value.entity, fp.dynarray.slice(slot.bytes), cast(size_t) slot.sizeBytes, cast(size_t) slot.alignBytes, access);
		if (base is null) return false;
		address = base + cast(size_t) value.bits;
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

// wrapper: C-ABI table entry for `stack.allocate`
/// Package-internal `HostServices` hook `stackAllocateHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackAllocateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return stackAllocateWithMinAlign(host, site, call, argumentsOf(arguments, count), 1, result);
}

/// Package-internal `HostServices` hook `stackAllocateAlignedHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackAllocateAlignedHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable reqAlign = given[1].bits;
	if (reqAlign == 0 || (reqAlign & (reqAlign - 1)) != 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "MEM-Stack: stack allocation alignment must be a positive power of two", "pass a power-of-two byte alignment such as 16, 32, or 64");
		return doir.core.host.HookResult.failed;
	}
	return stackAllocateWithMinAlign(host, site, call, given[0 .. 1], reqAlign, result);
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

/// Package-internal `HostServices` hook `stackPopHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackPopHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	doir.core.std.memory.resetFault(*memory);
	ubyte* top = doir.core.std.memory.stackPop(*memory, cast(size_t) given[0].bits);
	if (memory.lastFault != doir.core.std.memory.MemoryFault.none) return reportMemoryFault(*evaluation, site);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) top, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `stackTopHook`.
package(doir.core) extern(C) doir.core.host.HookResult stackTopHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	if (count != 0) return doir.core.host.HookResult.pending;
	ubyte* top = doir.core.std.memory.stackTop(memoryOf(*evaluation));
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], cast(ulong) cast(size_t) top, doir.core.components.semantics.ComptimeKind.pointer));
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
	immutable bytes = scalarByteWidth(*evaluation, given[0].entity);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, target, bytes, given[0].bits)) return reportMemoryFault(*evaluation, site);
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
	if (isExternStaticPointer(*evaluation, given[0]))
		return answer(result, doir.core.components.semantics.Comptime([given[0].entity], given[0].bits + given[1].bits, doir.core.components.semantics.ComptimeKind.staticPointer));
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
	immutable delta = cast(ptrdiff_t) given[1].bits;
	ubyte* moved = address + delta;
	return answer(result, doir.core.components.semantics.Comptime([given[0].entity], cast(ulong) cast(size_t) moved, doir.core.components.semantics.ComptimeKind.pointer));
}

/// Package-internal `HostServices` hook `pointersElementPointerHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersElementPointerHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) {
		immutable ptrType = destinationType(*evaluation, call);
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, ptrType);
		if (pointer is null) return doir.core.host.HookResult.pending;
		immutable elemLayout = doir.core.types.layoutOf(*evaluation, pointer.pointee);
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

/// Package-internal `HostServices` hook `pointersLoadHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersLoadHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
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
	immutable bytes = scalarByteWidth(*evaluation, destType);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	ulong loaded;
	loaded = 0;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedLoadScalar(*memory, address, bytes, loaded)) return reportMemoryFault(*evaluation, site);
	return answer(result, doir.core.components.semantics.Comptime([destType], loaded, scalarKindOf(*evaluation, destType)));
}

/// Package-internal `HostServices` hook `pointersStoreHook`.
package(doir.core) extern(C) doir.core.host.HookResult pointersStoreHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2) return doir.core.host.HookResult.pending;
	if (isExternStaticPointer(*evaluation, given[0])) return reportExternComptimeAccess(*evaluation, site);
	ubyte* address = null;
	if (!resolveAddress(*evaluation, given[0], address)) return doir.core.host.HookResult.pending;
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
	immutable bytes = scalarByteWidth(*evaluation, given[1].entity);
	if (bytes == 0) return doir.core.host.HookResult.pending;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, address, bytes, given[1].bits)) return reportMemoryFault(*evaluation, site);
	return answer(result, given[1]);
}

private bool fieldBitLayout(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const doir.core.components.semantics.Comptime objectArg, ecrs.registry.EntityId fieldEntity, ref ulong bitOffset, ref ulong bitWidth, ref ecrs.registry.EntityId fieldType) {
	const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, objectArg.entity);
	if (pointer is null) return false;
	immutable aggregate = doir.core.types.demandThrough(evaluation, pointer.pointee);
	immutable offset = doir.core.types.fieldOffsetOf(evaluation, aggregate, fieldEntity, positionOf(evaluation, site));
	if (offset.isNull) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
	if (declared is null) return false;
	fieldType = doir.core.types.demandThrough(evaluation, declared.type);
	immutable layout = doir.core.types.layoutOf(evaluation, fieldType);
	if (layout.isNull || layout.get.size == 0 || layout.get.size > 64) return false;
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
	bitOffset = 0;
	ulong bitWidth;
	bitWidth = 0;
	ecrs.registry.EntityId fieldType = ecrs.registry.invalidEntity;
	if (!fieldBitLayout(*evaluation, site, given[0], given[1].entity, bitOffset, bitWidth, fieldType)) return doir.core.host.HookResult.pending;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	if (spanBytes == 0 || spanBytes > 8) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	ulong raw;
	raw = 0;
	doir.core.std.memory.resetFault(*memory);
	if (!doir.core.std.memory.checkedLoadScalar(*memory, base + byteStart, spanBytes, raw)) return reportMemoryFault(*evaluation, site);
	immutable mask = bitWidth == 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable extracted = (raw >> bitShift) & mask;
	return answer(result, doir.core.components.semantics.Comptime([fieldType], extracted, scalarKindOf(*evaluation, fieldType)));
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
	bitOffset = 0;
	ulong bitWidth;
	bitWidth = 0;
	ecrs.registry.EntityId fieldType = ecrs.registry.invalidEntity;
	if (!fieldBitLayout(*evaluation, site, given[0], given[1].entity, bitOffset, bitWidth, fieldType)) return doir.core.host.HookResult.pending;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	if (spanBytes == 0 || spanBytes > 8) return doir.core.host.HookResult.pending;
	auto memory = &memoryOf(*evaluation);
	ulong current;
	current = 0;
	doir.core.std.memory.resetFault(*memory);
	if (bitShift != 0 || bitWidth % 8 != 0) {
		if (!doir.core.std.memory.checkedLoadScalar(*memory, base + byteStart, spanBytes, current)) return reportMemoryFault(*evaluation, site);
	}
	immutable mask = bitWidth == 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable updated = (current & ~(mask << bitShift)) | ((given[2].bits & mask) << bitShift);
	if (!doir.core.std.memory.checkedStoreScalar(*memory, base + byteStart, spanBytes, updated)) return reportMemoryFault(*evaluation, site);
	return answer(result, given[2]);
}
