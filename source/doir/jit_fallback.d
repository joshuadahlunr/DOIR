/// Full-DOIR built-in fallback JIT backend plugin (`doir-fallback`) and default JIT constructor (`roadmap.md` Phase 8).
/// While `doir-core` intentionally ships no built-in JIT backend, full `DOIR` always provides this zero-dependency direct flat-DOIR backend implementing `doir.core.jit.JitBackendPlugin`, alongside the optional fast `doir-core:x64` and `doir-core:mizu` plugins.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// const plugin = doirFallbackBackendPlugin();
/// assert(doir.core.jit.isValidPlugin(plugin));
/// assert(doir.core.jit.pluginName(plugin) == "doir-fallback");
/// ---
module doir.jit_fallback;

static import doir.core.backends.mizu;
static import doir.core.backends.x64;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_names;
static import doir.core.jit;
static import doir.core.lowering;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

version(unittest) {
	static import bc.thread;
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.semantics;
	static import fp.io.library;
	static import fp.string.numbers;
}

@nogc nothrow:


// --- public plugin and default JIT constructor -------------------------------

/// Returns the `JitBackendPlugin` descriptor for full DOIR's built-in slow fallback backend (`"doir-fallback"`).
/// Executes flat standard-DOIR snapshots directly over `doir.core.primitives` with zero native-encoder or VM dependencies, working on every host architecture and `wasm32-wasi`.
///
/// Returns: Pointer to the immutable `doir-fallback` `JitBackendPlugin` vtable.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// assert(doirFallbackBackendPlugin().supported());
/// assert(doir.core.jit.pluginName(doirFallbackBackendPlugin()) == "doir-fallback");
/// ---
const(doir.core.jit.JitBackendPlugin)* doirFallbackBackendPlugin() {
	return &fallbackPluginVtable;
}

/// Creates a `doir.core.jit.Jit` configured with full DOIR's default backend priority (`x64` -> `mizu` -> `doir-fallback`).
///
/// Params:
///   evaluation = Core evaluation owning the entity store and program.
///   targetIndex = Per-target register component index (default `0`).
///
/// Returns: Configured `Jit` (release with `doir.core.jit.free`).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.jit;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = createDefaultJit(evaluation);
/// scope(exit) doir.core.jit.free(jit);
/// assert(jit.evaluation is &evaluation);
/// ---
doir.core.jit.Jit createDefaultJit(ref doir.core.evaluation.Evaluation evaluation, size_t targetIndex = 0) {
	auto jit = doir.core.jit.create(evaluation, targetIndex);
	cast(void) doir.core.jit.registerBackend(jit, doir.core.backends.x64.x64BackendPlugin());
	cast(void) doir.core.jit.registerBackend(jit, doir.core.backends.mizu.mizuBackendPlugin());
	cast(void) doir.core.jit.registerBackend(jit, doirFallbackBackendPlugin());
	return jit;
}


// --- direct flat-DOIR fallback backend implementation ------------------------

private enum size_t maxCallDepth = 256;
private enum size_t fallbackStackBytes = 65_536;
private enum uint noValueSlot = uint.max;

private pragma(LDC_intrinsic, "llvm.sqrt.f32") float llvmSqrtF32(float value) @nogc nothrow;
private pragma(LDC_intrinsic, "llvm.sqrt.f64") double llvmSqrtF64(double value) @nogc nothrow;

private enum OpKind : ubyte {
	nop,
	loadConst,
	copy,
	jump,
	jumpIf,
	returnValue,
	halt,
	stackAlloc,
	stackTop,
	stackLoad,
	stackStore,
	stackPush,
	stackPop,
	pointerLoad,
	pointerStore,
	pointerOffset,
	pointerElement,
	pointerDifference,
	pointerIsNull,
	fieldPointer,
	loadFieldBits,
	storeFieldBits,
	numericOp,
	convertOp,
	wouldOverflowOp,
	wouldOverflowTruncate,
	squareRoot,
	isInfinite,
	isNotANumber,
	assertHook,
	directCall,
}

private struct FallbackOp {
	ulong immediate = 0;
	const(char)[] message = null;
	doir.core.primitives.Number leftNumber;
	doir.core.primitives.Number rightNumber;
	uint destSlot = noValueSlot;
	uint firstArg = noValueSlot;
	uint secondArg = noValueSlot;
	uint targetPc = 0;
	uint callArgStart = 0;
	uint callArgCount = 0;
	doir.core.primitives.Operation operation = doir.core.primitives.Operation.add;
	OpKind kind = OpKind.nop;
}

private struct CompiledFallback {
	fp.dynarray.DynamicArray!FallbackOp ops;
	fp.dynarray.DynamicArray!uint callArgSlots;
	uint valueSlotCount = 0;
	uint parameterCount = 0;
	uint frameBytes = 0;
	bool compiled = false;
}

private struct FallbackRuntime {
	doir.core.jit.JitHostApi host;
	fp.dynarray.DynamicArray!CompiledFallback functions;
	const(char)[] failureMessage;
	bool failed = false;
}

private void freeCompiledFallback(ref CompiledFallback compiled) {
	fp.dynarray.free(compiled.ops);
	fp.dynarray.free(compiled.callArgSlots);
	compiled = CompiledFallback.init;
}

// wrapper: C-ABI callback required by `JitBackendPlugin.supported`
private extern(C) bool fallbackSupported() { return true; }

private extern(C) void* fallbackCreateRuntime(doir.core.jit.JitHostApi* hostApi) @trusted {
	if (hostApi is null) return null;
	if (hostApi.ecrsRegistry !is null) ecrs.registry.attachRegistry(hostApi.ecrsRegistry);
	auto state = cast(FallbackRuntime*) fp.pointer.allocator(null, FallbackRuntime.sizeof);
	if (state is null) return null;
	*state = FallbackRuntime.init;
	state.host = *hostApi;
	return state;
}

private extern(C) void fallbackDestroyRuntime(void* raw) @trusted {
	if (raw is null) return;
	auto state = cast(FallbackRuntime*) raw;
	foreach (ref compiled; fp.dynarray.slice(state.functions))
		freeCompiledFallback(compiled);
	fp.dynarray.free(state.functions);
	cast(void) fp.pointer.allocator(state, 0);
}

private extern(C) size_t fallbackAllocateSlot(void* raw) @trusted {
	auto state = cast(FallbackRuntime*) raw;
	if (state is null) return fp.pointer.notFound;
	immutable slot = fp.dynarray.size(state.functions);
	if (!fp.dynarray.pushBack(state.functions, CompiledFallback.init)) return fp.pointer.notFound;
	return slot;
}

private extern(C) const(char)* fallbackLastFailure(const(void)* raw, size_t* length) @trusted {
	const state = cast(const(FallbackRuntime)*) raw;
	if (state is null || state.failureMessage.length == 0) {
		if (length !is null) *length = 0;
		return null;
	}
	if (length !is null) *length = state.failureMessage.length;
	return state.failureMessage.ptr;
}

private struct ValueMapEntry {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	uint parent = 0;
	uint canonical = 0;
}

private struct LabelEntry {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	uint instructionIndex = 0;
}

private struct CompilerState {
	FallbackRuntime* runtime = null;
	doir.core.evaluation.Evaluation* evaluation = null;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	CompiledFallback* output = null;
	fp.dynarray.DynamicArray!ValueMapEntry values;
	fp.dynarray.DynamicArray!LabelEntry labels;
}

private void freeCompilerState(ref CompilerState state) {
	fp.dynarray.free(state.values);
	fp.dynarray.free(state.labels);
}

private size_t findMappedValue(ref const CompilerState state, ecrs.registry.EntityId entity) {
	foreach (i, ref entry; fp.dynarray.slice(state.values))
		if (entry.entity == entity) return i;
	return fp.pointer.notFound;
}

private uint findValueRoot(ref CompilerState state, uint index) {
	uint root = index;
	while (state.values[root].parent != root) root = state.values[root].parent;
	return root;
}

private uint slotOfEntity(ref CompilerState state, ecrs.registry.EntityId entity) {
	immutable found = findMappedValue(state, entity);
	if (found == fp.pointer.notFound) return noValueSlot;
	return state.values[findValueRoot(state, cast(uint) found)].canonical;
}

private bool assignFallbackValueSlots(ref CompilerState state) {
	auto store = state.evaluation.store;
	foreach (parameter; fp.dynarray.slice(state.lowered.parameters)) {
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueMapEntry(parameter, index, index))) return false;
	}
	state.output.parameterCount = cast(uint) fp.dynarray.size(state.lowered.parameters);
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	foreach (statement; statements) {
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueMapEntry(statement, index, index))) return false;
	}
	foreach (statement; statements) {
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[128] builtinBuf;
		if (doir.core.profile.builtinPath(*state.evaluation, callee, builtinBuf) != "assembler.share_register") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null || fp.dynarray.size(inputs.related) < 2) continue;
		immutable first = findMappedValue(state, inputs.related[0]);
		immutable second = findMappedValue(state, inputs.related[1]);
		if (first == fp.pointer.notFound || second == fp.pointer.notFound) continue;
		immutable rootA = findValueRoot(state, cast(uint) first);
		immutable rootB = findValueRoot(state, cast(uint) second);
		if (rootA != rootB) state.values[rootB].parent = rootA;
	}
	uint nextCanonical = 0;
	foreach (i, ref entry; fp.dynarray.slice(state.values)) {
		if (entry.parent == cast(uint) i) {
			entry.canonical = nextCanonical;
			nextCanonical += 1;
		}
	}
	state.output.valueSlotCount = nextCanonical;
	return true;
}

private bool compileStatementToFallback(ref CompilerState state, ecrs.registry.EntityId statement, ref FallbackOp instruction) {
	auto store = state.evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	char[256] buffer;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(*state.evaluation, callee, buffer);
	instruction.destSlot = slotOfEntity(state, statement);
	if (arguments.length >= 1) instruction.firstArg = slotOfEntity(state, arguments[0]);
	if (arguments.length >= 2) instruction.secondArg = slotOfEntity(state, arguments[1]);
	const builtin = doir.core.profile.builtinPath(*state.evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register" || path == "place_label") {
		instruction.kind = OpKind.nop;
		return true;
	}
	if (path == "return") {
		instruction.kind = OpKind.returnValue;
		if (arguments.length == 0) instruction.firstArg = noValueSlot;
		return true;
	}
	if (path == "halt") {
		instruction.kind = OpKind.halt;
		return true;
	}
	if (path == "jump_to" || path == "jump_to_if") {
		instruction.kind = path == "jump_to_if" ? OpKind.jumpIf : OpKind.jump;
		immutable labelIndex = path == "jump_to_if" ? 1 : 0;
		ecrs.registry.EntityId labelEntity = arguments[labelIndex];
		if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, labelEntity))
			if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) labelEntity = constant.entity;
		instruction.targetPc = labelEntity;
		return true;
	}
	if (path == "comptime_to_runtime") {
		instruction.kind = OpKind.loadConst;
		if (arguments.length >= 1)
			if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, arguments[0])) instruction.immediate = constant.bits;
		return true;
	}
	if (path == "copy" || path == "reinterpret_bits") {
		instruction.kind = OpKind.copy;
		instruction.firstArg = slotOfEntity(state, arguments[path == "copy" ? 1 : 0]);
		return true;
	}
	return compileExtendedFallbackOp(state, statement, path, arguments, instruction);
}

private bool compileExtendedFallbackOp(ref CompilerState state, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, ref FallbackOp instruction) {
	if (fp.string.startsWith(path, "stack.")) return compileFallbackStackOp(state, statement, path, arguments, instruction);
	if (fp.string.startsWith(path, "pointers.") || path == "types.field_pointer") return compileFallbackPointerOp(state, statement, path, arguments, instruction);
	if (path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert" || path == "would_overflow.truncate") {
		instruction.kind = path == "would_overflow.truncate" ? OpKind.wouldOverflowTruncate : OpKind.convertOp;
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[0]);
		instruction.rightNumber = numberOfEntity(*state.evaluation, statement);
		return true;
	}
	if (path == "square_root" || path == "is_infinite" || path == "is_not_a_number") {
		instruction.kind = path == "square_root" ? OpKind.squareRoot : (path == "is_infinite" ? OpKind.isInfinite : OpKind.isNotANumber);
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[0]);
		return true;
	}
	if (!doir.core.regalloc.wouldOverflowOf(path).isNull) {
		instruction.kind = OpKind.wouldOverflowOp;
		instruction.operation = doir.core.regalloc.wouldOverflowOf(path).get;
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[0]);
		return true;
	}
	if (!doir.core.regalloc.operationOf(path).isNull) {
		instruction.kind = OpKind.numericOp;
		instruction.operation = doir.core.regalloc.operationOf(path).get;
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[0]);
		return true;
	}
	if (path == "diagnostics.assert") {
		instruction.kind = OpKind.assertHook;
		if (arguments.length >= 2 && state.evaluation.strings !is null)
			if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*state.evaluation.store, arguments[1]))
				if (constant.kind == doir.core.components.semantics.ComptimeKind.bytes)
					instruction.message = doir.core.strings.text(*state.evaluation.strings, doir.core.strings.StringId(cast(uint) constant.bits));
		return true;
	}
	instruction.kind = OpKind.directCall;
	immutable targetSlot = state.runtime.host.resolveSlot(state.runtime.host.hostContext, statement);
	if (targetSlot == fp.pointer.notFound) return false;
	instruction.immediate = targetSlot;
	instruction.callArgStart = cast(uint) fp.dynarray.size(state.output.callArgSlots);
	instruction.callArgCount = cast(uint) arguments.length;
	foreach (argument; arguments)
		if (!fp.dynarray.pushBack(state.output.callArgSlots, slotOfEntity(state, argument))) return false;
	return true;
}

private doir.core.primitives.Number numberOfEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	return declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(evaluation, declared.type);
}

private bool compileFallbackStackOp(ref CompilerState state, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, ref FallbackOp instruction) {
	if (path == "stack.allocate") {
		uint sizeBytes = 8, alignBytes = 8;
		if (arguments.length >= 1)
			if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*state.evaluation.store, arguments[0]))
				if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) {
					immutable layout = doir.core.types.layoutOf(*state.evaluation, doir.core.types.demandThrough(*state.evaluation, constant.entity));
					if (!layout.isNull) {
						immutable bytes = doir.core.types.storage(layout.get) / 8;
						immutable alignVal = doir.core.types.storedAlignment(layout.get) / 8;
						sizeBytes = bytes == 0 ? 1 : cast(uint) bytes;
						alignBytes = alignVal == 0 ? 1 : cast(uint) alignVal;
					}
				}
		immutable aligned = cast(uint) fp.algorithms.alignUp(state.output.frameBytes, alignBytes);
		state.output.frameBytes = aligned + sizeBytes;
		instruction.kind = OpKind.stackAlloc;
		instruction.immediate = aligned;
		return true;
	}
	if (path == "stack.top") {
		instruction.kind = OpKind.stackTop;
		return true;
	}
	if (path == "stack.load") {
		instruction.kind = OpKind.stackLoad;
		instruction.leftNumber = numberOfEntity(*state.evaluation, statement);
		return true;
	}
	if (path == "stack.store") {
		instruction.kind = OpKind.stackStore;
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[0]);
		return true;
	}
	if (path == "stack.push") {
		instruction.kind = OpKind.stackPush;
		return true;
	}
	if (path == "stack.pop") {
		instruction.kind = OpKind.stackPop;
		return true;
	}
	return false;
}

private bool compileFallbackPointerOp(ref CompilerState state, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, ref FallbackOp instruction) {
	if (path == "pointers.null") {
		instruction.kind = OpKind.loadConst;
		instruction.immediate = 0;
		return true;
	}
	if (path == "pointers.is_null") {
		instruction.kind = OpKind.pointerIsNull;
		return true;
	}
	if (path == "pointers.load") {
		instruction.kind = OpKind.pointerLoad;
		instruction.leftNumber = numberOfEntity(*state.evaluation, statement);
		return true;
	}
	if (path == "pointers.store") {
		instruction.kind = OpKind.pointerStore;
		instruction.leftNumber = numberOfEntity(*state.evaluation, arguments[1]);
		return true;
	}
	if (path == "pointers.offset") {
		instruction.kind = OpKind.pointerOffset;
		return true;
	}
	if (path == "pointers.difference") {
		instruction.kind = OpKind.pointerDifference;
		return true;
	}
	if (path == "pointers.element_pointer") {
		const ptrType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*state.evaluation.store, arguments[0]);
		instruction.kind = OpKind.pointerElement;
		instruction.immediate = ptrType is null ? 1 : doir.core.regalloc.pointeeStrideBytes(*state.evaluation, ptrType.type);
		return true;
	}
	const ptrType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*state.evaluation.store, arguments[0]);
	const fieldConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*state.evaluation.store, arguments[1]);
	immutable isEntity = fieldConst !is null && fieldConst.kind == doir.core.components.semantics.ComptimeKind.entity;
	immutable fieldEntity = isEntity ? fieldConst.entity : arguments[1];
	immutable layout = ptrType is null ? doir.core.regalloc.FieldLayout.init : doir.core.regalloc.fieldLayoutOf(*state.evaluation, ptrType.type, fieldEntity);
	if (!layout.found) return false;
	if (path == "types.field_pointer") {
		instruction.kind = OpKind.fieldPointer;
		instruction.immediate = layout.bitOffset / 8;
		return true;
	}
	if (path == "pointers.load_field") {
		instruction.kind = OpKind.loadFieldBits;
		instruction.immediate = layout.bitOffset;
		instruction.leftNumber = layout.number;
		return true;
	}
	if (path == "pointers.store_field" && arguments.length >= 3) {
		instruction.kind = OpKind.storeFieldBits;
		instruction.immediate = layout.bitOffset;
		instruction.leftNumber = layout.number;
		instruction.secondArg = slotOfEntity(state, arguments[2]);
		return true;
	}
	return false;
}

private extern(C) bool fallbackCompileSlot(void* raw, size_t slot, doir.core.evaluation.Evaluation* evaluation, const(doir.core.lowering.LoweredFunction)* lowered, const(doir.core.regalloc.AllocationResult)*, const(doir.core.regalloc.RegisterProfile)*, doir.core.jit.JitCompiledSlot* output) @trusted {
	auto runtime = cast(FallbackRuntime*) raw;
	if (runtime is null || evaluation is null || lowered is null || output is null || slot >= fp.dynarray.size(runtime.functions))
		return false;
	freeCompiledFallback(runtime.functions[slot]);
	CompiledFallback compiled;
	bool ownCompiled = true;
	scope(exit) if (ownCompiled) freeCompiledFallback(compiled);
	CompilerState state;
	state.runtime = runtime;
	state.evaluation = evaluation;
	state.lowered = lowered;
	state.output = &compiled;
	scope(exit) freeCompilerState(state);
	if (!assignFallbackValueSlots(state)) return false;

	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root).related);
	foreach (i, statement; statements) {
		immutable callee = doir.core.types.through(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*evaluation.store, statement).callee);
		char[256] buffer;
		if (doir.core.folding.stdPath(*evaluation, callee, buffer) == "place_label")
			if (!fp.dynarray.pushBack(state.labels, LabelEntry(statement, cast(uint) i))) return false;
		FallbackOp instruction;
		if (!compileStatementToFallback(state, statement, instruction)) return false;
		if (!fp.dynarray.pushBack(compiled.ops, instruction)) return false;
	}
	foreach (ref instruction; fp.dynarray.slice(compiled.ops)) {
		if (instruction.kind != OpKind.jump && instruction.kind != OpKind.jumpIf) continue;
		bool found = false;
		foreach (ref label; fp.dynarray.slice(state.labels))
			if (label.entity == instruction.targetPc) {
				instruction.targetPc = label.instructionIndex;
				found = true;
				break;
			}
		if (!found) return false;
	}
	compiled.frameBytes = cast(uint) fp.algorithms.alignUp(compiled.frameBytes, 16);
	compiled.compiled = true;
	runtime.functions[slot] = compiled;
	ownCompiled = false;
	output.entry = null;
	output.codeSize = cast(uint) fp.dynarray.size(runtime.functions[slot].ops);
	output.isNativeEntry = false;
	return true;
}

private ulong readMemBits(const(ubyte)* address, ulong width) @trusted {
	if (width <= 8) return width == 1 ? (address[0] & 1) : address[0];
	ulong value = 0;
	immutable byteCount = width <= 16 ? 2 : (width <= 32 ? 4 : 8);
	foreach (i; 0 .. byteCount) value |= cast(ulong) address[i] << (i * 8);
	return value;
}

private void writeMemBits(ubyte* address, ulong width, ulong value) @trusted {
	immutable byteCount = width <= 8 ? 1 : (width <= 16 ? 2 : (width <= 32 ? 4 : 8));
	foreach (i; 0 .. byteCount) address[i] = cast(ubyte) ((value >> (i * 8)) & 0xFF);
}

private ulong readBitField(const(ubyte)* base, ulong bitOffset, ulong bitWidth) @trusted {
	ulong value = 0;
	foreach (bit; 0 .. bitWidth) {
		immutable total = bitOffset + bit;
		if (((base[cast(size_t) (total / 8)] >> (total % 8)) & 1) != 0) value |= (1UL << bit);
	}
	return value;
}

private void writeBitField(ubyte* base, ulong bitOffset, ulong bitWidth, ulong value) @trusted {
	foreach (bit; 0 .. bitWidth) {
		immutable total = bitOffset + bit;
		auto cell = &base[cast(size_t) (total / 8)];
		immutable ubyte mask = cast(ubyte) (1u << (total % 8));
		if (((value >> bit) & 1) != 0) *cell |= mask;
		else *cell &= cast(ubyte) ~mask;
	}
}

private bool evalFallbackPrimitive(ref FallbackRuntime runtime, ref const FallbackOp instruction, ulong leftBits, ulong rightBits, ref ulong answerBits) @trusted {
	doir.core.primitives.Answer answer;
	if (instruction.kind == OpKind.numericOp) answer = doir.core.primitives.evaluate(instruction.operation, instruction.leftNumber, leftBits, rightBits);
	else if (instruction.kind == OpKind.convertOp) answer = doir.core.primitives.convert(instruction.leftNumber, instruction.rightNumber, leftBits);
	else if (instruction.kind == OpKind.wouldOverflowOp) answer = doir.core.primitives.wouldOverflow(instruction.operation, instruction.leftNumber, leftBits, rightBits);
	else if (instruction.kind == OpKind.wouldOverflowTruncate) {
		immutable narrowed = doir.core.primitives.convert(instruction.leftNumber, instruction.rightNumber, leftBits);
		immutable widened = doir.core.primitives.convert(instruction.rightNumber, instruction.leftNumber, narrowed.bits);
		answer = doir.core.primitives.Answer(widened.bits != (leftBits & doir.core.primitives.maskOf(instruction.leftNumber.width)) ? 1 : 0);
	} else if (instruction.kind == OpKind.squareRoot) {
		if (instruction.leftNumber.width == 32) {
			uint raw = cast(uint) leftBits;
			float root = llvmSqrtF32(*cast(float*) &raw);
			answer = doir.core.primitives.Answer(*cast(uint*) &root);
		} else {
			double root = llvmSqrtF64(*cast(double*) &leftBits);
			answer = doir.core.primitives.Answer(*cast(ulong*) &root);
		}
	} else if (instruction.kind == OpKind.isInfinite) {
		immutable isInf = instruction.leftNumber.width == 32
			? (cast(uint) leftBits & 0x7FFF_FFFFu) == 0x7F80_0000u
			: (leftBits & 0x7FFF_FFFF_FFFF_FFFFUL) == 0x7FF0_0000_0000_0000UL;
		answer = doir.core.primitives.Answer(isInf ? 1 : 0);
	} else {
		immutable bool isNan = instruction.leftNumber.width == 32
			? (() @trusted { uint raw = cast(uint) leftBits; float value = *cast(float*) &raw; return value != value; })()
			: (*cast(double*) &leftBits) != (*cast(double*) &leftBits);
		answer = doir.core.primitives.Answer(isNan ? 1 : 0);
	}
	if (answer.status != doir.core.primitives.Status.defined) {
		runtime.failed = true;
		runtime.failureMessage = "undefined primitive operation in doir-fallback";
		return false;
	}
	answerBits = answer.bits;
	return true;
}

private ulong evalFallbackMemoryOp(ref const FallbackOp instruction, ulong leftVal, ulong rightVal, const(ubyte)* framePointer, ref ubyte* stackPointer) @trusted {
	switch (instruction.kind) {
		case OpKind.stackAlloc:
			return cast(ulong) cast(size_t) (framePointer + instruction.immediate);
		case OpKind.stackTop:
			return cast(ulong) cast(size_t) stackPointer;
		case OpKind.stackLoad:
			return readMemBits(stackPointer + cast(size_t) leftVal, instruction.leftNumber.width);
		case OpKind.stackStore:
			writeMemBits(stackPointer + cast(size_t) rightVal, instruction.leftNumber.width, leftVal);
			return leftVal;
		case OpKind.stackPush:
			stackPointer -= cast(size_t) leftVal;
			return cast(ulong) cast(size_t) stackPointer;
		case OpKind.stackPop:
			stackPointer += cast(size_t) leftVal;
			return cast(ulong) cast(size_t) stackPointer;
		case OpKind.pointerLoad:
			return readMemBits(cast(const(ubyte)*) cast(size_t) leftVal, instruction.leftNumber.width);
		case OpKind.pointerStore:
			writeMemBits(cast(ubyte*) cast(size_t) leftVal, instruction.leftNumber.width, rightVal);
			return rightVal;
		case OpKind.pointerOffset:
			return leftVal + rightVal;
		case OpKind.pointerElement:
			return leftVal + rightVal * instruction.immediate;
		case OpKind.pointerDifference:
			return leftVal - rightVal;
		case OpKind.pointerIsNull:
			return leftVal == 0 ? 1 : 0;
		case OpKind.fieldPointer:
			return leftVal + instruction.immediate;
		case OpKind.loadFieldBits:
			return readBitField(cast(const(ubyte)*) cast(size_t) leftVal, instruction.immediate, instruction.leftNumber.width);
		case OpKind.storeFieldBits:
			writeBitField(cast(ubyte*) cast(size_t) leftVal, instruction.immediate, instruction.leftNumber.width, rightVal);
			return rightVal & doir.core.primitives.maskOf(instruction.leftNumber.width);
		default:
			return 0;
	}
}

private bool prepareFallbackSlot(ref FallbackRuntime runtime, size_t slot, size_t depth) {
	if (depth >= maxCallDepth || slot >= fp.dynarray.size(runtime.functions)) {
		runtime.failed = true;
		runtime.failureMessage = "doir-fallback recursion depth or slot limit exceeded";
		return false;
	}
	if (!runtime.functions[slot].compiled) {
		if (runtime.host.compileLazy is null || !runtime.host.compileLazy(runtime.host.hostContext, slot)) {
			runtime.failed = true;
			runtime.failureMessage = "doir-fallback failed to lazily compile callee";
			return false;
		}
	}
	return true;
}

// bounded: `maxCallDepth`, checked on every recursive entry
private bool executeFallbackFrame(ref FallbackRuntime runtime, size_t slot, const(ulong)[] arguments, ubyte* stackTop, ubyte* stackLimit, size_t depth, ref ulong result) @trusted {
	if (!prepareFallbackSlot(runtime, slot, depth)) return false;
	immutable frameBytes = runtime.functions[slot].frameBytes;
	immutable valueSlotCount = runtime.functions[slot].valueSlotCount;
	immutable parameterCount = runtime.functions[slot].parameterCount;
	if (cast(size_t) (stackTop - stackLimit) < frameBytes) {
		runtime.failed = true;
		runtime.failureMessage = "doir-fallback stack overflow";
		return false;
	}
	const framePointer = stackTop - frameBytes;
	ubyte* stackPointer = stackTop - frameBytes;
	fp.dynarray.DynamicArray!ulong registers;
	scope(exit) fp.dynarray.free(registers);
	if (!fp.dynarray.resize(registers, valueSlotCount)) return false;
	foreach (i, value; arguments)
		if (i < parameterCount && i < valueSlotCount) registers[i] = value;

	size_t instructionIndex = 0;
	immutable instructionCount = fp.dynarray.size(runtime.functions[slot].ops);
	while (instructionIndex < instructionCount) {
		const instruction = runtime.functions[slot].ops[instructionIndex];
		immutable leftVal = instruction.firstArg == noValueSlot ? 0 : registers[instruction.firstArg];
		immutable rightVal = instruction.secondArg == noValueSlot ? 0 : registers[instruction.secondArg];
		ulong produced = 0;
		bool writeDest = instruction.destSlot != noValueSlot;
		if (instruction.kind == OpKind.nop) {
			writeDest = false;
		} else if (instruction.kind == OpKind.loadConst) {
			produced = instruction.immediate;
		} else if (instruction.kind == OpKind.copy) {
			produced = leftVal;
		} else if (instruction.kind == OpKind.jump) {
			instructionIndex = instruction.targetPc;
			continue;
		} else if (instruction.kind == OpKind.jumpIf) {
			if ((leftVal & 1) != 0) {
				instructionIndex = instruction.targetPc;
				continue;
			}
			writeDest = false;
		} else if (instruction.kind == OpKind.returnValue || instruction.kind == OpKind.halt) {
			result = (instruction.kind == OpKind.returnValue && instruction.firstArg != noValueSlot) ? leftVal : 0;
			return true;
		} else if (instruction.kind == OpKind.assertHook) {
			writeDest = false;
			if ((leftVal & 1) == 0) {
				runtime.failed = true;
				runtime.failureMessage = instruction.message.length != 0 ? instruction.message : "runtime assertion failed";
				return false;
			}
		} else if (instruction.kind == OpKind.directCall) {
			ulong[16] callArguments = 0;
			foreach (argIndex; 0 .. instruction.callArgCount)
				callArguments[argIndex] = registers[runtime.functions[slot].callArgSlots[instruction.callArgStart + argIndex]];
			if (!executeFallbackFrame(runtime, cast(size_t) instruction.immediate, callArguments[0 .. instruction.callArgCount], stackPointer, stackLimit, depth + 1, produced))
				return false;
		} else if (instruction.kind >= OpKind.numericOp && instruction.kind <= OpKind.isNotANumber) {
			if (!evalFallbackPrimitive(runtime, instruction, leftVal, rightVal, produced)) return false;
		} else {
			produced = evalFallbackMemoryOp(instruction, leftVal, rightVal, framePointer, stackPointer);
		}
		if (writeDest) registers[instruction.destSlot] = produced;
		++instructionIndex;
	}
	result = 0;
	return true;
}

private extern(C) bool fallbackCallSlot(void* raw, size_t slot, const(ulong)* arguments, const(doir.core.regalloc.RegisterClass)*, size_t argumentCount, doir.core.regalloc.RegisterClass, ulong* result) @trusted {
	auto runtime = cast(FallbackRuntime*) raw;
	if (runtime is null || result is null) return false;
	runtime.failed = false;
	runtime.failureMessage = null;
	auto stackBuffer = fp.pointer.allocate!ubyte(fallbackStackBytes);
	if (stackBuffer is null) return false;
	scope(exit) fp.pointer.free(stackBuffer);
	const argSlice = argumentCount == 0 ? null : arguments[0 .. argumentCount];
	return executeFallbackFrame(*runtime, slot, argSlice, stackBuffer + fallbackStackBytes, stackBuffer, 0, *result);
}

private static immutable doir.core.jit.JitBackendPlugin fallbackPluginVtable = doir.core.jit.JitBackendPlugin(doir.core.jit.jitBackendAbiVersion, "doir-fallback", &fallbackSupported, null, &fallbackCreateRuntime, &fallbackDestroyRuntime, &fallbackAllocateSlot, null, &fallbackCompileSlot, &fallbackCallSlot, null, &fallbackLastFailure);


// --- Phase 8 differential, seeded-lazy, dynamic-plugin, and timing tests -----

version(unittest) {
	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tpointer : (T: type) -> type\n\talways_comptime : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n\tpacked : (T: type) -> type\n\tdisable_lowering_provenance : () -> void\n"
		~ "\tassembler : namespace = {\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu16 : alias = machine.u16\n\tu32 : alias = machine.u32\n\tu64 : alias = machine.u64\n"
		~ "\ti8 : alias = machine.i8\n\ti16 : alias = machine.i16\n\ti32 : alias = machine.i32\n\ti64 : alias = machine.i64\n"
		~ "\tf32 : alias = machine.f32\n\tf64 : alias = machine.f64\n\tpointer_sized : alias = machine.pointer_sized\n\tpointer_difference : alias = machine.pointer_difference\n"
		~ "\tc_string : type = compiler.pointer(u8)\n\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t\tentity_of_t : type = (T: deduced type, v: T) -> entity\n\t\t_ : type = compiler.always_comptime(entity_of_t)\n\t\tentity_of : entity_of_t\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n\trun_block : (b: block) -> _\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n\tfor : (i: block, c: block, s: block, b: block) -> void\n"
		~ "\tcopy : (T: type, v: T) -> T\n\treinterpret_bits : (Tin: deduced type, v: Tin, Tout: deduced type) -> Tout\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tlogical_and : (a: u1, b: u1) -> u1\n\tlogical_or : (a: u1, b: u1) -> u1\n"
		~ "\tbitwise_and : (T: deduced type, a: T, b: T) -> T\n\tbitwise_or : (T: deduced type, a: T, b: T) -> T\n\tbitwise_xor : (T: deduced type, a: T, b: T) -> T\n\tbitwise_not : (T: deduced type, a: T) -> T\n"
		~ "\tshift_left : (T: deduced type, a: T, b: T) -> T\n\tshift_right : (T: deduced type, a: T, b: T) -> T\n"
		~ "\tsquare_root : (T: deduced type, v: T) -> T\n\tis_infinite : (T: deduced type, v: T) -> u1\n\tis_not_a_number : (T: deduced type, v: T) -> u1\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tnumbers : namespace = {\n\t\twiden : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t\ttruncate : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t\tfloat_convert : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t}\n"
		~ "\twould_overflow : namespace = {\n"
		~ "\t\tadd : (T: deduced type, a: T, b: T) -> u1\n\t\tsubtract : (T: deduced type, a: T, b: T) -> u1\n\t\tmultiply : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t\tdivide : (T: deduced type, a: T, b: T) -> u1\n\t\tnegate : (T: deduced type, v: T) -> u1\n\t\tshift_left : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tinteger : namespace = {\n"
		~ "\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tsubtract : (T: deduced type, a: T, b: T) -> T\n\t\tmultiply : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t\tremainder : (T: deduced type, a: T, b: T) -> T\n\t\tnegate : (T: deduced type, v: T) -> T\n"
		~ "\t\tmax : (T: deduced type, a: T, b: T) -> T\n\t\tmin : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tis_equal : (T: deduced type, a: T, b: T) -> u1\n\t\tis_not_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t\tis_greater : (T: deduced type, a: T, b: T) -> u1\n\t\tis_greater_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t\tis_negative : (T: deduced type, v: T) -> u1\n\t\tis_positive : (T: deduced type, v: T) -> u1\n"
		~ "\t}\n"
		~ "\tfloat : namespace = {\n"
		~ "\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tsubtract : (T: deduced type, a: T, b: T) -> T\n\t\tmultiply : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t\tremainder : (T: deduced type, a: T, b: T) -> T\n\t\tnegate : (T: deduced type, v: T) -> T\n"
		~ "\t\tmax : (T: deduced type, a: T, b: T) -> T\n\t\tmin : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tis_equal : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\ttypes : namespace = {\n\t\tfield_pointer : (Tret: deduced type, Tobj: deduced type, o: Tobj, f: meta.entity) -> Tret\n\t}\n"
		~ "\tpointers : namespace = {\n"
		~ "\t\tload : (T: deduced type, p: T) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv) -> Tv\n"
		~ "\t\toffset : (T: deduced type, p: T, d: pointer_difference) -> T\n\t\telement_pointer : (T: deduced type, p: T, i: pointer_sized) -> T\n"
		~ "\t\tdifference : (T: deduced type, a: T, b: T) -> pointer_difference\n\t\tis_null : (T: deduced type, p: T) -> u1\n"
		~ "\t\tload_field : (T: deduced type, Tv: deduced type, p: T, f: meta.entity) -> Tv\n\t\tstore_field : (T: deduced type, Tv: deduced type, p: T, f: meta.entity, v: Tv) -> Tv\n"
		~ "\t\tnull : (T: deduced type) -> T\n"
		~ "\t}\n"
		~ "\tdiagnostics : namespace = {\n\t\tassert : (c: u1, msg: c_string) -> void\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId program;
	}

	private void openFixture(ref Fixture fixture, const(char)[] source) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.program = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, source).get.root;
		immutable stdRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, testStd).get.root;
		immutable machineRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, doir.core.machine.source).get.root;
		immutable builtinRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, testBuiltin).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.program), "adds program level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, stdRoot), "adds std level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, machineRoot), "adds machine level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, builtinRoot), "adds builtin level");
		fixture.evaluation.program = fixture.program;
		foreach_reverse (level; fp.dynarray.slice(fixture.evaluation.levels))
			assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(fixture.evaluation, level), "level evaluates cleanly");
	}

	private void closeFixture(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	private void checkThreeWay(ref Fixture fixture, const(char)[] name, const(ulong)[] arguments, ulong expected) {
		static immutable string[3] backendNames = ["x64", "mizu", "doir-fallback"];
		foreach (backend; backendNames) {
			if (backend == "x64" && !doir.core.backends.x64.supported) continue;
			auto jit = createDefaultJit(fixture.evaluation);
			scope(exit) doir.core.jit.free(jit);
			assert(doir.core.jit.selectBackend(jit, backend), "selects backend plugin");
			ulong answer;
			answer = 0;
			assert(doir.core.jit.call(jit, name, arguments, answer), "call succeeds across backend");
			assert(answer == expected, "backend answer matches expected bit pattern");
			doir.core.jit.validateInvariants(jit);
		}
	}
}

@system unittest { // 3-way differential corpus: x64 == mizu == doir-fallback across loops, memory, structs, floats, conversions, overflow, and 8 args
	Fixture fixture;
	openFixture(fixture, "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "pair_t : type = {\n\tfirst : std.u64\n\tsecond : std.u32\n\tflag : std.u1\n}\n"
		~ "pair_ptr : type = compiler.pointer(pair_t)\n"
		~ "u32_ptr : type = compiler.pointer(std.u32)\n"
		~ "sum_for : (n: std.u64) -> std.u64 = {\n"
		~ "\tacc : u64_ptr = std.stack.allocate(std.u64)\n\tidx : u64_ptr = std.stack.allocate(std.u64)\n"
		~ "\tz_c : std.u64 = 0\n\to_c : std.u64 = 1\n\tz : std.u64 = std.comptime_to_runtime(z_c)\n\to : std.u64 = std.comptime_to_runtime(o_c)\n"
		~ "\tinit_b : block = {\n\t\t_ : std.u64 = std.pointers.store(acc, z)\n\t\t_ : std.u64 = std.pointers.store(idx, z)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\tcond_b : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\tg : std.u1 = std.integer.is_less_equal(i, n)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
		~ "\tstep_b : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\tnext : std.u64 = std.integer.add(i, o)\n\t\t_ : std.u64 = std.pointers.store(idx, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\tbody_b : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\ta : std.u64 = std.pointers.load(acc)\n\t\ts : std.u64 = std.integer.add(a, i)\n\t\t_ : std.u64 = std.pointers.store(acc, s)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.for(init_b, cond_b, step_b, body_b)\n"
		~ "\tout : std.u64 = std.pointers.load(acc)\n\t_ : _ = std.return(out)\n}\n"
		~ "struct_ops : (a: std.u64, b: std.u32, f: std.u1) -> std.u64 = {\n"
		~ "\tp : pair_ptr = std.stack.allocate(pair_t)\n"
		~ "\tf_first : std.meta.entity = std.meta.entity_of(pair_t.first)\n"
		~ "\tf_second : std.meta.entity = std.meta.entity_of(pair_t.second)\n"
		~ "\tf_flag : std.meta.entity = std.meta.entity_of(pair_t.flag)\n"
		~ "\t_ : std.u64 = std.pointers.store_field(p, f_first, a)\n"
		~ "\t_ : std.u32 = std.pointers.store_field(p, f_second, b)\n"
		~ "\t_ : std.u1 = std.pointers.store_field(p, f_flag, f)\n"
		~ "\tfp_second : u32_ptr = std.types.field_pointer(p, f_second)\n"
		~ "\tgot_b : std.u32 = std.pointers.load(fp_second)\n"
		~ "\tgot_a : std.u64 = std.pointers.load_field(p, f_first)\n"
		~ "\tgot_f : std.u1 = std.pointers.load_field(p, f_flag)\n"
		~ "\tw_b : std.u64 = std.numbers.widen(got_b)\n\tw_f : std.u64 = std.numbers.widen(got_f)\n"
		~ "\ts1 : std.u64 = std.integer.add(got_a, w_b)\n\ts2 : std.u64 = std.integer.add(s1, w_f)\n\t_ : _ = std.return(s2)\n}\n"
		~ "signed_ovf : (a: std.i8, b: std.i8) -> std.u64 = {\n"
		~ "\tovf : std.u1 = std.would_overflow.add(a, b)\n\tdiv : std.i8 = std.integer.divide(a, b)\n\tsum : std.i8 = std.integer.add(a, b)\n"
		~ "\tw_ovf : std.u64 = std.numbers.widen(ovf)\n\tw_div : std.u64 = std.numbers.widen(div)\n\tw_sum : std.u64 = std.numbers.widen(sum)\n"
		~ "\ts8_c : std.u64 = 8\n\ts16_c : std.u64 = 16\n\ts8 : std.u64 = std.comptime_to_runtime(s8_c)\n\ts16 : std.u64 = std.comptime_to_runtime(s16_c)\n"
		~ "\tmask_c : std.u64 = 255\n\tmask : std.u64 = std.comptime_to_runtime(mask_c)\n"
		~ "\td_m : std.u64 = std.bitwise_and(w_div, mask)\n\ts_m : std.u64 = std.bitwise_and(w_sum, mask)\n"
		~ "\tp1 : std.u64 = std.shift_left(d_m, s8)\n\tp2 : std.u64 = std.shift_left(w_ovf, s16)\n"
		~ "\tr1 : std.u64 = std.bitwise_or(s_m, p1)\n\tr2 : std.u64 = std.bitwise_or(r1, p2)\n\t_ : _ = std.return(r2)\n}\n"
		~ "float_math : (x: std.f64, y: std.f64) -> std.f64 = {\n"
		~ "\trem : std.f64 = std.float.remainder(x, y)\n\troot : std.f64 = std.square_root(y)\n\tsum : std.f64 = std.float.add(rem, root)\n\t_ : _ = std.return(sum)\n}\n"
		~ "eight_args : (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64, h: std.u64) -> std.u64 = {\n"
		~ "\ts1 : std.u64 = std.integer.add(a, b)\n\ts2 : std.u64 = std.integer.add(c, d)\n\ts3 : std.u64 = std.integer.add(e, f)\n\ts4 : std.u64 = std.integer.add(g, h)\n"
		~ "\tp1 : std.u64 = std.integer.add(s1, s2)\n\tp2 : std.u64 = std.integer.add(s3, s4)\n\tout : std.u64 = std.integer.add(p1, p2)\n\t_ : _ = std.return(out)\n}\n");
	scope(exit) closeFixture(fixture);

	ulong[1] forArgs = [10];
	checkThreeWay(fixture, "sum_for", forArgs[], 55);

	ulong[3] structArgs = [1000, 42, 1];
	checkThreeWay(fixture, "struct_ops", structArgs[], 1043);

	// i8(-128) + i8(-1) overflows (1), div wraps to -128 (0x80), sum wraps to 127 (0x7F).
	ulong[2] signedArgs = [0x80, 0xFF];
	checkThreeWay(fixture, "signed_ovf", signedArgs[], (1UL << 16) | (0x80UL << 8) | 0x7FUL);

	double sevenHalf = 7.5, four = 4.0, expectedFloat = 5.5;
	ulong[2] floatArgs = [*(() @trusted => cast(ulong*) &sevenHalf)(), *(() @trusted => cast(ulong*) &four)()];
	checkThreeWay(fixture, "float_math", floatArgs[], *(() @trusted => cast(ulong*) &expectedFloat)());

	// 8 integer arguments exercise stack-passed arguments on both System V AMD64 (>6) and Win64 (>4).
	ulong[8] manyArgs = [1, 2, 3, 4, 5, 6, 7, 8];
	checkThreeWay(fixture, "eight_args", manyArgs[], 36);
}

@system unittest { // seeded random-function generator & random-order lazy caller verifies 3-way determinism (H-Det, L-Embed) and measures JIT compile speed
	auto random = fp.algorithms.createRandom(0x8012);
	enum size_t functionCount = 16;
	fp.string.String source;
	scope(exit) fp.string.free(source);
	foreach (i; 0 .. functionCount) {
		assert(fp.string.append(source, "fn_"), "appends fn prefix");
		assert(fp.string.numbers.appendUnsigned(source, i), "appends fn index");
		assert(fp.string.append(source, " : (x: std.u64, y: std.u64) -> std.u64 = {\n"), "appends signature");
		immutable c1 = 1 + fp.algorithms.randomBelow(random, 250);
		immutable c2 = 1 + fp.algorithms.randomBelow(random, 250);
		assert(fp.string.append(source, "\tc1_c : std.u64 = "), "appends c1");
		assert(fp.string.numbers.appendUnsigned(source, c1), "appends c1 val");
		assert(fp.string.append(source, "\n\tc2_c : std.u64 = "), "appends c2");
		assert(fp.string.numbers.appendUnsigned(source, c2), "appends c2 val");
		assert(fp.string.append(source, "\n\tc1 : std.u64 = std.comptime_to_runtime(c1_c)\n\tc2 : std.u64 = std.comptime_to_runtime(c2_c)\n"), "appends comptime_to_runtime");
		if (i > 0 && fp.algorithms.randomBelow(random, 3) != 0) {
			immutable calleeIndex = fp.algorithms.randomBelow(random, i);
			assert(fp.string.append(source, "\tprev : std.u64 = fn_"), "appends callee call");
			assert(fp.string.numbers.appendUnsigned(source, calleeIndex), "appends callee index");
			assert(fp.string.append(source, "(x, c1)\n\tmix : std.u64 = std.bitwise_xor(prev, y)\n"), "appends callee mix");
		} else {
			assert(fp.string.append(source, "\tmix : std.u64 = std.integer.add(x, y)\n"), "appends base mix");
		}
		assert(fp.string.append(source, "\tcond : std.u1 = std.integer.is_less(x, y)\n"
			~ "\tt_b : block = {\n\t\tv : std.u64 = std.integer.add(mix, c1)\n\t\t_ : _ = std.block_result(v)\n\t}\n"
			~ "\te_b : block = {\n\t\tv : std.u64 = std.integer.multiply(mix, c2)\n\t\t_ : _ = std.block_result(v)\n\t}\n"
			~ "\tout : std.u64 = std.if(cond, t_b, e_b)\n\t_ : _ = std.return(out)\n}\n"), "appends body");
	}

	Fixture fixture;
	openFixture(fixture, fp.string.slice(source));
	scope(exit) closeFixture(fixture);

	auto x64Jit = createDefaultJit(fixture.evaluation, 0);
	auto mizuJit = createDefaultJit(fixture.evaluation, 1);
	auto fallbackJit = createDefaultJit(fixture.evaluation, 2);
	scope(exit) doir.core.jit.free(x64Jit);
	scope(exit) doir.core.jit.free(mizuJit);
	scope(exit) doir.core.jit.free(fallbackJit);
	assert(doir.core.jit.selectBackend(mizuJit, "mizu"), "selects mizu");
	assert(doir.core.jit.selectBackend(fallbackJit, "doir-fallback"), "selects doir-fallback");
	static if (doir.core.backends.x64.supported)
		assert(doir.core.jit.selectBackend(x64Jit, "x64"), "selects x64");

	// Random-order lazy invocation across all 16 functions!
	size_t[functionCount] order;
	foreach (i; 0 .. functionCount) order[i] = i;
	foreach_reverse (i; 1 .. functionCount) {
		immutable swapIndex = cast(size_t) fp.algorithms.randomBelow(random, i + 1);
		immutable saved = order[i];
		order[i] = order[swapIndex];
		order[swapIndex] = saved;
	}
	immutable ulong startNs = bc.thread.monotonicNanoseconds();
	foreach (index; order) {
		fp.string.String name;
		scope(exit) fp.string.free(name);
		assert(fp.string.append(name, "fn_"), "appends function name prefix");
		assert(fp.string.numbers.appendUnsigned(name, index), "appends function name index");
		ulong[2] arguments = [fp.algorithms.randomBelow(random, 10_000), fp.algorithms.randomBelow(random, 10_000)];
		ulong mizuVal, fallbackVal, x64Val;
		mizuVal = 0;
		fallbackVal = 0;
		x64Val = 0;
		assert(doir.core.jit.call(mizuJit, fp.string.slice(name), arguments[], mizuVal), "mizu call succeeds");
		assert(doir.core.jit.call(fallbackJit, fp.string.slice(name), arguments[], fallbackVal), "fallback call succeeds");
		assert(mizuVal == fallbackVal, "mizu matches doir-fallback bit-for-bit");
		static if (doir.core.backends.x64.supported) {
			assert(doir.core.jit.call(x64Jit, fp.string.slice(name), arguments[], x64Val), "x64 call succeeds");
			assert(x64Val == mizuVal, "x64 matches mizu bit-for-bit");
		}
	}
	immutable ulong elapsedNs = bc.thread.monotonicNanoseconds() - startNs;
	// Budget: compiling and running 16 functions across all 3 backends stays well under 500 ms.
	assert(elapsedNs < 500_000_000UL, "JIT compile + differential run stayed within Phase 8 timing budget");

	// Dynamic shared-library plugin loading verification when dynamic plugins are built beside core/bin.
	static if (fp.io.library.dynamicLoadingSupported) {
		ulong[2] probe = [17, 29];
		ulong expectedAnswer;
		expectedAnswer = 0;
		assert(doir.core.jit.call(mizuJit, "fn_15", probe[], expectedAnswer), "computes reference answer on mizu");
		enum dynamicMizuPath = "core/bin/libdoir-jit-mizu" ~ fp.io.library.sharedLibraryExtension;
		auto dynamicMizuJit = doir.core.jit.create(fixture.evaluation, 3);
		scope(exit) doir.core.jit.free(dynamicMizuJit);
		if (doir.core.jit.loadBackendPlugin(dynamicMizuJit, dynamicMizuPath)) {
			ulong dynamicAnswer;
			dynamicAnswer = 0;
			assert(doir.core.jit.call(dynamicMizuJit, "fn_15", probe[], dynamicAnswer), "executes through dynamically loaded mizu plugin");
			assert(dynamicAnswer == expectedAnswer, "dynamically loaded mizu plugin matches mizu bit-for-bit");
		}
		static if (doir.core.backends.x64.supported) {
			enum dynamicX64Path = "core/bin/libdoir-jit-x64" ~ fp.io.library.sharedLibraryExtension;
			auto dynamicX64Jit = doir.core.jit.create(fixture.evaluation, 4);
			scope(exit) doir.core.jit.free(dynamicX64Jit);
			if (doir.core.jit.loadBackendPlugin(dynamicX64Jit, dynamicX64Path)) {
				ulong dynamicAnswer;
				dynamicAnswer = 0;
				assert(doir.core.jit.call(dynamicX64Jit, "fn_15", probe[], dynamicAnswer), "executes through dynamically loaded x64 plugin");
				assert(dynamicAnswer == expectedAnswer, "dynamically loaded x64 plugin matches mizu bit-for-bit");
			}
		}
	}
}
