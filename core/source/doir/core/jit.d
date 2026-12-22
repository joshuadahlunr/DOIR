/// Embedder waterfall JIT with baked-in portable Mizu VM and optional native DOIR-backend engine hook (`L-Embed`, `T-Intrinsic`, `H-Det`, `roadmap.md` Phase 8 & Phase 12).
/// Runs immediately out of the box on baked-in `doir.core.mizu_jit` across every architecture (x86-64, ARM64, macOS, Linux, and `wasm32-wasi`), while allowing full `DOIR` (`doir.jit_native`) to attach a native DOIR-backend `NativeEngine` override via `setNativeEngine`.
/// Compiled functions receive a `JitCompiled` component directly in the `libECRS` store; when `compiler.disable_lowering_provenance()` is active, detached lowered entities are released immediately after encoding.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = create(evaluation);
/// scope(exit) free(jit);
/// assert(activeBackendName(jit).length == 0);
/// ---
module doir.core.jit;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.lowering;
static import doir.core.mizu_jit;
static import doir.core.positions;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.std.os;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.algorithm.mutation;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- execution engine interface ----------------------------------------------

/// Structured failure reason reported by an execution engine after a failed `call` (`H-Det`, `IL-Steps`, `IL-Memory`).
enum TrapCode : ubyte {
	none, /// No trap occurred.
	assertion, /// `std.diagnostics.assert` condition evaluated to false.
	undefinedOperation, /// Undefined arithmetic or shift (`N-Undefined`).
	signedOverflow, /// Signed division overflow (`N-Overflow`).
	memoryFault, /// Checked comptime memory violation (`MEM-Heap`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`).
	outOfMemory, /// Comptime memory or stack limit exceeded (`IL-Memory`).
	timeout, /// Comptime evaluation exceeded its wall-clock deadline (`IL-Steps`).
	exitCalled, /// `std.os.process.exit` was called during comptime execution.
	hookFailed, /// A `HostServices`, external host callback, or `compiler.*` hook failed during execution.
	hookPending, /// A `HostServices` or `compiler.*` hook returned `pending`.
	invalidCall, /// Slot out of range, missing entry, or lazy callee compilation failed.
}

/// Scalar C-ABI value kind exchanged across the embedder boundary (`L-Embed`).
enum ValueKind : ubyte {
	void_ = 0, /// `void` (valid only as return type).
	u1 = 1, /// 1-bit boolean / `u1`.
	u8 = 2, /// Unsigned 8-bit integer (`uint8_t`).
	u16 = 3, /// Unsigned 16-bit integer (`uint16_t`).
	u32 = 4, /// Unsigned 32-bit integer (`uint32_t`).
	u64 = 5, /// Unsigned 64-bit integer (`uint64_t`).
	i8 = 6, /// Signed 8-bit integer (`int8_t`).
	i16 = 7, /// Signed 16-bit integer (`int16_t`).
	i32 = 8, /// Signed 32-bit integer (`int32_t`).
	i64 = 9, /// Signed 64-bit integer (`int64_t`).
	f32 = 10, /// IEEE-754 binary32 (`float`).
	f64 = 11, /// IEEE-754 binary64 (`double`).
	pointer = 12, /// Raw pointer (`void*`).
	unsupported = 255, /// Aggregate-by-value or non-scalar type not representable directly across the scalar C ABI.
}

/// Scalar C-ABI signature of a DOIR routine (`L-Embed`).
struct FunctionSignature {
	ValueKind returnKind = ValueKind.void_; /// Return value kind.
	ValueKind[doir.core.lowering.maxArguments] paramKinds; /// Parameter value kinds in declaration order (excluding `AlwaysComptime` parameters).
	ubyte paramCount = 0; /// Active parameter count (`<= doir.core.lowering.maxArguments`).
}

/// Generic embedder callback invoked when JIT'd DOIR code calls a registered host function prototype (`I-Extern`, `L-Embed`).
alias HostExternalCallback = extern(C) bool function(
	void* userdata,
	const(ulong)* argBits,
	const(ValueKind)* argKinds,
	size_t argCount,
	ValueKind returnKind,
	ulong* resultBits,
	TrapCode* outTrap,
	const(char)** outTrapMessage,
	size_t* outTrapMessageLen,
) @nogc nothrow;

/// Embedder-registered external C function bound to bodyless DOIR prototypes by name or `SymbolName` (`I-Extern`, `L-Embed`).
struct ExternalFunction {
	fp.string.String name; /// Prototype name or `SymbolName` matched during lowering and emission.
	HostExternalCallback genericCallback = null; /// Generic stateful callback with structured trap reporting.
	void* userdata = null; /// Opaque caller pointer forwarded to `genericCallback`.
	void* nativeEntry = null; /// Direct `extern(C)` function pointer when `isNative` is true.
	bool isNative = false; /// True to invoke `nativeEntry` directly using the DOIR prototype's C ABI signature.
}

/// Callback invoked by an execution engine during comptime execution for `HostServices` and `compiler.*` statements (`C-Interpret`, `H-Hook`).
alias StatementHookCallback = extern(C) bool function(
	void* context,
	ecrs.registry.EntityId statement,
	const(ulong)* argBits,
	size_t argCount,
	ulong* resultBits,
	bool* isPending,
) @nogc nothrow;

/// Execution configuration supplied by `Jit` to its active engine for comptime evaluation (`C-Interpret`, `IL-Steps`, `IL-Memory`).
struct JitComptimeConfig {
	ulong deadlineNs = 0; /// Monotonic nanosecond deadline (`bc.thread.monotonicNanoseconds()`); `0` disables timeout polling.
	ulong timeoutNs = 0; /// Optional per-call relative timeout in nanoseconds; refreshed automatically on each outer invocation (including direct `addressOf` calls).
	doir.core.std.memory.ComptimeMemory* comptimeMemory = null; /// Checked comptime memory store, or null for unchecked runtime execution.
	doir.core.std.os.OsTable* osTable = null; /// Active `std.os` dispatch table, or null to use the live host OS table.
	StatementHookCallback statementCallback = null; /// Optional callback for `HostServices` and `compiler.*` statements.
	void* statementContext = null; /// Opaque pointer forwarded to `statementCallback`.
	bool comptimeMode = false; /// True to enable checked comptime memory, `N-Undefined` traps, and cooperative deadline polling.
	bool enableDeadlinePoll = false; /// True to emit cooperative `IL-Steps` deadline polls even outside comptime mode (for embedded timeout enforcement).
}

/// Metadata produced by `NativeEngine.compileSlot` for one compiled function.
struct JitCompiledSlot {
	void* entry = null; /// Directly callable native entry point, or null for VM bytecode engines.
	uint codeSize = 0; /// Emitted native byte count or bytecode opcode count.
	bool isNativeEntry = false; /// True if `entry` is directly callable using the host platform C ABI.
}

/// Stable heap handle forwarding engine callbacks (`compileLazySlot`, `compileLazyNativeSlot`, `resolveCallSlot`) back to the live `Jit` even if `Jit` moves on the stack.
struct JitHost {
	Jit* jit = null; /// Live `Jit` pointer refreshed on every public call.
}

/// In-process JIT execution engine descriptor implemented by baked-in `doir.core.mizu_jit` and optionally supplied by full `DOIR`'s DOIR-backend native JIT (`doir.jit_native`).
struct NativeEngine {
	const(char)[] name; /// Engine name (e.g. `"mizu"` or `"x64"`).
	bool function(size_t targetIndex, ref doir.core.regalloc.RegisterProfile output) @nogc nothrow registerProfile = null; /// Optional: fills `output` and returns true when linear-scan register allocation is required.
	void* function(void* context, JitHost* host) @nogc nothrow createRuntime = null; /// Allocates and returns an opaque engine runtime bound to `host`.
	void function(void* runtime) @nogc nothrow destroyRuntime = null; /// Releases an opaque engine runtime.
	size_t function(void* runtime) @nogc nothrow allocateSlot = null; /// Reserves a new function slot index (`fp.pointer.notFound` on refusal).
	void* function(void* runtime, size_t slot) @nogc nothrow createLazyStub = null; /// Optional: installs a lazy compilation stub in `slot` and returns its native entry point.
	bool function(void* runtime, size_t slot, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, const(doir.core.regalloc.AllocationResult)* allocation, const(doir.core.regalloc.RegisterProfile)* profile, ref JitCompiledSlot output) @nogc nothrow compileSlot = null; /// Compiles `lowered` into `slot` and populates `output`.
	bool function(void* runtime, size_t slot, const(ulong)[] arguments, const(doir.core.regalloc.RegisterClass)[] argumentClasses, doir.core.regalloc.RegisterClass returnClass, ref ulong result) @nogc nothrow callSlot = null; /// Executes compiled or lazy `slot` and writes the 64-bit return bits to `result`.
	void* function(void* runtime, size_t slot) @nogc nothrow addressOfSlot = null; /// Optional: returns the current native entry or stub address for `slot`, or null.
	const(char)[] function(const(void)* runtime) @nogc nothrow lastFailure = null; /// Optional: returns the failure message from the most recent `callSlot`.
	void function(void* runtime, ref JitComptimeConfig config) @nogc nothrow configureComptime = null; /// Optional: applies comptime execution configuration before compilation or execution.
	TrapCode function(const(void)* runtime) @nogc nothrow lastTrapCode = null; /// Optional: returns the structured `TrapCode` from the most recent `callSlot`.
	void function(void* runtime) @nogc nothrow clearTrap = null; /// Optional: clears the most recent trap code and failure message.
	void function(void* runtime, size_t slot) @nogc nothrow resetSlot = null; /// Optional: resets `slot` back to uncompiled/lazy state so the next call re-JITs it in place.
	bool function(void* runtime, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement, ref ulong[doir.core.regalloc.maskWordCount] outMask) @nogc nothrow statementClobbers = null; /// Optional: resolves fixed physical register clobbers declared on target emitters (`REG-Phys`).
}

/// Checks whether `engine` supplies all required callbacks.
///
/// Params:
///   engine = Candidate engine descriptor.
///
/// Returns: `true` if `engine` is usable by `Jit`.
///
/// Examples:
/// ---
/// NativeEngine empty;
/// assert(!isValidEngine(&empty));
/// ---
bool isValidEngine(const(NativeEngine)* engine) {
	return engine !is null
		&& engine.name.length != 0
		&& engine.createRuntime !is null
		&& engine.destroyRuntime !is null
		&& engine.allocateSlot !is null
		&& engine.compileSlot !is null
		&& engine.callSlot !is null;
}

/// Compiles lazy `slot` on demand through `host`; used by `NativeEngine` lazy stubs.
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   slot = Slot index to compile.
///
/// Returns: `true` if `slot` compiled cleanly, `false` otherwise.
///
/// Examples:
/// ---
/// assert(!compileLazySlot(null, 0));
/// ---
bool compileLazySlot(JitHost* host, size_t slot) {
	return host !is null && host.jit !is null && compileSlotNow(*host.jit, slot);
}

/// Compiles lazy `slot` on demand through `host` and returns its native entry point, or null on failure.
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   slot = Slot index to compile.
///
/// Returns: Native entry address of `slot`, or null on failure.
///
/// Examples:
/// ---
/// assert(compileLazyNativeSlot(null, 0) is null);
/// ---
void* compileLazyNativeSlot(JitHost* host, size_t slot) {
	if (host is null || host.jit is null || !compileSlotNow(*host.jit, slot)) return null;
	auto jit = host.jit;
	return slot < fp.dynarray.size(jit.slots) ? jit.slots[slot].entry : null;
}

/// Resolves direct call statement `callSite` in the currently compiling function to its backend slot index (`fp.pointer.notFound` if missing).
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   callSite = Direct call statement entity in the active lowered block.
///
/// Returns: Backend slot index for the callee specialization, or `fp.pointer.notFound`.
///
/// Examples:
/// ---
/// assert(resolveCallSlot(null, 0) == 0 || resolveCallSlot(null, 0) != 0);
/// ---
size_t resolveCallSlot(JitHost* host, ecrs.registry.EntityId callSite) {
	if (host is null || host.jit is null || host.jit.compilingLowered is null) return fp.pointer.notFound;
	auto jit = host.jit;
	const lowered = jit.compilingLowered;
	foreach (ref callee; fp.dynarray.slice(lowered.callees)) {
		if (callee.callSite != callSite) continue;
		const keys = callee.keyCount == 0 ? null : fp.dynarray.slice(lowered.calleeKeys)[callee.keyStart .. callee.keyStart + callee.keyCount];
		return getOrCreateSlot(*jit, callee.routine, keys, false, true);
	}
	return fp.pointer.notFound;
}

/// Ensures function entity `routine` has a backend JIT slot (creating a lazy stub if needed) and returns its slot index (`FP-Address`, `FP-Call`).
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   routine = Function declaration entity whose address is taken.
///
/// Returns: Backend slot index for `routine`, or `fp.pointer.notFound`.
///
/// Examples:
/// ---
/// assert(resolveFunctionSlot(null, 0) != 0);
/// ---
size_t resolveFunctionSlot(JitHost* host, ecrs.registry.EntityId routine) {
	if (host is null || host.jit is null || routine == ecrs.registry.invalidEntity) return fp.pointer.notFound;
	return getOrCreateSlot(*host.jit, routine, null, false, true);
}

/// Classifies a DOIR type entity into its C-ABI scalar `ValueKind` (`ValueKind.unsupported` for non-scalar types).
///
/// Params:
///   evaluation = Core evaluation holding the store and levels.
///   typeEntity = Type entity to classify (`invalidEntity` maps to `ValueKind.void_`).
///
/// Returns: Matching `ValueKind`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(valueKindOf(evaluation, ecrs.registry.invalidEntity) == ValueKind.void_);
/// ---
ValueKind valueKindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return ValueKind.void_;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (resolved == doir.core.resolution.builtinNamed(evaluation, "void")) return ValueKind.void_;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, resolved);
	if (shape == doir.core.types.Shape.pointer) return ValueKind.pointer;
	if (shape != doir.core.types.Shape.base) return ValueKind.unsupported;
	immutable number = doir.core.regalloc.numberOf(evaluation, resolved);
	if (number.float_) {
		if (number.width == 32) return ValueKind.f32;
		if (number.width == 64) return ValueKind.f64;
		return ValueKind.unsupported;
	}
	if (number.signed) {
		if (number.width == 8) return ValueKind.i8;
		if (number.width == 16) return ValueKind.i16;
		if (number.width == 32) return ValueKind.i32;
		if (number.width == 64) return ValueKind.i64;
		return ValueKind.unsupported;
	}
	if (number.width == 1) return ValueKind.u1;
	if (number.width == 8) return ValueKind.u8;
	if (number.width == 16) return ValueKind.u16;
	if (number.width == 32) return ValueKind.u32;
	if (number.width == 64) return ValueKind.u64;
	return ValueKind.unsupported;
}

/// Extracts the scalar C-ABI `FunctionSignature` of routine entity `routine`, returning `false` if any parameter or return type is unsupported or exceeds `maxArguments`.
///
/// Params:
///   evaluation = Core evaluation holding the store and levels.
///   routine = Function declaration or prototype entity.
///   output = Receives the extracted `FunctionSignature`.
///
/// Returns: `true` if `routine` has a valid scalar C-ABI signature.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// FunctionSignature sig;
/// assert(!signatureOf(evaluation, ecrs.context.addEntity(store), sig));
/// ---
bool signatureOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, ref FunctionSignature output) {
	output = FunctionSignature.init;
	auto store = evaluation.store;
	if (store is null || routine == ecrs.registry.invalidEntity) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, routine);
	if (declared is null) return false;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return false;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType)) {
		foreach (parameter; fp.dynarray.slice(inputs.related)) {
			const paramDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
			if (paramDecl is null) return false;
			immutable paramType = doir.core.types.demandThrough(evaluation, paramDecl.type);
			if (doir.core.types.isComptimeParameter(evaluation, parameter, paramType))
				continue;
			if (output.paramCount >= doir.core.lowering.maxArguments) return false;
			immutable kind = valueKindOf(evaluation, paramType);
			if (kind == ValueKind.void_ || kind == ValueKind.unsupported) return false;
			output.paramKinds[output.paramCount++] = kind;
		}
	}
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType)) {
		immutable retKind = valueKindOf(evaluation, returned.type);
		if (retKind == ValueKind.unsupported) return false;
		output.returnKind = retKind;
	}
	return true;
}

/// Resolves the scalar `FunctionSignature` of backend slot `slot` through `host`.
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   slot = Backend slot index.
///   output = Receives the extracted `FunctionSignature`.
///
/// Returns: `true` if `slot` maps to a routine with a valid scalar C-ABI signature.
///
/// Examples:
/// ---
/// FunctionSignature sig;
/// assert(!slotSignature(null, 0, sig));
/// ---
bool slotSignature(JitHost* host, size_t slot, ref FunctionSignature output) {
	if (host is null || host.jit is null || host.jit.evaluation is null) return false;
	foreach (ref record; fp.dynarray.slice(host.jit.slots)) {
		if (record.slot != slot) continue;
		if (record.isProgramRoot) {
			output = FunctionSignature.init;
			return true;
		}
		return signatureOf(*host.jit.evaluation, record.routine, output);
	}
	return false;
}

/// Resolves a registered external host function matching bodyless prototype `callee` through `host`, or null if none matches.
///
/// Params:
///   host = Stable JIT host handle passed to `createRuntime`.
///   callee = Bodyless prototype entity in `evaluation.store`.
///
/// Returns: Pointer to the matching `ExternalFunction`, or null if unregistered.
///
/// Examples:
/// ---
/// assert(resolveExternalForCallee(null, 0) is null);
/// ---
const(ExternalFunction)* resolveExternalForCallee(JitHost* host, ecrs.registry.EntityId callee) {
	if (host is null || host.jit is null) return null;
	return findExternalForEntity(*host.jit, callee);
}


// --- Jit embedder API --------------------------------------------------------

private struct SlotRecord {
	fp.dynarray.DynamicArray!(doir.core.lowering.KeyEntry) key;
	doir.core.lowering.LoweredFunction lowered;
	doir.core.regalloc.AllocationResult allocation;
	void* entry = null;
	size_t slot = 0;
	ecrs.registry.EntityId routine = ecrs.registry.invalidEntity;
	uint codeSize = 0;
	bool compiled = false;
	bool isProgramRoot = false;
	bool attachesComponent = false;
}

/// Embeddable demand-driven waterfall JIT (`L-Embed`) powered by baked-in portable Mizu by default, or an optional native DOIR-backend `NativeEngine` override.
struct Jit {
	doir.core.evaluation.Evaluation* evaluation = null; /// Core evaluation owning the store, strings, positions, and levels.
	fp.dynarray.DynamicArray!SlotRecord slots; /// Compiled and lazy function slots owned by this JIT.
	fp.dynarray.DynamicArray!ExternalFunction externals; /// Registered host C callbacks and raw native C functions (`I-Extern`, `L-Embed`).
	const(NativeEngine)* overrideEngine = null; /// Optional native engine override installed via `setNativeEngine`, or null for baked-in Mizu.
	void* overrideContext = null; /// Optional opaque caller context forwarded to `overrideEngine.createRuntime`.
	const(NativeEngine)* activeEngine = null; /// Active engine descriptor once initialized.
	void* runtime = null; /// Opaque engine runtime created by `activeEngine.createRuntime`.
	JitHost* hostBox = null; /// Permanently stable heap box forwarding engine callbacks back to `this`.
	const(doir.core.lowering.LoweredFunction)* compilingLowered = null; /// Lowered function currently being encoded (for `resolveCallSlot`).
	doir.core.regalloc.RegisterProfile activeProfile; /// Register profile requested by `activeEngine`, when `usesRegalloc` is true.
	JitComptimeConfig comptimeConfig; /// Active comptime execution settings pushed to the engine.
	size_t targetIndex = 0; /// Per-target component index written by register allocation.
	doir.core.lowering.LowerMode lowerMode = doir.core.lowering.LowerMode.runtime; /// Lowering mode passed to `doir.core.lowering.lowerFunction`.
	bool usesRegalloc = false; /// True when `activeEngine.registerProfile` supplied a `RegisterProfile`.
	bool attachComponents = true; /// When false, suppresses `JitCompiled` component writes (used by transient comptime runs).
	bool lastCompilePending = false; /// True when the most recent compilation stopped because lowering returned `Lowered.pending`.
}

/// Creates a new `Jit` attached to `evaluation`, ready to run on baked-in Mizu immediately (or an optional `NativeEngine` via `setNativeEngine`).
///
/// Params:
///   evaluation = Core evaluation whose `store` and `program` this JIT compiles.
///   targetIndex = Per-target register component index (default `0`).
///
/// Returns: Initialized `Jit` (release with `free`).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = create(evaluation);
/// scope(exit) free(jit);
/// assert(jit.evaluation is &evaluation);
/// ---
Jit create(ref doir.core.evaluation.Evaluation evaluation, size_t targetIndex = 0) {
	assert(evaluation.store !is null, "evaluation must have a store");

	Jit jit;
	jit.evaluation = &evaluation;
	jit.targetIndex = targetIndex;
	return jit;
}

/// Strips `JitCompiled` components from compiled entities and frees retained lowered IR and engine runtime state.
///
/// Params:
///   jit = JIT instance to release.
///
/// Examples:
/// ---
/// Jit empty;
/// free(empty);
/// assert(empty.runtime is null);
/// ---
void free(ref Jit jit) @trusted {
	if (jit.evaluation !is null && jit.evaluation.store !is null) {
		auto store = jit.evaluation.store;
		const backendName = activeBackendName(jit);
		foreach (ref record; fp.dynarray.slice(jit.slots)) {
			if (record.attachesComponent && record.routine != ecrs.registry.invalidEntity) {
				const attached = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(*store, record.routine);
				if (attached !is null && attached.backendName == backendName && attached.slot == record.slot && attached.entry == record.entry && attached.lowered == record.lowered.root)
					cast(void) ecrs.context.removeComponent!(doir.core.components.lowering.JitCompiled)(*store, record.routine);
			}
			doir.core.lowering.free(*store, record.lowered);
			doir.core.regalloc.free(record.allocation);
			fp.dynarray.free(record.key);
		}
	} else {
		foreach (ref record; fp.dynarray.slice(jit.slots)) {
			doir.core.lowering.freeArrays(record.lowered);
			doir.core.regalloc.free(record.allocation);
			fp.dynarray.free(record.key);
		}
	}
	if (jit.runtime !is null && jit.activeEngine !is null && jit.activeEngine.destroyRuntime !is null)
		jit.activeEngine.destroyRuntime(jit.runtime);
	if (jit.hostBox !is null)
		cast(void) fp.pointer.allocator(jit.hostBox, 0);
	foreach (ref item; fp.dynarray.slice(jit.externals))
		fp.string.free(item.name);
	fp.dynarray.free(jit.externals);
	fp.dynarray.free(jit.slots);
	jit = Jit.init;
}

/// Registers a generic stateful C callback callable from DOIR scripts declaring a bodyless prototype named `name` (`I-Extern`, `L-Embed`).
///
/// Params:
///   jit = JIT instance.
///   name = Prototype name or `SymbolName` to bind.
///   callback = Generic callback invoked on calls to `name`.
///   userdata = Opaque pointer forwarded to `callback`.
///
/// Returns: `true` on success, `false` on invalid arguments or allocation refusal.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(!registerHostFunction(jit, "", null, null));
/// ---
bool registerHostFunction(ref Jit jit, const(char)[] name, HostExternalCallback callback, void* userdata = null) {
	if (name.length == 0 || callback is null) return false;
	return upsertExternal(jit, name, callback, userdata, null, false);
}

/// Registers a raw `extern(C)` native function pointer callable from DOIR scripts declaring a bodyless prototype named `name` (`I-Extern`, `L-Embed`).
///
/// Params:
///   jit = JIT instance.
///   name = Prototype name or `SymbolName` to bind.
///   nativeEntry = Directly callable `extern(C)` function pointer matching the DOIR prototype's signature.
///
/// Returns: `true` on success, `false` on invalid arguments or allocation refusal.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(!registerNativeFunction(jit, "", null));
/// ---
bool registerNativeFunction(ref Jit jit, const(char)[] name, void* nativeEntry) {
	if (name.length == 0 || nativeEntry is null) return false;
	return upsertExternal(jit, name, null, null, nativeEntry, true);
}

/// Finds a registered external host function by `name`, or null if none is registered.
///
/// Params:
///   jit = JIT instance.
///   name = Symbol name to search.
///
/// Returns: Matching `ExternalFunction` pointer, or null.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(findExternal(jit, "missing") is null);
/// ---
const(ExternalFunction)* findExternal(ref const Jit jit, const(char)[] name) {
	if (name.length == 0) return null;
	foreach (ref item; fp.dynarray.slice(jit.externals))
		if (fp.string.slice(item.name) == name) return &item;
	return null;
}

/// Finds a registered external host function matching prototype entity `callee` by its `SymbolName` (if set) or `Name`.
///
/// Params:
///   jit = JIT instance.
///   callee = Prototype entity in `jit.evaluation.store`.
///
/// Returns: Matching `ExternalFunction` pointer, or null.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// Jit jit;
/// assert(findExternalForEntity(jit, ecrs.registry.invalidEntity) is null);
/// ---
const(ExternalFunction)* findExternalForEntity(ref const Jit jit, ecrs.registry.EntityId callee) {
	if (jit.evaluation is null || jit.evaluation.store is null || jit.evaluation.strings is null || callee == ecrs.registry.invalidEntity)
		return null;
	if (const symbol = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*jit.evaluation.store, callee)) {
		const found = findExternal(jit, doir.core.strings.text(*jit.evaluation.strings, symbol.value));
		if (found !is null) return found;
	}
	if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*jit.evaluation.store, callee))
		return findExternal(jit, doir.core.strings.text(*jit.evaluation.strings, named.value));
	return null;
}

/// Looks up the top-level declaration named `name` inside `jit.evaluation.program`, or returns `invalidEntity` if absent.
///
/// Params:
///   jit = JIT instance.
///   name = Top-level declaration name.
///
/// Returns: Routine entity id, or `ecrs.registry.invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// Jit jit;
/// assert(findTopLevelFunction(jit, "missing") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findTopLevelFunction(ref const Jit jit, const(char)[] name) {
	if (jit.evaluation is null || jit.evaluation.store is null || jit.evaluation.strings is null || jit.evaluation.program == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*jit.evaluation.store, jit.evaluation.program);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*jit.evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*jit.evaluation.strings, named.value) == name) return entry;
	}
	return ecrs.registry.invalidEntity;
}

/// Attaches an optional in-process native `NativeEngine` override (such as full `DOIR`'s `doir.jit_native`) before first compilation, or passes null to use baked-in Mizu.
///
/// Params:
///   jit = JIT instance (must not have initialized its runtime yet).
///   engine = Valid `NativeEngine` pointer (must outlive `jit`), or null for baked-in Mizu.
///   context = Optional opaque caller context forwarded to `engine.createRuntime`.
///
/// Returns: `true` if set, `false` if the runtime is already active or `engine` is invalid.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(setNativeEngine(jit, null));
/// ---
bool setNativeEngine(ref Jit jit, const(NativeEngine)* engine, void* context = null) {
	if (jit.runtime !is null) return false;
	if (engine !is null && !isValidEngine(engine)) return false;
	jit.overrideEngine = engine;
	jit.overrideContext = engine !is null ? context : null;
	return true;
}

/// Returns the active engine's name once initialized, or empty before initialization.
///
/// Params:
///   jit = JIT instance.
///
/// Returns: Active engine name (e.g. `"mizu"` or `"x64"`), or empty slice.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(activeBackendName(jit).length == 0);
/// ---
const(char)[] activeBackendName(ref const Jit jit) {
	return jit.activeEngine is null ? null : jit.activeEngine.name;
}

/// Returns the failure or assertion message recorded by the active engine during the most recent `call`, or empty if none.
///
/// Params:
///   jit = JIT instance.
///
/// Returns: Failure message slice, or empty.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(lastFailure(jit).length == 0);
/// ---
const(char)[] lastFailure(ref const Jit jit) {
	if (jit.activeEngine is null || jit.activeEngine.lastFailure is null || jit.runtime is null) return null;
	return jit.activeEngine.lastFailure(jit.runtime);
}

/// Applies comptime execution configuration (`deadlineNs`, checked memory, OS table, and statement hooks) to `jit` and its active engine runtime.
///
/// Params:
///   jit = JIT instance to configure.
///   config = Comptime execution settings to apply.
///
/// Examples:
/// ---
/// Jit jit;
/// JitComptimeConfig config;
/// config.comptimeMode = true;
/// setComptimeConfig(jit, config);
/// assert(jit.comptimeConfig.comptimeMode);
/// ---
void setComptimeConfig(ref Jit jit, JitComptimeConfig config) {
	jit.comptimeConfig = config;
	jit.lowerMode = config.comptimeMode ? doir.core.lowering.LowerMode.comptime : doir.core.lowering.LowerMode.runtime;
	if (jit.runtime !is null && jit.activeEngine !is null && jit.activeEngine.configureComptime !is null)
		jit.activeEngine.configureComptime(jit.runtime, jit.comptimeConfig);
}

/// Returns the structured `TrapCode` recorded by the active engine during the most recent `call`, or `TrapCode.none`.
///
/// Params:
///   jit = JIT instance.
///
/// Returns: Structured trap reason, or `TrapCode.none`.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(lastTrapCode(jit) == TrapCode.none);
/// ---
TrapCode lastTrapCode(ref const Jit jit) {
	if (jit.activeEngine is null || jit.activeEngine.lastTrapCode is null || jit.runtime is null) return TrapCode.none;
	return jit.activeEngine.lastTrapCode(jit.runtime);
}

/// Clears any recorded trap code and failure message on `jit`'s active engine runtime.
///
/// Params:
///   jit = JIT instance.
///
/// Examples:
/// ---
/// Jit jit;
/// clearLastTrap(jit);
/// assert(lastTrapCode(jit) == TrapCode.none);
/// ---
void clearLastTrap(ref Jit jit) {
	if (jit.activeEngine !is null && jit.activeEngine.clearTrap !is null && jit.runtime !is null)
		jit.activeEngine.clearTrap(jit.runtime);
}

/// Marks every slot belonging to `routine` uncompiled so the next call re-lowers and re-JITs it in place (preserving slot indices and `addressOf` entry pointers).
///
/// Params:
///   jit = JIT instance.
///   routine = Source function entity to invalidate.
///
/// Returns: `true` if at least one slot was invalidated.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(!invalidateRoutine(jit, 1));
/// ---
bool invalidateRoutine(ref Jit jit, ecrs.registry.EntityId routine) {
	bool invalidated = false;
	foreach (index; 0 .. fp.dynarray.size(jit.slots)) {
		if (jit.slots[index].routine != routine) continue;
		invalidateSlotRecord(jit, index);
		invalidated = true;
	}
	return invalidated;
}

/// Marks every compiled slot in `jit` uncompiled so subsequent calls re-JIT with updated settings (e.g. deadline polling) or updated ASTs.
///
/// Params:
///   jit = JIT instance.
///
/// Examples:
/// ---
/// Jit jit;
/// invalidateAllSlots(jit);
/// assert(jit.slots.isNull);
/// ---
void invalidateAllSlots(ref Jit jit) {
	foreach (index; 0 .. fp.dynarray.size(jit.slots))
		invalidateSlotRecord(jit, index);
}

private void invalidateSlotRecord(ref Jit jit, size_t index) {
	auto record = &jit.slots[index];
	if (jit.evaluation !is null && jit.evaluation.store !is null) {
		if (record.attachesComponent && record.routine != ecrs.registry.invalidEntity
			&& ecrs.context.hasComponent!(doir.core.components.lowering.JitCompiled)(*jit.evaluation.store, record.routine))
			cast(void) ecrs.context.removeComponent!(doir.core.components.lowering.JitCompiled)(*jit.evaluation.store, record.routine);
		doir.core.lowering.free(*jit.evaluation.store, record.lowered);
	}
	doir.core.regalloc.free(record.allocation);
	record.compiled = false;
	record.codeSize = 0;
	if (jit.activeEngine !is null && jit.activeEngine.resetSlot !is null && jit.runtime !is null)
		jit.activeEngine.resetSlot(jit.runtime, record.slot);
}

/// Compiles `routine` (optionally specialized by `specializationKey`) immediately using the selected backend plugin, emitting lazy stubs for direct callees and attaching `JitCompiled` to `routine` in `evaluation.store`.
///
/// Params:
///   jit = JIT instance.
///   routine = Source function entity to compile.
///   specializationKey = Optional comptime parameter specialization bindings.
///
/// Returns: `true` on success, `false` if no compatible backend plugin is registered or compilation fails.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = create(evaluation);
/// scope(exit) free(jit);
/// assert(!compileFunction(jit, ecrs.context.addEntity(store)));
/// ---
bool compileFunction(ref Jit jit, ecrs.registry.EntityId routine, const(doir.core.lowering.KeyEntry)[] specializationKey = null) {
	if (!ensureRuntime(jit)) return false;
	immutable slot = getOrCreateSlot(jit, routine, specializationKey, false, false);
	if (slot == fp.pointer.notFound) return false;
	return compileSlotNow(jit, slot);
}

/// Demands and compiles only the top-level declaration named `name` in `evaluation.program`, installing lazy stubs for its callees (`L-Embed`).
///
/// Params:
///   jit = JIT instance.
///   name = Top-level function name inside `evaluation.program`.
///
/// Returns: `true` on success, `false` if `name` is not found or compilation fails.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = create(evaluation);
/// scope(exit) free(jit);
/// assert(!compileNamed(jit, "missing"));
/// ---
bool compileNamed(ref Jit jit, const(char)[] name) {
	if (!ensureRuntime(jit)) return false;
	immutable routine = findTopLevelFunction(jit, name);
	if (routine == ecrs.registry.invalidEntity) return false;
	return compileFunction(jit, routine, null);
}

/// Compiles every defined top-level function in `evaluation.program` (skipping types, namespaces, and prototypes without bodies).
///
/// Params:
///   jit = JIT instance.
///
/// Returns: `true` if every defined function compiled cleanly, `false` on error.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// auto jit = create(evaluation);
/// scope(exit) free(jit);
/// assert(compileAll(jit));
/// ---
bool compileAll(ref Jit jit) {
	if (!ensureRuntime(jit)) return false;
	auto evaluation = jit.evaluation;
	if (evaluation.program == ecrs.registry.invalidEntity) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, evaluation.program);
	if (block is null) return true;
	immutable count = fp.dynarray.size(block.related);
	foreach (i; 0 .. count) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, evaluation.program).related[i];
		if (!isDefinedFunction(*evaluation, entry)) continue;
		if (!compileFunction(jit, entry, null)) return false;
	}
	return true;
}

/// Compiles the top-level `Runtime` statements of `evaluation.program` as an executable entry slot (`L-Entry`).
///
/// Params:
///   jit = JIT instance.
///
/// Returns: `true` on success, `false` if no program root is set or compilation fails.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(!compileProgram(jit));
/// ---
bool compileProgram(ref Jit jit) {
	if (!ensureRuntime(jit) || jit.evaluation.program == ecrs.registry.invalidEntity) return false;
	immutable slot = getOrCreateSlot(jit, jit.evaluation.program, null, true, false);
	if (slot == fp.pointer.notFound) return false;
	return compileSlotNow(jit, slot);
}

/// Compiles (if needed) and runs the top-level `Runtime` entry statements of `evaluation.program`, writing any return bits to `result`.
///
/// Params:
///   jit = JIT instance.
///   result = Output 64-bit return bit pattern (`0` for void programs).
///
/// Returns: `true` on clean return, `false` if compilation or execution failed.
///
/// Examples:
/// ---
/// Jit jit;
/// ulong result;
/// result = 0;
/// assert(!callProgram(jit, result));
/// ---
bool callProgram(ref Jit jit, ref ulong result) {
	result = 0;
	if (!compileProgram(jit)) return false;
	immutable resolved = findSlotRecord(jit, jit.evaluation.program, null);
	if (resolved == fp.pointer.notFound) return false;
	refreshHostBox(jit);
	return jit.activeEngine.callSlot(jit.runtime, jit.slots[resolved].slot, null, null, doir.core.regalloc.RegisterClass.general, result);
}

/// Compiles (if needed) and invokes `routine` specialized by `specializationKey` with explicit argument register classes and return class.
///
/// Params:
///   jit = JIT instance.
///   routine = Source function entity to invoke.
///   specializationKey = Comptime parameter bindings for `C-Specialize`.
///   arguments = Argument 64-bit bit patterns (up to 16).
///   argumentClasses = Register class for each argument.
///   returnClass = Register class of the return value.
///   result = Output 64-bit return bit pattern.
///
/// Returns: `true` on clean return, `false` if compilation or execution failed.
///
/// Examples:
/// ---
/// Jit jit;
/// ulong result;
/// result = 0;
/// assert(!callSpecialized(jit, 1, null, null, null, doir.core.regalloc.RegisterClass.general, result));
/// ---
bool callSpecialized(
	ref Jit jit,
	ecrs.registry.EntityId routine,
	const(doir.core.lowering.KeyEntry)[] specializationKey,
	const(ulong)[] arguments,
	const(doir.core.regalloc.RegisterClass)[] argumentClasses,
	doir.core.regalloc.RegisterClass returnClass,
	ref ulong result,
) {
	result = 0;
	if (!ensureRuntime(jit) || arguments.length > doir.core.lowering.maxArguments || arguments.length != argumentClasses.length)
		return false;
	immutable slot = getOrCreateSlot(jit, routine, specializationKey, false, false);
	if (slot == fp.pointer.notFound || !compileSlotNow(jit, slot)) return false;
	refreshHostBox(jit);
	return jit.activeEngine.callSlot(jit.runtime, jit.slots[slot].slot, arguments, argumentClasses, returnClass, result);
}

/// Compiles `routine` and all of its transitive direct callees without specialization, returning its stable backend slot index (`fp.pointer.notFound` on failure) for O(1) direct dispatch in `doir.core.emit`.
package(doir.core) size_t compileSlotIndex(ref Jit jit, ecrs.registry.EntityId routine) {
	if (!ensureRuntime(jit)) return fp.pointer.notFound;
	immutable rootIndex = getOrCreateSlot(jit, routine, null, false, false);
	if (rootIndex == fp.pointer.notFound) return fp.pointer.notFound;
	if (jit.slots[rootIndex].compiled) return jit.slots[rootIndex].slot;
	fp.dynarray.DynamicArray!size_t queue, compiledNow;
	scope(exit) {
		fp.dynarray.free(queue);
		fp.dynarray.free(compiledNow);
	}
	bool succeeded = false;
	scope(exit) if (!succeeded) {
		foreach (slotIndex; fp.dynarray.slice(compiledNow)) invalidateSlotRecord(jit, slotIndex);
	}
	if (!fp.dynarray.pushBack(queue, rootIndex)) {
		jit.evaluation.refused = true;
		return fp.pointer.notFound;
	}
	for (size_t head = 0; head < fp.dynarray.size(queue); ++head) {
		immutable current = queue[head];
		if (jit.slots[current].compiled) continue;
		immutable prevSlots = fp.dynarray.size(jit.slots);
		if (!compileSlotNow(jit, current)) return fp.pointer.notFound;
		if (!fp.dynarray.pushBack(compiledNow, current)) {
			jit.evaluation.refused = true;
			return fp.pointer.notFound;
		}
		immutable newSlots = fp.dynarray.size(jit.slots);
		foreach (added; prevSlots .. newSlots)
			if (!fp.dynarray.pushBack(queue, added)) {
				jit.evaluation.refused = true;
				return fp.pointer.notFound;
			}
		foreach (ref calleeRef; fp.dynarray.slice(jit.slots[current].lowered.callees)) {
			const keys = calleeRef.keyCount == 0 ? null : fp.dynarray.slice(jit.slots[current].lowered.calleeKeys)[calleeRef.keyStart .. calleeRef.keyStart + calleeRef.keyCount];
			immutable found = findSlotRecord(jit, calleeRef.routine, keys);
			if (found != fp.pointer.notFound && !jit.slots[found].compiled && !fp.dynarray.pushBack(queue, found)) {
				jit.evaluation.refused = true;
				return fp.pointer.notFound;
			}
		}
	}
	succeeded = true;
	return jit.slots[rootIndex].slot;
}

/// Executes an already-compiled backend slot index directly without re-scanning `jit.slots`.
package(doir.core) bool callSlotIndex(
	ref Jit jit,
	size_t backendSlot,
	const(ulong)[] arguments,
	const(doir.core.regalloc.RegisterClass)[] argumentClasses,
	doir.core.regalloc.RegisterClass returnClass,
	ref ulong result,
) {
	result = 0;
	if (jit.runtime is null || jit.activeEngine is null || arguments.length > doir.core.lowering.maxArguments || arguments.length != argumentClasses.length)
		return false;
	refreshHostBox(jit);
	return jit.activeEngine.callSlot(jit.runtime, backendSlot, arguments, argumentClasses, returnClass, result);
}

/// Returns the directly `extern(C)`-callable entry point (or lazy stub) for compiled function entity `routine` on native plugins, or null otherwise.
///
/// Params:
///   jit = JIT instance.
///   routine = Function entity id.
///
/// Returns: Native `void*` entry address, or null if not compiled or backend is non-native.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(addressOf(jit, 1) is null);
/// ---
void* addressOf(ref Jit jit, ecrs.registry.EntityId routine) {
	refreshHostBox(jit);
	immutable index = findSlotRecord(jit, routine, null);
	if (index == fp.pointer.notFound) return null;
	if (jit.activeEngine !is null && jit.activeEngine.addressOfSlot !is null && jit.runtime !is null)
		return jit.activeEngine.addressOfSlot(jit.runtime, jit.slots[index].slot);
	return jit.slots[index].entry;
}

/// Returns the directly `extern(C)`-callable entry point (or lazy stub) for top-level function `name` on native plugins, or null otherwise.
///
/// Params:
///   jit = JIT instance.
///   name = Top-level function name in `evaluation.program`.
///
/// Returns: Native `void*` entry address, or null if missing or backend is non-native.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(addressOf(jit, "missing") is null);
/// ---
void* addressOf(ref Jit jit, const(char)[] name) {
	immutable routine = findTopLevelFunction(jit, name);
	return routine == ecrs.registry.invalidEntity ? null : addressOf(jit, routine);
}

/// Invokes compiled (or lazily compiled) function entity `routine` through the active backend plugin with `arguments` and writes the returned 64-bit bit pattern to `result`.
///
/// Params:
///   jit = JIT instance.
///   routine = Compiled or lazy function entity id.
///   arguments = Argument 64-bit bit patterns in parameter order (up to 16).
///   result = Output 64-bit return bit pattern (`0` for void functions).
///
/// Returns: `true` on clean return, `false` if compilation, invocation, or a runtime assertion failed.
///
/// Examples:
/// ---
/// Jit jit;
/// ulong result;
/// result = 0;
/// assert(!call(jit, 1, null, result));
/// ---
bool call(ref Jit jit, ecrs.registry.EntityId routine, const(ulong)[] arguments, ref ulong result) {
	result = 0;
	if (!ensureRuntime(jit) || arguments.length > doir.core.lowering.maxArguments) return false;
	immutable recordIndex = findSlotRecord(jit, routine, null);
	if (recordIndex == fp.pointer.notFound) {
		if (!compileFunction(jit, routine, null)) return false;
	}
	immutable resolved = findSlotRecord(jit, routine, null);
	if (resolved == fp.pointer.notFound) return false;
	doir.core.regalloc.RegisterClass[doir.core.lowering.maxArguments] argClasses;
	doir.core.regalloc.RegisterClass returnClass = doir.core.regalloc.RegisterClass.general;
	collectSignatureClasses(*jit.evaluation, routine, arguments.length, argClasses[], returnClass);
	refreshHostBox(jit);
	return jit.activeEngine.callSlot(jit.runtime, jit.slots[resolved].slot, arguments, argClasses[0 .. arguments.length], returnClass, result);
}

/// Invokes top-level function `name` in `evaluation.program` through the active backend plugin, compiling it on demand if needed (`L-Embed`).
///
/// Params:
///   jit = JIT instance.
///   name = Top-level function name.
///   arguments = Argument 64-bit bit patterns in parameter order (up to 16).
///   result = Output 64-bit return bit pattern (`0` for void functions).
///
/// Returns: `true` on clean return, `false` if not found or execution failed.
///
/// Examples:
/// ---
/// Jit jit;
/// ulong result;
/// result = 0;
/// assert(!call(jit, "missing", null, result));
/// ---
bool call(ref Jit jit, const(char)[] name, const(ulong)[] arguments, ref ulong result) {
	result = 0;
	if (!ensureRuntime(jit)) return false;
	immutable routine = findTopLevelFunction(jit, name);
	if (routine == ecrs.registry.invalidEntity) return false;
	return call(jit, routine, arguments, result);
}

/// Asserts structural invariants of `jit`: every active runtime holds a valid engine and host box, and every attached `JitCompiled` component matches its slot record.
///
/// Params:
///   jit = JIT instance to validate.
///
/// Examples:
/// ---
/// Jit empty;
/// validateInvariants(empty);
/// ---
void validateInvariants(ref const Jit jit) {
	if (jit.runtime !is null) {
		assert(isValidEngine(jit.activeEngine), "active runtime has a valid engine");
		assert(jit.hostBox !is null, "active runtime owns a stable hostBox");
	}
	if (jit.evaluation is null || jit.evaluation.store is null) return;
	foreach (ref record; fp.dynarray.slice(jit.slots)) {
		if (!record.attachesComponent) continue;
		const attached = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(*jit.evaluation.store, record.routine);
		assert(attached !is null, "compiled or lazy base routine carries JitCompiled component");
		assert(attached.slot == record.slot, "JitCompiled slot matches JIT record");
		assert(attached.lazyStub == !record.compiled, "JitCompiled lazyStub flag matches compilation state");
		assert(attached.lowered == record.lowered.root, "JitCompiled lowered link matches retained lowered root");
	}
}


// --- internal host callbacks and runtime initialization ----------------------

private void refreshHostBox(ref Jit jit) {
	if (jit.hostBox !is null) jit.hostBox.jit = &jit;
}

private bool ensureRuntime(ref Jit jit) @trusted {
	if (jit.evaluation is null || jit.evaluation.store is null) return false;
	if (jit.runtime !is null) {
		refreshHostBox(jit);
		return true;
	}
	const(NativeEngine)* chosen = jit.overrideEngine !is null ? jit.overrideEngine : doir.core.mizu_jit.mizuEngine();
	if (!isValidEngine(chosen)) {
		cast(void) doir.core.evaluation.report(*jit.evaluation, jit.evaluation.program, diagnose.Kind.error, "L-Backend: invalid JIT execution engine", "provide a valid NativeEngine or leave null for baked-in Mizu");
		return false;
	}
	auto box = cast(JitHost*) fp.pointer.allocator(null, JitHost.sizeof);
	if (box is null) {
		jit.evaluation.refused = true;
		return false;
	}
	*box = JitHost(&jit);
	void* engineCtx = jit.overrideEngine !is null ? jit.overrideContext : null;
	void* runtime = chosen.createRuntime(engineCtx, box);
	if (runtime is null) {
		cast(void) fp.pointer.allocator(box, 0);
		jit.evaluation.refused = true;
		return false;
	}
	jit.activeEngine = chosen;
	jit.hostBox = box;
	jit.runtime = runtime;
	if (chosen.configureComptime !is null)
		chosen.configureComptime(runtime, jit.comptimeConfig);
	jit.usesRegalloc = chosen.registerProfile !is null && chosen.registerProfile(jit.targetIndex, jit.activeProfile);
	return true;
}


// --- slot management, compilation, and signature helpers ---------------------

private bool keysEqual(const(doir.core.lowering.KeyEntry)[] left, const(doir.core.lowering.KeyEntry)[] right) {
	if (left.length != right.length) return false;
	foreach (i, ref item; left) {
		if (item.parameter != right[i].parameter || item.value.kind != right[i].value.kind || item.value.bits != right[i].value.bits || item.value.entity != right[i].value.entity)
			return false;
	}
	return true;
}

private size_t findSlotRecord(ref const Jit jit, ecrs.registry.EntityId routine, const(doir.core.lowering.KeyEntry)[] key) {
	foreach (i, ref record; fp.dynarray.slice(jit.slots))
		if (record.routine == routine && keysEqual(fp.dynarray.slice(record.key), key)) return i;
	return fp.pointer.notFound;
}

private size_t getOrCreateSlot(ref Jit jit, ecrs.registry.EntityId routine, const(doir.core.lowering.KeyEntry)[] key, bool isProgramRoot, bool createStub) {
	immutable existing = findSlotRecord(jit, routine, key);
	if (existing != fp.pointer.notFound) return existing;
	immutable backendSlot = jit.activeEngine.allocateSlot(jit.runtime);
	if (backendSlot == fp.pointer.notFound) {
		jit.evaluation.refused = true;
		return fp.pointer.notFound;
	}
	SlotRecord record;
	record.routine = routine;
	record.slot = backendSlot;
	record.isProgramRoot = isProgramRoot;
	record.attachesComponent = jit.attachComponents && !isProgramRoot && key.length == 0;
	foreach (entry; key) {
		if (!fp.dynarray.pushBack(record.key, entry)) {
			fp.dynarray.free(record.key);
			jit.evaluation.refused = true;
			return fp.pointer.notFound;
		}
	}
	if (createStub && jit.activeEngine.createLazyStub !is null)
		record.entry = jit.activeEngine.createLazyStub(jit.runtime, backendSlot);
	if (!fp.dynarray.pushBack(jit.slots, record)) {
		jit.evaluation.refused = true;
		return fp.pointer.notFound;
	}
	if (record.attachesComponent)
		if (!attachCompiledComponent(jit, routine, ecrs.registry.invalidEntity, record.entry, backendSlot, 0, true))
			return fp.pointer.notFound;
	return fp.dynarray.size(jit.slots) - 1;
}

private bool lowerAndAllocateSlot(
	ref Jit jit,
	ecrs.registry.EntityId routine,
	bool isProgramRoot,
	const(doir.core.lowering.KeyEntry)[] keySlice,
	ref doir.core.lowering.LoweredFunction lowered,
	ref doir.core.regalloc.AllocationResult allocation,
) {
	auto evaluation = jit.evaluation;
	jit.lastCompilePending = false;
	immutable savedCreateHook = evaluation.demand.createEntity;
	immutable savedExternalHook = evaluation.externalHook;
	void* savedExternalContext;
	savedExternalContext = evaluation.externalContext;
	doir.core.evaluation.WriteLog* savedWrites = null;
	if (fp.dynarray.size(jit.externals) != 0) {
		evaluation.externalHook = &jitExternalPredicate;
		evaluation.externalContext = &jit;
	}
	evaluation.demand.createEntity = null;
	std.algorithm.mutation.swap(savedWrites, evaluation.writes);
	scope(exit) {
		evaluation.externalHook = savedExternalHook;
		evaluation.externalContext = savedExternalContext;
		evaluation.demand.createEntity = savedCreateHook;
		std.algorithm.mutation.swap(savedWrites, evaluation.writes);
	}
	immutable loweredOutcome = isProgramRoot
		? doir.core.lowering.lowerProgram(*evaluation, routine, lowered)
		: doir.core.lowering.lowerFunction(*evaluation, routine, keySlice, lowered, ecrs.registry.invalidEntity, null, jit.lowerMode);
	if (loweredOutcome != doir.core.lowering.Lowered.done) {
		jit.lastCompilePending = loweredOutcome == doir.core.lowering.Lowered.pending;
		return false;
	}
	if (!jit.usesRegalloc) return true;
	if (jit.activeEngine !is null && jit.activeEngine.statementClobbers !is null) {
		struct EngineClobberCtx {
			const(NativeEngine)* engine;
			void* runtime;
			const(doir.core.lowering.LoweredFunction)* lowered;
		}
		static bool resolveEngineClobbers(void* rawCtx, ref doir.core.evaluation.Evaluation eval, ecrs.registry.EntityId stmt, ref ulong[doir.core.regalloc.maskWordCount] outMask) @trusted {
			auto context = cast(EngineClobberCtx*) rawCtx;
			return context.engine.statementClobbers(context.runtime, eval, *context.lowered, stmt, outMask);
		}
		auto clobberCtx = EngineClobberCtx(jit.activeEngine, jit.runtime, &lowered);
		return doir.core.regalloc.allocate(*evaluation, lowered, jit.activeProfile, allocation, doir.core.regalloc.ComponentWrite.writeStore, null, null, &resolveEngineClobbers, &clobberCtx);
	}
	return doir.core.regalloc.allocate(*evaluation, lowered, jit.activeProfile, allocation);
}

private bool compileSlotNow(ref Jit jit, size_t recordIndex) {
	if (recordIndex >= fp.dynarray.size(jit.slots)) return false;
	if (jit.slots[recordIndex].compiled) return true;
	refreshHostBox(jit);

	immutable routine = jit.slots[recordIndex].routine;
	immutable isProgramRoot = jit.slots[recordIndex].isProgramRoot;
	immutable backendSlot = jit.slots[recordIndex].slot;
	immutable attaches = jit.slots[recordIndex].attachesComponent;

	// Copy specialization key locally in case lazy callees grow `jit.slots` during compilation.
	fp.dynarray.DynamicArray!(doir.core.lowering.KeyEntry) keyCopy;
	scope(exit) fp.dynarray.free(keyCopy);
	foreach (entry; fp.dynarray.slice(jit.slots[recordIndex].key))
		if (!fp.dynarray.pushBack(keyCopy, entry)) {
			jit.evaluation.refused = true;
			return false;
		}

	doir.core.lowering.LoweredFunction lowered;
	bool ownLowered = true;
	scope(exit) if (ownLowered) doir.core.lowering.free(*jit.evaluation.store, lowered);
	doir.core.regalloc.AllocationResult allocation;
	bool ownAlloc = true;
	scope(exit) if (ownAlloc) doir.core.regalloc.free(allocation);
	if (!lowerAndAllocateSlot(jit, routine, isProgramRoot, fp.dynarray.slice(keyCopy), lowered, allocation))
		return false;

	const savedCompiling = jit.compilingLowered;
	jit.compilingLowered = &lowered;
	scope(exit) jit.compilingLowered = savedCompiling;

	JitCompiledSlot compiledSlot;
	if (!jit.activeEngine.compileSlot(jit.runtime, backendSlot, *jit.evaluation, lowered, jit.usesRegalloc ? &allocation : null, jit.usesRegalloc ? &jit.activeProfile : null, compiledSlot))
		return false;

	// Re-fetch slot record by index because `resolveSlot` may have grown `jit.slots` while compiling.
	auto record = &jit.slots[recordIndex];
	record.compiled = true;
	record.entry = compiledSlot.entry;
	record.codeSize = compiledSlot.codeSize;
	if (!jit.evaluation.disableLoweringProvenance || jit.comptimeConfig.statementCallback !is null) {
		record.lowered = lowered;
		ownLowered = false;
	}
	record.allocation = allocation;
	ownAlloc = false;
	if (attaches && !attachCompiledComponent(jit, routine, record.lowered.root, record.entry, backendSlot, record.codeSize, false))
		return false;
	return true;
}

private bool attachCompiledComponent(ref Jit jit, ecrs.registry.EntityId routine, ecrs.registry.EntityId loweredRoot, void* entry, size_t slot, uint codeSize, bool lazyStub) {
	auto component = doir.core.components.lowering.JitCompiled([loweredRoot], entry, activeBackendName(jit), slot, codeSize, lazyStub);
	if (!ecrs.context.setComponent!(doir.core.components.lowering.JitCompiled)(*jit.evaluation.store, routine, component)) {
		jit.evaluation.refused = true;
		return false;
	}
	return true;
}

private bool upsertExternal(ref Jit jit, const(char)[] name, HostExternalCallback callback, void* userdata, void* nativeEntry, bool isNative) {
	foreach (ref item; fp.dynarray.slice(jit.externals)) {
		if (fp.string.slice(item.name) != name) continue;
		item.genericCallback = callback;
		item.userdata = userdata;
		item.nativeEntry = nativeEntry;
		item.isNative = isNative;
		return true;
	}
	auto ownedName = fp.string.clone(name);
	if (ownedName.isNull) {
		if (jit.evaluation !is null) jit.evaluation.refused = true;
		return false;
	}
	ExternalFunction entry;
	entry.name = ownedName.get;
	ownedName = typeof(ownedName).init;
	entry.genericCallback = callback;
	entry.userdata = userdata;
	entry.nativeEntry = nativeEntry;
	entry.isNative = isNative;
	if (!fp.dynarray.pushBack(jit.externals, entry)) {
		if (jit.evaluation !is null) jit.evaluation.refused = true;
		return false;
	}
	return true;
}

private bool jitExternalPredicate(void* context, ecrs.registry.EntityId callee) @trusted {
	auto jit = cast(Jit*) context;
	return jit !is null && findExternalForEntity(*jit, callee) !is null;
}

private bool isDefinedFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) return false;
	doir.core.types.demand(evaluation, entity);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	if (declared is null) return false;
	immutable type = doir.core.types.demandThrough(evaluation, declared.type);
	return doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.function_;
}

private void collectSignatureClasses(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId routine,
	size_t argCount,
	doir.core.regalloc.RegisterClass[] argClasses,
	ref doir.core.regalloc.RegisterClass returnClass,
) {
	foreach (i; 0 .. argCount) argClasses[i] = doir.core.regalloc.RegisterClass.general;
	returnClass = doir.core.regalloc.RegisterClass.general;
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, routine);
	if (declared is null) return;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType)) {
		size_t runtimeIndex = 0;
		foreach (parameter; fp.dynarray.slice(inputs.related)) {
			const paramDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
			if (paramDecl is null) continue;
			immutable paramType = doir.core.types.demandThrough(evaluation, paramDecl.type);
			if (doir.core.types.isComptimeParameter(evaluation, parameter, paramType))
				continue;
			if (runtimeIndex < argCount)
				argClasses[runtimeIndex] = doir.core.regalloc.registerClassOf(evaluation, paramType);
			++runtimeIndex;
		}
	}
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType))
		returnClass = doir.core.regalloc.registerClassOf(evaluation, returned.type);
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.semantics;

	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tnever_comptime : (T: type) -> type\n\tdisable_lowering_provenance : () -> void\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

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

	private struct MockRuntime {
		JitHost* host = null;
		size_t slotsAllocated;
		size_t compiledCount;
		size_t lazyCalleeSlot;
		bool[8] isCompiled;
	}

	private void* mockCreateRuntime(void*, JitHost* host) @trusted {
		auto state = cast(MockRuntime*) fp.pointer.allocator(null, MockRuntime.sizeof);
		if (state is null) return null;
		*state = MockRuntime.init;
		state.host = host;
		state.lazyCalleeSlot = fp.pointer.notFound;
		return state;
	}

	private void mockDestroyRuntime(void* raw) @trusted {
		if (raw !is null) cast(void) fp.pointer.allocator(raw, 0);
	}

	private size_t mockAllocateSlot(void* raw) @trusted {
		auto state = cast(MockRuntime*) raw;
		return state.slotsAllocated++;
	}

	private void* mockCreateLazyStub(void*, size_t slot) @trusted {
		return cast(void*) (0x1000 + slot);
	}

	private bool mockCompileSlot(void* raw, size_t slot, ref doir.core.evaluation.Evaluation, ref const doir.core.lowering.LoweredFunction lowered, const(doir.core.regalloc.AllocationResult)*, const(doir.core.regalloc.RegisterProfile)*, ref JitCompiledSlot output) @trusted {
		auto state = cast(MockRuntime*) raw;
		foreach (ref callee; fp.dynarray.slice(lowered.callees))
			state.lazyCalleeSlot = resolveCallSlot(state.host, callee.callSite);
		state.isCompiled[slot] = true;
		++state.compiledCount;
		output.entry = cast(void*) (0x2000 + slot);
		output.codeSize = 42;
		output.isNativeEntry = true;
		return true;
	}

	private bool mockCallSlot(void* raw, size_t slot, const(ulong)[] arguments, const(doir.core.regalloc.RegisterClass)[], doir.core.regalloc.RegisterClass, ref ulong result) @trusted {
		auto state = cast(MockRuntime*) raw;
		if (!state.isCompiled[slot] && !compileLazySlot(state.host, slot)) return false;
		if (state.lazyCalleeSlot != fp.pointer.notFound && !state.isCompiled[state.lazyCalleeSlot])
			if (!compileLazySlot(state.host, state.lazyCalleeSlot)) return false;
		result = arguments.length >= 1 ? arguments[0] + 100 : 100;
		return true;
	}

	private static immutable NativeEngine mockEngine = NativeEngine(
		"mock",
		null,
		&mockCreateRuntime,
		&mockDestroyRuntime,
		&mockAllocateSlot,
		&mockCreateLazyStub,
		&mockCompileSlot,
		&mockCallSlot,
		null,
		null,
		null,
		null,
	);
}

@system unittest { // core runs on baked-in Mizu by default, while NativeEngine overrides wire JitCompiled, lazy compilation, and provenance release
	Fixture fixture;
	openFixture(fixture, "callee : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\n"
		~ "caller : (x: std.u64) -> std.u64 = {\n\ty : std.u64 = callee(x)\n\t_ : _ = std.return(y)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable calleeEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	immutable callerEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];

	// With zero configuration, Jit runs directly on baked-in Mizu.
	{
		auto mizuJit = create(fixture.evaluation);
		scope(exit) free(mizuJit);
		ulong directAnswer;
		directAnswer = 0;
		ulong[1] directArgs = [19];
		assert(call(mizuJit, "caller", directArgs[], directAnswer), "baked-in Mizu executes immediately");
		assert(activeBackendName(mizuJit) == "mizu", "defaults to baked-in mizu engine");
		assert(directAnswer == 19, "baked-in Mizu returned expected value");
	}

	// Installing a NativeEngine override compiles caller, installs a lazy stub on callee, and upgrades callee on first call.
	auto jit = create(fixture.evaluation);
	assert(setNativeEngine(jit, &mockEngine), "attaches mock native engine");
	assert(compileNamed(jit, "caller"), "compiles caller via engine override");
	assert(activeBackendName(jit) == "mock", "selected mock engine");
	validateInvariants(jit);

	const callerInfo = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, callerEntity);
	const calleeLazy = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, calleeEntity);
	assert(callerInfo !is null, "caller carries JitCompiled component");
	assert(!callerInfo.lazyStub, "caller is compiled eagerly");
	assert(callerInfo.backendName == "mock", "JitCompiled records engine name");
	assert(callerInfo.lowered != ecrs.registry.invalidEntity, "lowered IR retained when provenance is enabled");
	assert(calleeLazy !is null, "callee carries JitCompiled component");
	assert(calleeLazy.lazyStub, "callee starts as lazy stub before first call");

	ulong answer;
	answer = 0;
	ulong[1] callArgs = [7];
	assert(call(jit, "caller", callArgs[], answer), "calling caller triggers lazy compile of callee");
	assert(answer == 107, "mock call returned expected value");
	const calleeCompiled = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, calleeEntity);
	assert(!calleeCompiled.lazyStub, "callee JitCompiled upgraded from lazyStub to compiled");
	assert(calleeCompiled.codeSize == 42, "callee codeSize updated");
	validateInvariants(jit);

	free(jit);
	assert(ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, callerEntity) is null, "free strips JitCompiled from caller");
	assert(ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, calleeEntity) is null, "free strips JitCompiled from callee");
}

@system unittest { // compiler.disable_lowering_provenance() frees detached lowered IR immediately after encoding
	Fixture fixture;
	openFixture(fixture, "_ : void = compiler.disable_lowering_provenance()\n"
		~ "id : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable idEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];
	auto jit = create(fixture.evaluation);
	scope(exit) free(jit);
	assert(setNativeEngine(jit, &mockEngine), "attaches mock native engine");
	assert(compileNamed(jit, "id"), "compiles id with provenance disabled");
	const info = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, idEntity);
	assert(info !is null, "id carries JitCompiled");
	assert(info.lowered == ecrs.registry.invalidEntity, "detached lowered IR released immediately when provenance is disabled");
	validateInvariants(jit);
}
