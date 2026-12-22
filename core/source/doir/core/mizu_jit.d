/// Portable baked-in Mizu bytecode JIT and comptime engine (`T-Intrinsic`, `H-Det`, `roadmap.md` Phase 8 & Phase 12).
/// Lowers a flat standard-DOIR `LoweredFunction` and its `AllocationResult` directly into Mizu `Opcode` streams executed inside the host process on every architecture (x86-64, ARM64, macOS, Linux, and `wasm32-wasi`).
/// Custom DOIRcore instructions are registered via `mizu.lookup.Lookup!(doir.core.mizu_jit)` without touching `mizu.lookup.defaultLookup`.
///
/// Examples:
/// ---
/// static import mizu.lookup;
/// assert(CoreLookup.entryCount > mizu.lookup.defaultLookup.entryCount);
/// ---
module doir.core.mizu_jit;

static import bc.thread;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_memory;
static import doir.core.host_names;
static import doir.core.jit;
static import doir.core.limits;
static import doir.core.lowering;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.std.memory;
static import doir.core.std.numbers;
static import doir.core.std.os;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.io.library;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import mizu.config;
static import mizu.ffi.libffi;
static import mizu.ffi.trampoline;
static import mizu.instructions.atomic;
static import mizu.instructions.core;
static import mizu.instructions.unsafe;
static import mizu.instructions.vector.floating;
static import mizu.instructions.vector.integer;
static import mizu.lookup;
static import mizu.opcode;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types and custom Mizu lookup -------------------------------------

/// Extended Mizu instruction lookup table adding DOIRcore's runtime instructions on top of `mizu.lookup.defaultLookup`.
alias CoreLookup = mizu.lookup.Lookup!(doir.core.mizu_jit);

/// Callback invoked by `doirIndirectCall` when a lazy callee slot has not been compiled yet (`L-Embed`).
alias LazyCompileCallback = bool function(void* context, size_t slot) @nogc nothrow;

/// Callback invoked by `doirHostHook` for runtime host hooks other than `std.diagnostics.assert` (`H-Hook`).
alias HostHookCallback = ulong function(void* context, const(char)[] path, ulong firstArg, ulong secondArg, ref bool failed) @nogc nothrow;

/// Callback invoked by `doirHostHook` for general multi-argument `compiler.*` and `HostServices` statements during comptime Mizu execution (`C-Interpret`, `H-Hook`).
alias StatementHookCallback = doir.core.jit.StatementHookCallback;

/// Maximum arguments captured inline in one `HookSpec` for `StatementHookCallback` or `std.os` dispatch.
enum size_t maxHookArguments = 8;

/// Operand source category stored in `HookSpec.argKinds`.
enum HookArgKind : ubyte {
	constant, /// Compile-time 64-bit value stored in `argConsts`.
	register, /// Mizu physical register index stored in `argLocs`.
	spill, /// Byte offset from Mizu `stackPointer` stored in `argLocs`.
	spillAddress, /// Byte offset from Mizu `stackPointer` whose address is passed for an aggregate `statementHook` operand.
}

/// Category of one `doirPrimitive` descriptor stored in `MizuRuntime.primitives`.
enum PrimitiveKind : ubyte {
	evaluate, /// Standard arithmetic, comparison, bitwise, shift, or logical op via `doir.core.primitives.evaluate`.
	convert, /// Integer/float width or kind conversion via `doir.core.primitives.convert`.
	wouldOverflow, /// Overflow predicate via `doir.core.primitives.wouldOverflow`.
	wouldOverflowTruncate, /// Truncation range predicate (`would_overflow.truncate`).
	squareRoot, /// IEEE-754 `f32` or `f64` square root (`std.square_root`).
	isInfinite, /// IEEE-754 infinity check (`std.is_infinite`).
	isNotANumber, /// IEEE-754 NaN check (`std.is_not_a_number`).
	loadFieldBits, /// Bit-level or byte-aligned field load (`pointers.load_field`).
	storeFieldBits, /// Bit-level or byte-aligned field store (`pointers.store_field`).
	bitOp, /// Extended integer bit/multiply operation (`primitives.evaluateBitOp`).
	floatExtra, /// Extended IEEE 754 float math (`primitives.evaluateFloatExtra`).
	addWithCarry, /// Add with carry-in and out-pointer carry-out (`std.integer.add_with_carry`).
	subtractWithBorrow, /// Subtract with borrow-in and out-pointer borrow-out (`std.integer.subtract_with_borrow`).
	memoryCopy, /// Non-overlapping bulk byte copy (`std.memory.copy`).
	memoryMove, /// Overlap-safe bulk byte move (`std.memory.move`).
	memorySet, /// Bulk byte fill (`std.memory.set`).
	memoryCompare, /// Bulk unsigned bytewise comparison (`std.memory.compare`).
	assumeCheck, /// Optimizer assumption / comptime trap (`std.assume`, `std.unreachable`).
}

/// Category of one `doirVectorOp` descriptor stored in `MizuRuntime.vectorSpecs` (`SIMD-Vector`).
enum VectorOpKind : ubyte {
	splat, /// Broadcasts `scratchA` into every lane (`std.vector.splat`).
	extractLane, /// Reads lane `scratchB` from `vScratchA` into scalar `out_` (`std.vector.extract_lane`).
	insertLane, /// Writes `scratchA` into lane `scratchB` of `vScratchA` (`std.vector.insert_lane`).
	shuffleBytes, /// Single-table byte permute of `vScratchA` by `vScratchB` (`std.vector.shuffle_bytes`).
	laneBitmask, /// Extracts one sign/MSB bit per active lane into scalar `out_` (`std.vector.lane_bitmask`).
	bitwise, /// Bitwise AND/OR/XOR over `vScratchA` and `vScratchB`.
	selectBits, /// Bitwise select `(vScratchB & vScratchA) | (vScratchC & ~vScratchA)`.
	binary, /// Lane-wise arithmetic or extremum over `vScratchA` and `vScratchB`.
	fusedMultiplyAdd, /// Lane-wise IEEE FMA `vScratchA * vScratchB + vScratchC`.
	squareRoot, /// Lane-wise IEEE square root of `vScratchA`.
	shift, /// Lane-wise left or right shift of `vScratchA` by scalar `scratchA`.
	compare, /// Lane-wise equality or less-than comparison of `vScratchA` and `vScratchB`.
	overflow, /// Lane-wise integer overflow predicate over `vScratchA` and `vScratchB` or scalar `scratchA`.
	convertLanes, /// Same-lane-count numeric conversion from `vScratchA`.
	promoteLanes, /// Widening numeric conversion from `vScratchA` (`1:1` or `2:1` low half).
	packLanes, /// Narrowing numeric conversion packing `vScratchA` (low) and `vScratchB` (high).
	pointerLoadBytes, /// Exact-width runtime load of `descriptor.byteSize` bytes from address `scratchA`.
	pointerStoreBytes, /// Exact-width runtime store of `descriptor.byteSize` bytes from `vScratchA` to address `scratchA`.
	stackLoadBytes, /// Exact-width runtime load of `descriptor.byteSize` bytes from `stackPointer + scratchA`.
	stackStoreBytes, /// Exact-width runtime store of `descriptor.byteSize` bytes from `vScratchA` to `stackPointer + scratchA`.
	comptimePointerLoad, /// Checked `ComptimeMemory` load of `descriptor.byteSize` bytes from address `scratchA`.
	comptimePointerStore, /// Checked `ComptimeMemory` store of `descriptor.byteSize` bytes from `vScratchA` to address `scratchA`.
	comptimeStackLoad, /// Checked `ComptimeMemory` stack load of `descriptor.byteSize` bytes at offset `scratchA`.
	comptimeStackStore, /// Checked `ComptimeMemory` stack store of `descriptor.byteSize` bytes from `vScratchA` at offset `scratchA`.
}

/// Immutable side-table descriptor executed by `doirVectorOp` (`SIMD-Vector`).
struct VectorSpec {
	doir.core.std.vector.VectorDescriptor sourceDescriptor; /// Primary (or source) vector layout and element descriptor.
	doir.core.std.vector.VectorDescriptor targetDescriptor; /// Destination vector layout for conversions, promotions, and packs.
	VectorOpKind kind = VectorOpKind.splat; /// Kind of vector operation.
	ubyte subOperation = 0; /// Enum-encoded sub-operation (`VectorBitwiseOp`, `VectorBinaryOp`, `VectorShiftDirection`, `VectorCompareOp`, or `VectorOverflowOp`).
}

/// Immutable side-table descriptor executed by `doirPrimitive`.
struct PrimitiveSpec {
	ulong bitOffset = 0; /// Field bit offset for `loadFieldBits` and `storeFieldBits`.
	doir.core.primitives.Number leftNumber; /// Primary (or source) numeric descriptor.
	doir.core.primitives.Number rightNumber; /// Destination numeric descriptor for conversions.
	doir.core.primitives.Operation operation = doir.core.primitives.Operation.add; /// Operation for `evaluate` or `wouldOverflow`.
	PrimitiveKind kind = PrimitiveKind.evaluate; /// Kind of primitive action.
	ubyte subOperation = 0; /// Enum-encoded sub-operation (`BitOp` or `FloatExtraOp`).
}

/// Category of one checked comptime memory instruction stored in `MizuRuntime.memSpecs`.
enum MemOpKind : ubyte {
	enterFrame, /// Enters a comptime stack frame (`MEM-Stack`).
	exitFrame, /// Exits and retires the current comptime stack frame (`MEM-Stack`).
	stackAlloc, /// Allocates a fixed-size stack slot in `ComptimeMemory`.
	stackPush, /// Pushes a dynamic stack slot in `ComptimeMemory`.
	stackRestore, /// Restores the comptime dynamic stack to a previous `stackPush` pointer.
	stackTop, /// Returns the current comptime stack top pointer.
	stackLoad, /// Checked scalar load relative to comptime stack top.
	stackStore, /// Checked scalar store relative to comptime stack top.
	ptrLoad, /// Checked scalar load from a pointer in `ComptimeMemory`.
	ptrStore, /// Checked scalar store to a pointer in `ComptimeMemory`.
	ptrDiff, /// Checked same-region pointer difference.
	ptrLoadField, /// Checked aggregate bit-field load.
	ptrStoreField, /// Checked aggregate bit-field store.
}

/// Side-table descriptor executed by `doirComptimeMem`.
struct MemSpec {
	ulong firstParam = 0; /// Allocation byte size, bit width (`1` for `u1`), or bit offset for field ops.
	ulong secondParam = 0; /// Alignment bytes, scalar byte width, or field bit width.
	MemOpKind kind = MemOpKind.enterFrame; /// Kind of checked comptime memory operation.
}

/// Category of one `doirWideOp` descriptor stored in `MizuRuntime.wideSpecs` (`T-Optional`, `H-Det`).
enum WideOpKind : ubyte {
	evaluateInt, /// 128-bit integer binary, unary, or comparison op via `doir.core.wide_numbers.evaluateInt128`.
	wouldOverflowInt, /// 128-bit integer overflow check via `doir.core.wide_numbers.wouldOverflowInt128`.
	wouldOverflowTruncate, /// 128-bit integer truncation range check via `doir.core.wide_numbers.wouldOverflowTruncate128`.
	widenInt, /// Scalar (`<= 64`-bit) integer in `scratchA` widened to a 128-bit frame slot.
	truncateInt, /// 128-bit integer in frame slot truncated to a scalar (`<= 64`-bit) output register.
	evaluateF80, /// 80-bit IEEE extended binary, unary, or comparison op via `doir.core.wide_numbers.evaluateF80`.
	squareRootF80, /// 80-bit IEEE extended square root via `doir.core.wide_numbers.f80Sqrt`.
	isInfiniteF80, /// 80-bit IEEE extended infinity check via `doir.core.wide_numbers.f80IsInf`.
	isNotANumberF80, /// 80-bit IEEE extended NaN check via `doir.core.wide_numbers.f80IsNaN`.
	convertWide, /// Float/integer conversion involving `u128`, `i128`, or `f80` via `doir.core.wide_numbers.convertWide`.
	comptimePtrLoad, /// Checked `ComptimeMemory` load of `byteSize` bytes from pointer `scratchA` into frame slot `dstOffset`.
	comptimePtrStore, /// Checked `ComptimeMemory` store of `byteSize` bytes from frame slot `leftOffset` to pointer `scratchA`.
	comptimeStackLoad, /// Checked `ComptimeMemory` stack load of `byteSize` bytes at `stackTop + scratchA` into frame slot `dstOffset`.
	comptimeStackStore, /// Checked `ComptimeMemory` stack store of `byteSize` bytes from frame slot `leftOffset` at `stackTop + scratchA`.
}

/// Immutable side-table descriptor executed by `doirWideOp` (`T-Optional`, `H-Det`).
struct WideSpec {
	doir.core.primitives.Number leftNumber; /// Primary (or source) numeric descriptor.
	doir.core.primitives.Number rightNumber; /// Destination numeric descriptor for conversions.
	uint dstOffset = 0; /// Destination frame byte offset when writing a wide/frame result.
	uint leftOffset = 0; /// Left (or source) frame byte offset when reading a wide/frame operand.
	uint rightOffset = 0; /// Right frame byte offset for binary wide operations.
	uint byteSize = 16; /// Byte count for checked comptime aggregate/wide loads and stores.
	doir.core.primitives.Operation operation = doir.core.primitives.Operation.add; /// Operation for `evaluateInt`, `wouldOverflowInt`, or `evaluateF80`.
	WideOpKind kind = WideOpKind.evaluateInt; /// Kind of wide operation.
	bool writesFrame = false; /// True when the result is written to `frameBase + dstOffset` rather than `registers[out_]`.
	bool useFramePointer = false; /// True when frame slots are anchored at `framePointerReg` due to dynamic stack pushes.
}

/// Category of one runtime host hook stored in `MizuRuntime.hooks`.
enum HookKind : ubyte {
	assertHook, /// Runtime `std.diagnostics.assert(cond, message)` check.
	customHook, /// Delegated to `MizuRuntime.hostCallback`.
	statementHook, /// Delegated to `MizuRuntime.statementCallback` with up to `maxHookArguments` live operands.
	osCall, /// Dispatched portably through `doir.core.std.os.callOsSymbol`.
	externalCall, /// Dispatched to an embedder-registered host callback or raw native C function (`I-Extern`, `L-Embed`).
}

/// Immutable side-table descriptor for one embedder-registered external C call (`I-Extern`, `L-Embed`).
struct ExternalCallSpec {
	doir.core.jit.HostExternalCallback genericCallback = null; /// Generic stateful callback when `!isNative`.
	void* userdata = null; /// Opaque pointer forwarded to `genericCallback`.
	void* nativeEntry = null; /// Raw `extern(C)` function pointer when `isNative`.
	doir.core.jit.FunctionSignature signature; /// Scalar parameter and return kinds inferred from the DOIR prototype.
	HookArgKind[doir.core.lowering.maxArguments] argKinds; /// Source location kind for each argument.
	uint[doir.core.lowering.maxArguments] argLocs; /// Register index or stack spill offset for each argument.
	ulong[doir.core.lowering.maxArguments] argConsts; /// Constant bit pattern for `HookArgKind.constant` arguments.
	ubyte argCount = 0; /// Active argument count (`<= doir.core.lowering.maxArguments`).
	bool isNative = false; /// True to invoke `nativeEntry` through `libffi` / `mizu.ffi.trampoline`.
	bool useFramePointer = false; /// True when spill arguments live relative to `framePointerReg`.
	mizu.ffi.trampoline.Handle trampolineHandle; /// Pre-resolved trampoline handle for WASI / `MizuNoLibFFI`.
	static if (!mizu.config.noLibFFI) {
		align(16) ubyte[mizu.ffi.libffi.cifStorageBytes] cif; /// Pre-prepared `ffi_cif` when `isNative`.
		mizu.ffi.libffi.ffi_type*[doir.core.lowering.maxArguments] ffiArgTypes; /// Argument type pointers referenced by `cif`.
	}
}

/// Immutable side-table descriptor executed by `doirHostHook`.
struct HookSpec {
	mixin ecrs.relation.Relates!"statement";
	const(char)[] path; /// Hook path below `std` or `compiler`.
	const(char)[] message; /// Comptime message string (e.g. for `diagnostics.assert`).
	char[96] osName = 0; /// Owned `std.os.*` symbol name for `HookKind.osCall`.
	ubyte osNameLen = 0; /// Active length of `osName`.
	HookKind kind = HookKind.customHook; /// Hook dispatch category.
	ubyte argCount = 0; /// Active argument slots in `argKinds`/`argLocs`/`argConsts` for `statementHook` or `osCall`.
	bool useFramePointer = false; /// True when spill arguments live relative to `framePointerReg`.
	bool resultInFrame = false; /// True when an aggregate `statementHook` writes its bytes directly into `frameBase + resultSpillOffset`.
	uint resultSpillOffset = 0; /// Frame byte offset for an aggregate `statementHook` destination when `resultInFrame` is true.
	HookArgKind[maxHookArguments] argKinds; /// Source location kind for each argument.
	uint[maxHookArguments] argLocs; /// Register index or stack spill offset for each argument.
	ulong[maxHookArguments] argConsts; /// Constant bit pattern for `HookArgKind.constant` arguments.
}

private struct StaticBacking {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	ubyte* data = null;
	size_t sizeBytes = 0;
}

/// Compiled Mizu bytecode buffer for one lowered function.
/// Once compiled, `code` is never resized so `entry()` remains a stable `Opcode*` address across lazy compilation of other functions.
struct MizuFunction {
	fp.dynarray.DynamicArray!(mizu.opcode.Opcode) code; /// Owned Mizu instruction stream.
}

/// Shared runtime dispatch state for a group of compiled Mizu functions (`L-Embed`, `H-Hook`).
struct MizuRuntime {
	fp.dynarray.DynamicArray!(mizu.opcode.Opcode*) slots; /// Mutable slot table mapping function slot indices to entry `Opcode*` (null if lazy).
	fp.dynarray.DynamicArray!PrimitiveSpec primitives; /// Primitive operation descriptors referenced by `doirPrimitive`.
	fp.dynarray.DynamicArray!VectorSpec vectorSpecs; /// SIMD vector operation descriptors referenced by `doirVectorOp`.
	fp.dynarray.DynamicArray!HookSpec hooks; /// Host hook and `std.os` descriptors referenced by `doirHostHook`.
	fp.dynarray.DynamicArray!(ExternalCallSpec*) externalCalls; /// Owned heap descriptors for embedder-registered external C calls (stable addresses for `ffi_cif`).
	fp.dynarray.DynamicArray!MemSpec memSpecs; /// Checked comptime memory descriptors referenced by `doirComptimeMem`.
	fp.dynarray.DynamicArray!WideSpec wideSpecs; /// Wide-number (`u128`, `i128`, `f80`) and checked comptime wide memory descriptors referenced by `doirWideOp`.
	fp.dynarray.DynamicArray!StaticBacking staticBackings; /// Runtime-mode backing buffers for `std.static` slots.
	fp.dynarray.DynamicArray!(fp.io.library.Library*) loadedLibraries; /// Shared library handles opened for runtime `load_from_library` data imports.
	doir.core.jit.JitHost* jitHost = null; /// Stable parent `JitHost` handle for resolving registered external functions.
	LazyCompileCallback compileCallback = null; /// Invoked on first call to a null slot.
	void* compileContext = null; /// Opaque pointer forwarded to `compileCallback`.
	HostHookCallback hostCallback = null; /// Invoked for non-assert runtime host hooks.
	void* hostContext = null; /// Opaque pointer forwarded to `hostCallback`.
	StatementHookCallback statementCallback = null; /// Invoked for `statementHook` descriptors during comptime runs.
	void* statementContext = null; /// Opaque pointer forwarded to `statementCallback`.
	doir.core.std.memory.ComptimeMemory* comptimeMemory = null; /// Checked comptime memory active when `comptimeMode` is true.
	doir.core.std.os.OsTable* osTable = null; /// Active `std.os` dispatch table, or null for the live host OS.
	mizu.opcode.RegistersAndStack* reusableEnv = null; /// Reusable outer-call Mizu environment to avoid zeroing an 8 KB stack per call; owned.
	fp.dynarray.DynamicArray!ubyte reusableComptimeStack; /// Reusable 512 KB comptime stack buffer for outer calls; owned.
	const(char)[] failureMessage; /// Trap or assertion failure message from the most recent execution.
	ulong deadline = 0; /// Optional Mizu deadline timestamp (`0` disables deadline checks).
	ulong timeoutNs = 0; /// Optional per-call relative timeout in nanoseconds refreshed on outer calls.
	uint callDepth = 0; /// Nesting depth of active `executeSlot` invocations on this runtime.
	mizu.opcode.TrapCode lastTrapCode = mizu.opcode.TrapCode.none; /// VM trap code from the most recent execution.
	doir.core.jit.TrapCode trapCode = doir.core.jit.TrapCode.none; /// Structured JIT trap reason from the most recent execution.
	bool failed = false; /// True if the most recent execution trapped or failed an assertion.
	bool hookPending = false; /// True if `statementCallback` stopped execution with a pending result.
	bool comptimeMode = false; /// True to enable checked comptime memory and trapped `std.os.process.exit`.
}

/// Frees the instruction buffer owned by `compiled` and resets it to empty.
///
/// Params:
///   compiled = Compiled Mizu function to release.
///
/// Examples:
/// ---
/// MizuFunction fn;
/// free(fn);
/// assert(entryOf(fn) is null);
/// ---
void free(ref MizuFunction compiled) {
	fp.dynarray.free(compiled.code);
	compiled = MizuFunction.init;
}

/// Frees all runtime tables owned by `runtime` and resets it to empty.
///
/// Params:
///   runtime = Mizu runtime state to release.
///
/// Examples:
/// ---
/// MizuRuntime runtime;
/// free(runtime);
/// assert(!runtime.failed);
/// ---
void free(ref MizuRuntime runtime) @trusted {
	fp.dynarray.free(runtime.slots);
	fp.dynarray.free(runtime.primitives);
	fp.dynarray.free(runtime.vectorSpecs);
	fp.dynarray.free(runtime.hooks);
	foreach (spec; fp.dynarray.slice(runtime.externalCalls))
		if (spec !is null) cast(void) fp.pointer.allocator(spec, 0);
	fp.dynarray.free(runtime.externalCalls);
	fp.dynarray.free(runtime.memSpecs);
	fp.dynarray.free(runtime.wideSpecs);
	foreach (ref backing; fp.dynarray.slice(runtime.staticBackings))
		if (backing.data !is null) doir.core.std.memory.runtimeFree(backing.data);
	fp.dynarray.free(runtime.staticBackings);
	foreach (handle; fp.dynarray.slice(runtime.loadedLibraries))
		if (handle !is null) cast(void) fp.io.library.close(handle);
	fp.dynarray.free(runtime.loadedLibraries);
	if (runtime.reusableEnv !is null)
		cast(void) fp.pointer.allocator(runtime.reusableEnv, 0);
	fp.dynarray.free(runtime.reusableComptimeStack);
	runtime = MizuRuntime.init;
}

/// Returns the stable entry `Opcode*` of `compiled`, or null if empty.
///
/// Params:
///   compiled = Compiled Mizu function.
///
/// Returns: Pointer to the first `Opcode`, or null if empty.
///
/// Examples:
/// ---
/// MizuFunction empty;
/// assert(entryOf(empty) is null);
/// ---
mizu.opcode.Opcode* entryOf(ref MizuFunction compiled) {
	return fp.dynarray.size(compiled.code) == 0 ? null : fp.dynarray.slice(compiled.code).ptr;
}


// --- custom Mizu extension instructions --------------------------------------

private enum mizu.opcode.Register scratchA = mizu.opcode.Registers.t(16);
private enum mizu.opcode.Register scratchB = mizu.opcode.Registers.t(17);
private enum mizu.opcode.Register scratchC = mizu.opcode.Registers.t(18);
private enum mizu.opcode.Register runtimeReg = mizu.opcode.Registers.t(19);
private enum mizu.opcode.Register framePointerReg = mizu.opcode.Registers.a(233);
private enum mizu.opcode.Register indirectTargetReg = mizu.opcode.Registers.a(64);
private enum mizu.opcode.Register vScratchA = mizu.opcode.Registers.v(28);
private enum mizu.opcode.Register vScratchB = mizu.opcode.Registers.v(29);
private enum mizu.opcode.Register vScratchC = mizu.opcode.Registers.v(30);
private enum mizu.opcode.Register vScratchD = mizu.opcode.Registers.v(31);

private bool isVectorReg(mizu.opcode.Register reg) {
	return reg >= mizu.opcode.vectorRegisterFirst;
}

private doir.core.jit.TrapCode trapForMemoryFault(doir.core.std.memory.MemoryFault fault) {
	return fault == doir.core.std.memory.MemoryFault.outOfMemory ? doir.core.jit.TrapCode.outOfMemory : doir.core.jit.TrapCode.memoryFault;
}

private doir.core.jit.TrapCode mapMizuTrap(mizu.opcode.TrapCode code) {
	switch (code) {
		case mizu.opcode.TrapCode.none: return doir.core.jit.TrapCode.none;
		case mizu.opcode.TrapCode.timedOut: return doir.core.jit.TrapCode.timeout;
		case mizu.opcode.TrapCode.stackOverflow: return doir.core.jit.TrapCode.outOfMemory;
		case mizu.opcode.TrapCode.divisionByZero: return doir.core.jit.TrapCode.undefinedOperation;
		case mizu.opcode.TrapCode.signedOverflow: return doir.core.jit.TrapCode.signedOverflow;
		default: return doir.core.jit.TrapCode.invalidCall;
	}
}

private pragma(inline, true) uint opcodeImmediate(const(mizu.opcode.Opcode)* programCounter) @trusted {
	return cast(uint) programCounter.a | (cast(uint) programCounter.b << 16);
}

private pragma(inline, false) bool execDoirComptimeMem(MizuRuntime* runtime, uint index, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment) @trusted {
	if (runtime is null || runtime.comptimeMemory is null || index >= fp.dynarray.size(runtime.memSpecs)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu comptime memory descriptor out of range");
		return false;
	}
	immutable spec = runtime.memSpecs[index];
	ulong resultBits;
	resultBits = 0;
	if (!runComptimeMemSpec(*runtime.comptimeMemory, spec, registers[scratchA], registers[scratchB], resultBits)) {
		runtime.failed = true;
		runtime.trapCode = trapForMemoryFault(runtime.comptimeMemory.lastFault);
		runtime.failureMessage = runtime.comptimeMemory.faultDetail.length != 0 ? runtime.comptimeMemory.faultDetail : "MEM-Access: comptime memory violation";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
		return false;
	}
	if (programCounter.out_ != mizu.opcode.Registers.zero)
		registers[programCounter.out_] = resultBits;
	return true;
}

/// Executes a checked `ComptimeMemory` operation indexed by `immediate` on operands in `t16`/`t17`, writing any result to `out_`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirComptimeMem !is null);
/// ---
extern(C) void* doirComptimeMem(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable index = opcodeImmediate(programCounter);
	immutable trapped = !execDoirComptimeMem(runtime, index, programCounter, registers, environment);
	cast(void) trapped;
	mixin(mizu.opcode.nextOrTrap);
}

/// Computes the host pointer address of `stackPointer + immediate` and writes it to `out_`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirStackAddress !is null);
/// ---
extern(C) void* doirStackAddress(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	immutable offset = opcodeImmediate(programCounter);
	registers[programCounter.out_] = cast(ulong) cast(size_t)(stackPointer + offset);
	mixin(mizu.opcode.nextInstruction);
}

/// Pushes a Mizu stack frame of `immediate` bytes aligned down to `1 << out_` bytes, saving the previous stack pointer at `[stackPointer + immediate]`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirAlignFramePush !is null);
/// ---
extern(C) void* doirAlignFramePush(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	immutable uint total = opcodeImmediate(programCounter);
	immutable uint shift = programCounter.out_;
	immutable size_t alignMask = shift >= 64 ? 0 : (size_t(1) << shift) - 1;
	immutable size_t spAddr = cast(size_t) stackPointer;
	immutable size_t boundary = cast(size_t) environment.stackBoundary;
	immutable size_t needed = cast(size_t) total + 8;
	bool trapped = spAddr < boundary || spAddr - boundary < needed;
	if (!trapped) {
		immutable size_t alignedAddr = (spAddr - needed) & ~alignMask;
		if (alignedAddr < boundary) {
			trapped = true;
		} else {
			stackPointer = cast(ubyte*) alignedAddr;
			*cast(ulong*)(stackPointer + total) = cast(ulong) spAddr;
		}
	}
	if (trapped)
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.stackOverflow, "Stack overflow.");
	mixin(mizu.opcode.nextOrTrap);
}

/// Restores the saved Mizu stack pointer stored at `[stackPointer + immediate]` by `doirAlignFramePush`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirAlignFramePop !is null);
/// ---
extern(C) void* doirAlignFramePop(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	immutable uint total = opcodeImmediate(programCounter);
	ubyte* savedSp = cast(ubyte*) cast(size_t)(*cast(ulong*)(stackPointer + total));
	immutable bool trapped = savedSp < stackPointer || savedSp > environment.stackBottom;
	if (trapped)
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.stackUnderflow, "Stack underflow.");
	else
		stackPointer = savedSp;
	mixin(mizu.opcode.nextOrTrap);
}

/// Computes `registers[framePointerReg] + immediate` and writes it to `out_` (`MEM-Stack`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirFrameAddress !is null);
/// ---
extern(C) void* doirFrameAddress(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	immutable offset = opcodeImmediate(programCounter);
	registers[programCounter.out_] = registers[framePointerReg] + offset;
	mixin(mizu.opcode.nextInstruction);
}

/// Resets Mizu's live `stackPointer` back to `registers[framePointerReg]` before frame teardown (`MEM-Stack`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirRestoreFrameSp !is null);
/// ---
extern(C) void* doirRestoreFrameSp(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	ubyte* anchor = cast(ubyte*) cast(size_t) registers[framePointerReg];
	immutable bool trapped = anchor < environment.stackBoundary || anchor > environment.stackBottom;
	if (trapped)
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.stackUnderflow, "Stack frame anchor invalid.");
	else
		stackPointer = anchor;
	mixin(mizu.opcode.nextOrTrap);
}

/// Pushes `registers[a]` bytes aligned to `max(registers[b], 8)` onto Mizu's stack, saving the previous `stackPointer` at `[out_ - 8]` (`MEM-Stack`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirDynamicStackPush !is null);
/// ---
extern(C) void* doirDynamicStackPush(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	immutable size_t amount = cast(size_t) registers[programCounter.a];
	immutable size_t reqAlign = cast(size_t) registers[programCounter.b];
	immutable size_t effAlign = reqAlign < 8 ? 8 : reqAlign;
	immutable size_t spAddr = cast(size_t) stackPointer;
	immutable size_t boundary = cast(size_t) environment.stackBoundary;
	bool trapped = amount > spAddr - boundary || spAddr - boundary - amount < 8;
	if (!trapped) {
		immutable size_t aligned = (spAddr - amount) & ~(effAlign - 1);
		if (aligned < boundary + 8) {
			trapped = true;
		} else {
			stackPointer = cast(ubyte*)(aligned - 8);
			*cast(ulong*) stackPointer = cast(ulong) spAddr;
			registers[programCounter.out_] = cast(ulong) aligned;
		}
	}
	if (trapped)
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.stackOverflow, "Stack overflow.");
	mixin(mizu.opcode.nextOrTrap);
}

/// Restores Mizu's `stackPointer` from `[registers[a] - 8]` saved by `doirDynamicStackPush` (`MEM-Stack`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirDynamicStackRestore !is null);
/// ---
extern(C) void* doirDynamicStackRestore(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	immutable size_t ptrAddr = cast(size_t) registers[programCounter.a];
	immutable size_t boundary = cast(size_t) environment.stackBoundary;
	immutable size_t bottom = cast(size_t) environment.stackBottom;
	bool trapped = ptrAddr < boundary + 8 || ptrAddr > bottom;
	if (!trapped) {
		immutable size_t savedSp = cast(size_t)(*cast(ulong*)(ptrAddr - 8));
		if (savedSp < boundary || savedSp > bottom)
			trapped = true;
		else
			stackPointer = cast(ubyte*) savedSp;
	}
	if (trapped)
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.stackUnderflow, "MEM-Stack: invalid stack.restore pointer.");
	mixin(mizu.opcode.nextOrTrap);
}

private pragma(inline, false) const(mizu.opcode.Opcode)* resolveDoirIndirectTarget(MizuRuntime* runtime, uint slot, mizu.opcode.Opcode* programCounter, mizu.opcode.RegistersAndStack* environment) @trusted {
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) {
		if (runtime !is null) {
			runtime.failed = true;
			runtime.failureMessage = "Mizu indirect call slot out of range";
		}
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu indirect call slot out of range");
		return null;
	}
	if (runtime.slots[slot] is null && runtime.compileCallback !is null)
		cast(void) runtime.compileCallback(runtime.compileContext, slot);
	const target = runtime.slots[slot];
	if (target is null) {
		runtime.failed = true;
		runtime.failureMessage = "Mizu lazy callee failed to compile";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu lazy callee failed to compile");
		return null;
	}
	return target;
}

/// Calls the function slot indexed by `immediate` through `MizuRuntime.slots`, triggering lazy compilation on first call if null (`L-Embed`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirIndirectCall !is null);
/// ---
extern(C) void* doirIndirectCall(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable slot = opcodeImmediate(programCounter);
	const target = resolveDoirIndirectTarget(runtime, slot, programCounter, environment);
	immutable trapped = target is null;
	if (!trapped) {
		registers[mizu.opcode.Registers.ra] = cast(ulong) cast(size_t)(programCounter + 1);
		programCounter = cast(mizu.opcode.Opcode*) target - 1;
	}
	mixin(mizu.opcode.nextOrTrap);
}

/// Tail-calls the function slot indexed by `immediate` in O(1) stack space without overwriting `ra` (`B-Tail`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirTailCall !is null);
/// ---
extern(C) void* doirTailCall(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable slot = opcodeImmediate(programCounter);
	const target = resolveDoirIndirectTarget(runtime, slot, programCounter, environment);
	immutable trapped = target is null;
	if (!trapped)
		programCounter = cast(mizu.opcode.Opcode*) target - 1;
	mixin(mizu.opcode.nextOrTrap);
}

/// High-bit tag on Mizu comptime function handles so they never collide with small integers (`FP-Address`, `O-Reloc`).
package(doir.core) enum ulong mizuComptimeFnTag = size_t.sizeof == 8 ? 0x0000_5000_0000_0000UL : 0xD000_0000UL;
private enum ulong mizuComptimeFnMask = size_t.sizeof == 8 ? 0xFFFF_FFFF_0000_0000UL : 0xF000_0000UL;

private ulong stripMizuFnHandle(ulong rawHandle) {
	return (rawHandle & mizuComptimeFnMask) == mizuComptimeFnTag ? (rawHandle & ~mizuComptimeFnMask) : rawHandle;
}

/// Calls the function slot encoded (`slot + 1`) in register `a`, trapping on null (`FP-Call`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirIndirectCallReg !is null);
/// ---
extern(C) void* doirIndirectCallReg(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable rawHandle = stripMizuFnHandle(registers[programCounter.a]);
	bool trapped = false;
	if (rawHandle == 0 || rawHandle - 1 > uint.max) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "null function pointer call");
		trapped = true;
	} else {
		const target = resolveDoirIndirectTarget(runtime, cast(uint) (rawHandle - 1), programCounter, environment);
		trapped = target is null;
		if (!trapped) {
			registers[mizu.opcode.Registers.ra] = cast(ulong) cast(size_t)(programCounter + 1);
			programCounter = cast(mizu.opcode.Opcode*) target - 1;
		}
	}
	mixin(mizu.opcode.nextOrTrap);
}

/// Tail-calls the function slot encoded (`slot + 1`) in register `a` in O(1) stack space without overwriting `ra` (`B-Tail`, `FP-Call`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirTailCallReg !is null);
/// ---
extern(C) void* doirTailCallReg(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable rawHandle = stripMizuFnHandle(registers[programCounter.a]);
	bool trapped = false;
	if (rawHandle == 0 || rawHandle - 1 > uint.max) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "null function pointer call");
		trapped = true;
	} else {
		const target = resolveDoirIndirectTarget(runtime, cast(uint) (rawHandle - 1), programCounter, environment);
		trapped = target is null;
		if (!trapped)
			programCounter = cast(mizu.opcode.Opcode*) target - 1;
	}
	mixin(mizu.opcode.nextOrTrap);
}

private pragma(inline, false) bool execDoirPrimitive(MizuRuntime* runtime, uint index, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment) @trusted {
	if (runtime is null || index >= fp.dynarray.size(runtime.primitives)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu primitive descriptor out of range");
		return false;
	}
	immutable spec = runtime.primitives[index];
	immutable answer = runPrimitiveSpec(runtime, spec, registers);
	if (answer.status != doir.core.primitives.Status.defined) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.undefinedOperation;
		runtime.failureMessage = answer.status == doir.core.primitives.Status.undefined ? "undefined primitive operation at runtime" : "unsupported primitive operation at runtime";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.divisionByZero, runtime.failureMessage);
		return false;
	}
	if (programCounter.out_ != mizu.opcode.Registers.zero)
		registers[programCounter.out_] = answer.bits;
	return true;
}

/// Executes the `PrimitiveSpec` indexed by `immediate` on operands in `t16` (`scratchA`) and `t17` (`scratchB`), writing the result to `out_`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirPrimitive !is null);
/// ---
extern(C) void* doirPrimitive(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable index = opcodeImmediate(programCounter);
	immutable trapped = !execDoirPrimitive(runtime, index, programCounter, registers, environment);
	cast(void) trapped;
	mixin(mizu.opcode.nextOrTrap);
}

private pragma(inline, false) bool execDoirWideComptimeMem(MizuRuntime* runtime, ref const WideSpec spec, ulong* registers, ubyte* stackPointer, mizu.opcode.Opcode* programCounter, mizu.opcode.RegistersAndStack* environment) @trusted {
	auto memory = runtime.comptimeMemory;
	if (memory is null) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu wide comptime memory is not attached");
		return false;
	}
	doir.core.std.memory.resetFault(*memory);
	bool ok = false;
	if (spec.kind == WideOpKind.comptimePtrLoad) {
		ok = doir.core.std.memory.checkedLoad(*memory, cast(const(ubyte)*) cast(size_t) registers[scratchA], stackPointer + spec.dstOffset, spec.byteSize);
	} else if (spec.kind == WideOpKind.comptimePtrStore) {
		ok = doir.core.std.memory.checkedStore(*memory, cast(ubyte*) cast(size_t) registers[scratchA], stackPointer + spec.leftOffset, spec.byteSize);
	} else if (spec.kind == WideOpKind.comptimeStackLoad) {
		const top = doir.core.std.memory.stackTop(*memory);
		const source = top is null ? null : top + cast(size_t) registers[scratchA];
		ok = doir.core.std.memory.checkedLoad(*memory, source, stackPointer + spec.dstOffset, spec.byteSize);
	} else {
		ubyte* target = doir.core.std.memory.stackTop(*memory);
		if (target !is null) target += cast(size_t) registers[scratchA];
		ok = doir.core.std.memory.checkedStore(*memory, target, stackPointer + spec.leftOffset, spec.byteSize);
	}
	if (!ok) {
		runtime.failed = true;
		runtime.trapCode = trapForMemoryFault(memory.lastFault);
		runtime.failureMessage = memory.faultDetail.length != 0 ? memory.faultDetail : "MEM-Access: comptime memory fault";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
		return false;
	}
	return true;
}

private doir.core.wide_numbers.WideAnswer runWideNumericSpec(ref const WideSpec spec, ulong scalarArg, ubyte* stackPointer) @trusted {
	ubyte[16] leftRaw = 0;
	ubyte[16] rightRaw = 0;
	if (spec.kind != WideOpKind.widenInt && !(spec.kind == WideOpKind.convertWide && spec.leftNumber.width <= 64))
		fp.lifecycle.copy(leftRaw[], (stackPointer + spec.leftOffset)[0 .. 16]);
	if (spec.kind == WideOpKind.evaluateInt || spec.kind == WideOpKind.wouldOverflowInt || spec.kind == WideOpKind.evaluateF80)
		fp.lifecycle.copy(rightRaw[], (stackPointer + spec.rightOffset)[0 .. 16]);
	immutable leftSigned = spec.leftNumber.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
	immutable rightSigned = spec.rightNumber.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
	doir.core.wide_numbers.WideAnswer answer;
	switch (spec.kind) {
		case WideOpKind.evaluateInt:
			return doir.core.wide_numbers.evaluateInt128(spec.operation, leftSigned, doir.core.wide_numbers.u128FromBytes(leftRaw), doir.core.wide_numbers.u128FromBytes(rightRaw));
		case WideOpKind.wouldOverflowInt:
			immutable ovAns = doir.core.wide_numbers.wouldOverflowInt128(spec.operation, leftSigned, doir.core.wide_numbers.u128FromBytes(leftRaw), doir.core.wide_numbers.u128FromBytes(rightRaw));
			answer.scalar = ovAns.bits;
			answer.status = ovAns.status;
			return answer;
		case WideOpKind.wouldOverflowTruncate:
			answer.scalar = doir.core.wide_numbers.wouldOverflowTruncate128(doir.core.wide_numbers.u128FromBytes(leftRaw), leftSigned, spec.rightNumber.width, rightSigned) ? 1UL : 0UL;
			return answer;
		case WideOpKind.widenInt:
			answer.bytes = doir.core.wide_numbers.u128ToBytes(doir.core.wide_numbers.widenScalarTo128(scalarArg, spec.leftNumber.width, leftSigned));
			return answer;
		case WideOpKind.truncateInt:
			immutable low = doir.core.wide_numbers.u128FromBytes(leftRaw).low;
			immutable mask = spec.rightNumber.width >= 64 ? ulong.max : (1UL << spec.rightNumber.width) - 1;
			answer.scalar = low & mask;
			return answer;
		case WideOpKind.evaluateF80:
			return doir.core.wide_numbers.evaluateF80(spec.operation, doir.core.wide_numbers.f80FromBytes(leftRaw), doir.core.wide_numbers.f80FromBytes(rightRaw));
		case WideOpKind.squareRootF80:
			answer.bytes = doir.core.wide_numbers.f80ToBytes(doir.core.wide_numbers.f80Sqrt(doir.core.wide_numbers.f80FromBytes(leftRaw)));
			return answer;
		case WideOpKind.isInfiniteF80:
			answer.scalar = doir.core.wide_numbers.f80IsInf(doir.core.wide_numbers.f80FromBytes(leftRaw)) ? 1UL : 0UL;
			return answer;
		case WideOpKind.isNotANumberF80:
			answer.scalar = doir.core.wide_numbers.f80IsNaN(doir.core.wide_numbers.f80FromBytes(leftRaw)) ? 1UL : 0UL;
			return answer;
		case WideOpKind.convertWide:
			return doir.core.wide_numbers.convertWide(spec.leftNumber, spec.rightNumber, leftRaw, scalarArg);
		default:
			answer.status = doir.core.primitives.Status.unsupported;
			return answer;
	}
}

private pragma(inline, false) bool execDoirWideOp(MizuRuntime* runtime, uint index, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	if (runtime is null || index >= fp.dynarray.size(runtime.wideSpecs)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu wide descriptor out of range");
		return false;
	}
	immutable spec = runtime.wideSpecs[index];
	ubyte* frameBase = spec.useFramePointer ? cast(ubyte*) cast(size_t) registers[framePointerReg] : stackPointer;
	if (spec.kind == WideOpKind.comptimePtrLoad || spec.kind == WideOpKind.comptimePtrStore
		|| spec.kind == WideOpKind.comptimeStackLoad || spec.kind == WideOpKind.comptimeStackStore)
		return execDoirWideComptimeMem(runtime, spec, registers, frameBase, programCounter, environment);
	immutable answer = runWideNumericSpec(spec, registers[scratchA], frameBase);
	if (answer.status != doir.core.primitives.Status.defined) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.undefinedOperation;
		runtime.failureMessage = answer.status == doir.core.primitives.Status.undefined ? "undefined wide primitive operation at runtime" : "unsupported wide primitive operation at runtime";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.divisionByZero, runtime.failureMessage);
		return false;
	}
	if (spec.writesFrame) {
		fp.lifecycle.copy((frameBase + spec.dstOffset)[0 .. 16], answer.bytes[]);
	} else if (programCounter.out_ != mizu.opcode.Registers.zero) {
		registers[programCounter.out_] = answer.scalar;
	}
	return true;
}

/// Executes the `WideSpec` indexed by `immediate` on 16-byte stack frame slots or `scratchA` (`T-Optional`, `H-Det`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirWideOp !is null);
/// ---
extern(C) void* doirWideOp(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable index = opcodeImmediate(programCounter);
	immutable trapped = !execDoirWideOp(runtime, index, programCounter, registers, environment, stackPointer);
	cast(void) trapped;
	mixin(mizu.opcode.nextOrTrap);
}

/// Executes the `VectorSpec` indexed by `immediate` on vector/scalar scratch operands, writing the result to vector or scalar register `out_` (`SIMD-Vector`).
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirVectorOp !is null);
/// ---
extern(C) void* doirVectorOp(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable index = opcodeImmediate(programCounter);
	immutable trapped = !execDoirVectorOp(runtime, index, programCounter, registers, environment, stackPointer);
	cast(void) trapped;
	mixin(mizu.opcode.nextOrTrap);
}

private bool runMizuHostHook(ref MizuRuntime runtime, ref const HookSpec hook, ulong* registers, ubyte* stackPointer, ref ulong resultBits, ref bool stopSilently) @trusted {
	resultBits = 0;
	stopSilently = false;
	if (hook.kind == HookKind.externalCall)
		return dispatchExternalCall(runtime, cast(size_t) hook.argConsts[0], registers, stackPointer, resultBits);
	if (hook.kind == HookKind.statementHook || hook.kind == HookKind.osCall) {
		ubyte* frameBase = hook.useFramePointer ? cast(ubyte*) cast(size_t) registers[framePointerReg] : stackPointer;
		ulong[maxHookArguments] argBits;
		foreach (i; 0 .. hook.argCount) {
			final switch (hook.argKinds[i]) {
				case HookArgKind.constant:
					argBits[i] = hook.argConsts[i];
					break;
				case HookArgKind.register:
					argBits[i] = registers[hook.argLocs[i]];
					break;
				case HookArgKind.spill:
					argBits[i] = *cast(const(ulong)*)(frameBase + hook.argLocs[i]);
					break;
				case HookArgKind.spillAddress:
					argBits[i] = cast(ulong) cast(size_t)(frameBase + hook.argLocs[i]);
					break;
			}
		}
		if (hook.kind == HookKind.osCall)
			return dispatchOsHook(runtime, hook, argBits[0 .. hook.argCount], resultBits);
		if (hook.resultInFrame)
			resultBits = cast(ulong) cast(size_t)(frameBase + hook.resultSpillOffset);
		bool isPending = false;
		if (runtime.statementCallback is null
			|| !runtime.statementCallback(runtime.statementContext, hook.statement, argBits.ptr, hook.argCount, &resultBits, &isPending)) {
			runtime.hookPending = isPending;
			runtime.failed = !isPending;
			runtime.trapCode = isPending ? doir.core.jit.TrapCode.hookPending : doir.core.jit.TrapCode.hookFailed;
			stopSilently = true;
			return false;
		}
		return true;
	}
	if (hook.kind == HookKind.assertHook) {
		if ((registers[scratchA] & 1) == 0) {
			runtime.failed = true;
			runtime.trapCode = doir.core.jit.TrapCode.assertion;
			runtime.failureMessage = hook.message.length != 0 ? hook.message : "runtime assertion failed";
			return false;
		}
		return true;
	}
	bool hookFailed;
	hookFailed = false;
	if (runtime.hostCallback !is null)
		resultBits = runtime.hostCallback(runtime.hostContext, hook.path, registers[scratchA], registers[scratchB], hookFailed);
	if (hookFailed) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.hookFailed;
		runtime.failureMessage = "runtime host hook failed";
		return false;
	}
	return true;
}

private pragma(inline, false) bool execDoirHostHook(MizuRuntime* runtime, uint index, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	if (runtime is null || index >= fp.dynarray.size(runtime.hooks)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu host hook out of range");
		return false;
	}
	const hook = runtime.hooks[index];
	ulong resultBits;
	resultBits = 0;
	bool stopSilently;
	stopSilently = false;
	if (!runMizuHostHook(*runtime, hook, registers, stackPointer, resultBits, stopSilently)) {
		if (!stopSilently)
			mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
		return false;
	}
	if (hook.kind != HookKind.assertHook && programCounter.out_ != mizu.opcode.Registers.zero)
		registers[programCounter.out_] = resultBits;
	return true;
}

/// Executes the runtime `HostServices` hook indexed by `immediate` with operands in `t16` and `t17`, writing any result to `out_`.
///
/// Params:
///   programCounter = Current opcode pointer.
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current Mizu stack pointer.
///
/// Returns: Whatever the halted or trapped VM returns.
///
/// Examples:
/// ---
/// assert(&doirHostHook !is null);
/// ---
extern(C) void* doirHostHook(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");

	auto runtime = cast(MizuRuntime*) cast(size_t) registers[runtimeReg];
	immutable index = opcodeImmediate(programCounter);
	immutable trapped = !execDoirHostHook(runtime, index, programCounter, registers, environment, stackPointer);
	cast(void) trapped;
	mixin(mizu.opcode.nextOrTrap);
}


// --- public compilation and execution API ------------------------------------

/// Compiles `lowered` (allocated under `profile`) into Mizu bytecode in `output` and appends any primitive or hook descriptors into `runtime`.
/// Returns `false` on unsupported construct (reported in `evaluation.diagnostics`) or allocation refusal (`evaluation.refused`).
///
/// Params:
///   evaluation = Core evaluation owning the store and strings.
///   lowered = Flat standard-DOIR function produced by `doir.core.lowering`.
///   allocation = Register and frame allocation computed by `doir.core.regalloc`.
///   profile = Mizu `RegisterProfile` used during allocation.
///   runtime = Shared Mizu runtime receiving primitive and hook side-table entries.
///   resolveSlot = Callback resolving direct callee statement entities to slot indices (may be null if no direct calls occur).
///   slotContext = Opaque context passed to `resolveSlot`.
///   output = Output `MizuFunction` receiving compiled opcodes.
///
/// Returns: `true` on success, `false` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import doir.core.regalloc;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.lowering.LoweredFunction empty;
/// doir.core.regalloc.AllocationResult alloc;
/// const profile = doir.core.regalloc.mizuRegisterProfile();
/// MizuRuntime runtime;
/// MizuFunction output;
/// assert(!compileFunction(evaluation, empty, alloc, profile, runtime, null, null, output));
/// ---
bool compileFunction(
	ref doir.core.evaluation.Evaluation evaluation,
	ref const doir.core.lowering.LoweredFunction lowered,
	ref const doir.core.regalloc.AllocationResult allocation,
	ref const doir.core.regalloc.RegisterProfile profile,
	ref MizuRuntime runtime,
	doir.core.regalloc.SlotResolver resolveSlot,
	void* slotContext,
	ref MizuFunction output,
) {
	assert(evaluation.store !is null, "evaluation must have a store");

	free(output);
	if (lowered.root == ecrs.registry.invalidEntity) return false;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (rootBlock is null) return false;

	Emitter emitter;
	emitter.evaluation = &evaluation;
	emitter.lowered = &lowered;
	emitter.allocation = &allocation;
	emitter.profile = &profile;
	emitter.runtime = &runtime;
	emitter.resolveSlot = resolveSlot;
	emitter.slotContext = slotContext;
	emitter.output = &output;
	scope(exit) freeEmitter(emitter);

	collectSavedRegs(emitter);
	if (!emitPrologue(emitter)) return abortCompile(output);
	foreach (statement; fp.dynarray.slice(rootBlock.related))
		if (!emitStatement(emitter, statement)) return abortCompile(output);
	if (!emitEpilogue(emitter)) return abortCompile(output);
	if (!patchBranches(emitter)) return abortCompile(output);
	return true;
}

/// Executes compiled Mizu function at `slot` with `arguments` (64-bit bit patterns) and stores the returned bit pattern into `result`.
/// Returns `true` on normal return, or `false` if the VM trapped or failed a runtime assertion (see `runtime.failureMessage`).
///
/// Params:
///   runtime = Mizu runtime holding compiled function slots and side tables.
///   slot = Function slot index to invoke.
///   arguments = Slice of argument bit patterns (up to 16).
///   result = Output 64-bit return bit pattern (`0` for void functions).
///
/// Returns: `true` if execution finished cleanly without trapping.
///
/// Examples:
/// ---
/// MizuRuntime empty;
/// ulong result = 99;
/// assert(!executeSlot(empty, 0, null, result));
/// ---
bool executeSlot(ref MizuRuntime runtime, size_t slot, const(ulong)[] arguments, ref ulong result) @trusted {
	result = 0;
	runtime.failed = false;
	runtime.hookPending = false;
	runtime.lastTrapCode = mizu.opcode.TrapCode.none;
	runtime.trapCode = doir.core.jit.TrapCode.none;
	runtime.failureMessage = null;
	if (arguments.length > 16 || slot >= fp.dynarray.size(runtime.slots)) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.invalidCall;
		runtime.failureMessage = "Mizu call arguments or slot out of range";
		return false;
	}
	immutable savedDepth = runtime.comptimeMemory !is null ? runtime.comptimeMemory.currentFrame : 0;
	immutable savedDeadline = runtime.deadline;
	immutable outerCall = runtime.callDepth == 0;
	if (outerCall && runtime.timeoutNs != 0)
		runtime.deadline = bc.thread.monotonicNanoseconds() + runtime.timeoutNs;
	++runtime.callDepth;
	auto previousOs = doir.core.std.os.pushOsTable(runtime.osTable);
	scope(exit) {
		--runtime.callDepth;
		if (outerCall) runtime.deadline = savedDeadline;
		doir.core.std.os.popOsTable(previousOs);
		if (runtime.comptimeMemory !is null) {
			while (runtime.comptimeMemory.currentFrame > savedDepth)
				doir.core.std.memory.exitFrame(*runtime.comptimeMemory);
		}
	}
	mizu.opcode.Opcode[2] trampoline = [
		mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirIndirectCall), cast(uint) slot),
		mizu.opcode.Opcode(&mizu.instructions.core.halt),
	];
	mizu.opcode.RegistersAndStack nestedEnvironment = void;
	mizu.opcode.RegistersAndStack* envPtr = outerCall ? prepareOuterEnvironment(runtime, trampoline[]) : null;
	if (envPtr is null) {
		nestedEnvironment = mizu.opcode.RegistersAndStack.init;
		mizu.opcode.setupEnvironment(nestedEnvironment, trampoline[]);
		envPtr = &nestedEnvironment;
	}
	envPtr.errorHandler = &catchTrapHandler;
	envPtr.deadline = runtime.deadline;
	envPtr.memory[runtimeReg] = cast(ulong) cast(size_t) &runtime;
	foreach (i, value; arguments)
		envPtr.memory[mizu.opcode.Registers.a(i)] = value;
	runEnvironmentTrampoline(runtime, outerCall, trampoline[], *envPtr);
	runtime.lastTrapCode = envPtr.trap.code;
	if (runtime.hookPending || runtime.failed || envPtr.trap.code != mizu.opcode.TrapCode.none) {
		if (!runtime.hookPending) runtime.failed = true;
		if (runtime.trapCode == doir.core.jit.TrapCode.none)
			runtime.trapCode = mapMizuTrap(envPtr.trap.code);
		if (runtime.failureMessage.length == 0) runtime.failureMessage = envPtr.trap.message;
		return false;
	}
	result = envPtr.memory[mizu.opcode.Registers.a(0)];
	return true;
}

private mizu.opcode.RegistersAndStack* prepareOuterEnvironment(ref MizuRuntime runtime, const(mizu.opcode.Opcode)[] trampoline) @trusted {
	if (runtime.reusableEnv is null) {
		auto allocated = cast(mizu.opcode.RegistersAndStack*) fp.pointer.allocator(null, mizu.opcode.RegistersAndStack.sizeof);
		if (allocated is null) return null;
		*allocated = mizu.opcode.RegistersAndStack.init;
		runtime.reusableEnv = allocated;
	}
	auto environment = runtime.reusableEnv;
	foreach (regIdx; 0 .. mizu.opcode.totalRegisterWords)
		environment.memory.ptr[regIdx] = 0;
	environment.labelsUntilClock = 0;
	environment.vectorElementWidth = mizu.opcode.VectorElementWidth.bits32;
	environment.staticBase = null;
	environment.staticSize = 0;
	environment.tlsBase = null;
	environment.tlsTemplate = null;
	environment.tlsTemplateSize = 0;
	environment.tlsTotalSize = 0;
	environment.ownsTls = false;
	static if (mizu.config.noHardwareThreads) environment.scheduler = null;
	mizu.opcode.setupEnvironment(*environment, trampoline);
	return environment;
}

private void runEnvironmentTrampoline(ref MizuRuntime runtime, bool outerCall, mizu.opcode.Opcode[] trampoline, ref mizu.opcode.RegistersAndStack environment) @trusted {
	static if (!mizu.config.noHardwareThreads) {
		if (runtime.comptimeMemory !is null) {
			enum size_t comptimeStackBytes = 512 * 1024;
			if (outerCall) {
				if (fp.dynarray.size(runtime.reusableComptimeStack) < comptimeStackBytes)
					cast(void) fp.dynarray.growToSize(runtime.reusableComptimeStack, comptimeStackBytes);
				if (fp.dynarray.size(runtime.reusableComptimeStack) >= comptimeStackBytes) {
					environment.stackBoundary = runtime.reusableComptimeStack.ptr;
					environment.stackBottom = runtime.reusableComptimeStack.ptr + comptimeStackBytes;
					auto programCounter = cast(mizu.opcode.Opcode*) trampoline.ptr;
					cast(void) programCounter.instruction(programCounter, environment.memory.ptr, &environment, environment.stackBottom);
					return;
				}
			} else {
				fp.dynarray.DynamicArray!ubyte comptimeStack;
				scope(exit) fp.dynarray.free(comptimeStack);
				if (fp.dynarray.growToSize(comptimeStack, comptimeStackBytes) !is null) {
					environment.stackBoundary = comptimeStack.ptr;
					environment.stackBottom = comptimeStack.ptr + comptimeStackBytes;
					auto programCounter = cast(mizu.opcode.Opcode*) trampoline.ptr;
					cast(void) programCounter.instruction(programCounter, environment.memory.ptr, &environment, environment.stackBottom);
					return;
				}
			}
		}
	}
	cast(void) mizu.opcode.startFromEnvironment(trampoline, environment);
}


// --- baked-in DOIRcore engine entry point ------------------------------------

/// Returns the baked-in `NativeEngine` descriptor for the portable in-process Mizu VM (used by default in `doir.core.jit`).
///
/// Returns: Pointer to the immutable `mizu` `NativeEngine` descriptor.
///
/// Examples:
/// ---
/// assert(mizuEngine().name == "mizu");
/// ---
const(doir.core.jit.NativeEngine)* mizuEngine() {
	return &mizuEngineDescriptor;
}

private struct MizuClosure {
	MizuEngineState* state = null;
	size_t slot = 0;
	doir.core.jit.FunctionSignature signature;
	static if (!mizu.config.noLibFFI) {
		align(16) ubyte[mizu.ffi.libffi.cifStorageBytes] cif;
		mizu.ffi.libffi.ffi_type*[doir.core.lowering.maxArguments] ffiArgTypes;
		void* writableClosure = null;
		void* executableEntry = null;
	}
}

private struct MizuEngineState {
	MizuRuntime runtime;
	fp.dynarray.DynamicArray!MizuFunction functions;
	fp.dynarray.DynamicArray!(MizuClosure*) closures;
	doir.core.jit.JitHost* host = null;
}

private bool mizuRegisterProfile(size_t targetIndex, ref doir.core.regalloc.RegisterProfile output) {
	output = doir.core.regalloc.mizuRegisterProfile(targetIndex);
	return true;
}

private bool mizuLazyForward(void* rawState, size_t slot) @trusted {
	auto state = cast(MizuEngineState*) rawState;
	return state !is null && doir.core.jit.compileLazySlot(state.host, slot);
}

private void* mizuCreateRuntime(void*, doir.core.jit.JitHost* host) @trusted {
	if (host is null) return null;
	auto state = cast(MizuEngineState*) fp.pointer.allocator(null, MizuEngineState.sizeof);
	if (state is null) return null;
	*state = MizuEngineState.init;
	state.host = host;
	state.runtime.jitHost = host;
	state.runtime.compileCallback = &mizuLazyForward;
	state.runtime.compileContext = state;
	return state;
}

private void freeClosure(MizuClosure* closure) @trusted {
	if (closure is null) return;
	static if (!mizu.config.noLibFFI) {
		if (closure.writableClosure !is null)
			mizu.ffi.libffi.ffi_closure_free(closure.writableClosure);
	}
	cast(void) fp.pointer.allocator(closure, 0);
}

private void mizuDestroyRuntime(void* raw) @trusted {
	if (raw is null) return;
	auto state = cast(MizuEngineState*) raw;
	foreach (closure; fp.dynarray.slice(state.closures))
		freeClosure(closure);
	fp.dynarray.free(state.closures);
	foreach (ref compiled; fp.dynarray.slice(state.functions))
		free(compiled);
	fp.dynarray.free(state.functions);
	free(state.runtime);
	cast(void) fp.pointer.allocator(state, 0);
}

private size_t mizuAllocateSlot(void* raw) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null) return fp.pointer.notFound;
	immutable slot = fp.dynarray.size(state.runtime.slots);
	if (!fp.dynarray.pushBack(state.runtime.slots, cast(mizu.opcode.Opcode*) null)) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(state.functions, MizuFunction.init)) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(state.closures, cast(MizuClosure*) null)) return fp.pointer.notFound;
	return slot;
}

// wrapper: SlotResolver callback matching compileFunction's void* context signature
private size_t mizuResolveHostSlot(void* rawHost, ecrs.registry.EntityId callSite) @trusted {
	return doir.core.jit.resolveCallSlot(cast(doir.core.jit.JitHost*) rawHost, callSite);
}

private bool mizuCompileSlot(void* raw, size_t slot, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, const(doir.core.regalloc.AllocationResult)* allocation, const(doir.core.regalloc.RegisterProfile)* profile, ref doir.core.jit.JitCompiledSlot output) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null || allocation is null || profile is null || slot >= fp.dynarray.size(state.functions))
		return false;
	MizuFunction compiled;
	if (!compileFunction(evaluation, lowered, *allocation, *profile, state.runtime, &mizuResolveHostSlot, state.host, compiled))
		return false;
	free(state.functions[slot]);
	state.functions[slot] = compiled;
	state.runtime.slots[slot] = entryOf(state.functions[slot]);
	output.entry = null;
	output.codeSize = cast(uint) fp.dynarray.size(state.functions[slot].code);
	output.isNativeEntry = false;
	return true;
}

private bool mizuCallSlot(void* raw, size_t slot, const(ulong)[] arguments, const(doir.core.regalloc.RegisterClass)[], doir.core.regalloc.RegisterClass, ref ulong result) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null) return false;
	return executeSlot(state.runtime, slot, arguments, result);
}

private {
	static if (!mizu.config.noLibFFI) {
	private mizu.ffi.libffi.ffi_type* ffiTypeForKind(doir.core.jit.ValueKind kind) @trusted {
		final switch (kind) {
			case doir.core.jit.ValueKind.void_: return &mizu.ffi.libffi.ffi_type_void;
			case doir.core.jit.ValueKind.u1, doir.core.jit.ValueKind.u8: return &mizu.ffi.libffi.ffi_type_uint8;
			case doir.core.jit.ValueKind.u16: return &mizu.ffi.libffi.ffi_type_uint16;
			case doir.core.jit.ValueKind.u32: return &mizu.ffi.libffi.ffi_type_uint32;
			case doir.core.jit.ValueKind.u64: return &mizu.ffi.libffi.ffi_type_uint64;
			case doir.core.jit.ValueKind.i8: return &mizu.ffi.libffi.ffi_type_sint8;
			case doir.core.jit.ValueKind.i16: return &mizu.ffi.libffi.ffi_type_sint16;
			case doir.core.jit.ValueKind.i32: return &mizu.ffi.libffi.ffi_type_sint32;
			case doir.core.jit.ValueKind.i64: return &mizu.ffi.libffi.ffi_type_sint64;
			case doir.core.jit.ValueKind.f32: return &mizu.ffi.libffi.ffi_type_float;
			case doir.core.jit.ValueKind.f64: return &mizu.ffi.libffi.ffi_type_double;
			case doir.core.jit.ValueKind.pointer: return &mizu.ffi.libffi.ffi_type_pointer;
			case doir.core.jit.ValueKind.unsupported: return null;
		}
	}

	private ulong readFfiArgumentBits(const(void)* rawArg, doir.core.jit.ValueKind kind) @trusted {
		final switch (kind) {
			case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported: return 0;
			case doir.core.jit.ValueKind.u1: return (*cast(const(ubyte)*) rawArg) & 1UL;
			case doir.core.jit.ValueKind.u8: return *cast(const(ubyte)*) rawArg;
			case doir.core.jit.ValueKind.u16: return *cast(const(ushort)*) rawArg;
			case doir.core.jit.ValueKind.u32: return *cast(const(uint)*) rawArg;
			case doir.core.jit.ValueKind.u64: return *cast(const(ulong)*) rawArg;
			case doir.core.jit.ValueKind.i8: return cast(ulong) cast(long) *cast(const(byte)*) rawArg;
			case doir.core.jit.ValueKind.i16: return cast(ulong) cast(long) *cast(const(short)*) rawArg;
			case doir.core.jit.ValueKind.i32: return cast(ulong) cast(long) *cast(const(int)*) rawArg;
			case doir.core.jit.ValueKind.i64: return cast(ulong) *cast(const(long)*) rawArg;
			case doir.core.jit.ValueKind.f32: return *cast(const(uint)*) rawArg;
			case doir.core.jit.ValueKind.f64: return *cast(const(ulong)*) rawArg;
			case doir.core.jit.ValueKind.pointer: return cast(ulong) cast(size_t) *cast(const(void*)*) rawArg;
		}
	}

	private void writeFfiClosureResult(void* rawResult, doir.core.jit.ValueKind kind, ulong bits) @trusted {
		final switch (kind) {
			case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported:
				return;
			case doir.core.jit.ValueKind.u1:
				*cast(size_t*) rawResult = cast(size_t) (bits & 1UL);
				return;
			case doir.core.jit.ValueKind.u8:
				*cast(size_t*) rawResult = cast(size_t) (bits & 0xFFUL);
				return;
			case doir.core.jit.ValueKind.u16:
				*cast(size_t*) rawResult = cast(size_t) (bits & 0xFFFFUL);
				return;
			case doir.core.jit.ValueKind.u32:
				*cast(size_t*) rawResult = cast(size_t) (bits & 0xFFFF_FFFFUL);
				return;
			case doir.core.jit.ValueKind.u64:
				*cast(ulong*) rawResult = bits;
				return;
			case doir.core.jit.ValueKind.i8:
				*cast(ptrdiff_t*) rawResult = cast(ptrdiff_t) cast(byte) bits;
				return;
			case doir.core.jit.ValueKind.i16:
				*cast(ptrdiff_t*) rawResult = cast(ptrdiff_t) cast(short) bits;
				return;
			case doir.core.jit.ValueKind.i32:
				*cast(ptrdiff_t*) rawResult = cast(ptrdiff_t) cast(int) bits;
				return;
			case doir.core.jit.ValueKind.i64:
				*cast(long*) rawResult = cast(long) bits;
				return;
			case doir.core.jit.ValueKind.f32:
				*cast(uint*) rawResult = cast(uint) bits;
				return;
			case doir.core.jit.ValueKind.f64:
				*cast(ulong*) rawResult = bits;
				return;
			case doir.core.jit.ValueKind.pointer:
				*cast(void**) rawResult = cast(void*) cast(size_t) bits;
				return;
		}
	}

	private extern(C) void mizuClosureCallback(void*, void* rawResult, void** rawArgs, void* userData) @trusted {
		auto closure = cast(MizuClosure*) userData;
		if (closure is null || closure.state is null) return;
		ulong[doir.core.lowering.maxArguments] argBits = 0;
		foreach (i; 0 .. closure.signature.paramCount)
			argBits[i] = readFfiArgumentBits(rawArgs[i], closure.signature.paramKinds[i]);
		ulong resultBits;
		resultBits = 0;
		immutable ok = executeSlot(closure.state.runtime, closure.slot, argBits[0 .. closure.signature.paramCount], resultBits);
		writeFfiClosureResult(rawResult, closure.signature.returnKind, ok ? resultBits : 0);
	}
	}
}

private void* mizuAddressOfSlot(void* raw, size_t slot) @trusted {
	static if (mizu.config.noLibFFI) {
		return null;
	} else {
		auto state = cast(MizuEngineState*) raw;
		if (state is null || slot >= fp.dynarray.size(state.closures)) return null;
		if (state.closures[slot] !is null) return state.closures[slot].executableEntry;
		doir.core.jit.FunctionSignature sig;
		if (!doir.core.jit.slotSignature(state.host, slot, sig)) return null;
		auto closure = cast(MizuClosure*) fp.pointer.allocator(null, MizuClosure.sizeof);
		if (closure is null) return null;
		*closure = MizuClosure.init;
		closure.state = state;
		closure.slot = slot;
		closure.signature = sig;
		const retType = ffiTypeForKind(sig.returnKind);
		if (retType is null) { freeClosure(closure); return null; }
		foreach (i; 0 .. sig.paramCount) {
			closure.ffiArgTypes[i] = ffiTypeForKind(sig.paramKinds[i]);
			if (closure.ffiArgTypes[i] is null) { freeClosure(closure); return null; }
		}
		if (mizu.ffi.libffi.ffi_prep_cif(closure.cif.ptr, mizu.ffi.libffi.defaultAbi, sig.paramCount, cast(mizu.ffi.libffi.ffi_type*) retType, closure.ffiArgTypes.ptr) != mizu.ffi.libffi.ffi_status.FFI_OK) {
			freeClosure(closure);
			return null;
		}
		closure.writableClosure = mizu.ffi.libffi.ffi_closure_alloc(mizu.ffi.libffi.closureStorageBytes, &closure.executableEntry);
		if (closure.writableClosure is null || closure.executableEntry is null) {
			freeClosure(closure);
			return null;
		}
		if (mizu.ffi.libffi.ffi_prep_closure_loc(closure.writableClosure, closure.cif.ptr, &mizuClosureCallback, closure, closure.executableEntry) != mizu.ffi.libffi.ffi_status.FFI_OK) {
			freeClosure(closure);
			return null;
		}
		state.closures[slot] = closure;
		return closure.executableEntry;
	}
}

private const(char)[] mizuLastFailure(const(void)* raw) @trusted {
	const state = cast(const(MizuEngineState)*) raw;
	return state is null ? null : state.runtime.failureMessage;
}

private void mizuConfigureComptime(void* raw, ref doir.core.jit.JitComptimeConfig config) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null) return;
	state.runtime.deadline = config.deadlineNs;
	state.runtime.timeoutNs = config.timeoutNs;
	state.runtime.comptimeMemory = config.comptimeMemory;
	state.runtime.osTable = config.osTable;
	state.runtime.statementCallback = config.statementCallback;
	state.runtime.statementContext = config.statementContext;
	state.runtime.comptimeMode = config.comptimeMode;
}

private doir.core.jit.TrapCode mizuLastTrapCode(const(void)* raw) @trusted {
	const state = cast(const(MizuEngineState)*) raw;
	return state is null ? doir.core.jit.TrapCode.none : state.runtime.trapCode;
}

private void mizuClearTrap(void* raw) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null) return;
	state.runtime.failed = false;
	state.runtime.hookPending = false;
	state.runtime.lastTrapCode = mizu.opcode.TrapCode.none;
	state.runtime.trapCode = doir.core.jit.TrapCode.none;
	state.runtime.failureMessage = null;
}

private void mizuResetSlot(void* raw, size_t slot) @trusted {
	auto state = cast(MizuEngineState*) raw;
	if (state is null || slot >= fp.dynarray.size(state.functions)) return;
	free(state.functions[slot]);
	state.runtime.slots[slot] = null;
}

private static immutable doir.core.jit.NativeEngine mizuEngineDescriptor = doir.core.jit.NativeEngine(
	"mizu",
	&mizuRegisterProfile,
	&mizuCreateRuntime,
	&mizuDestroyRuntime,
	&mizuAllocateSlot,
	null,
	&mizuCompileSlot,
	&mizuCallSlot,
	&mizuAddressOfSlot,
	&mizuLastFailure,
	&mizuConfigureComptime,
	&mizuLastTrapCode,
	&mizuClearTrap,
	&mizuResetSlot,
);


// --- primitive execution helpers ---------------------------------------------

private void catchTrapHandler(ref mizu.opcode.RegistersAndStack, mizu.opcode.Trap) {
	// Keeps traps non-fatal so `executeSlot` can return `false` cleanly.
}

private bool dispatchOsHook(ref MizuRuntime runtime, ref const HookSpec hook, const(ulong)[] argBits, ref ulong resultBits) @trusted {
	const name = hook.osName[0 .. hook.osNameLen];
	if (runtime.comptimeMode && runtime.comptimeMemory !is null && fp.string.startsWith(name, "std.os.heap."))
		doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	if (!doir.core.std.os.callOsSymbol(runtime.osTable, name, argBits, resultBits)) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.invalidCall;
		runtime.failureMessage = "Mizu: unknown std.os primitive";
		return false;
	}
	if (runtime.comptimeMode && name == "std.os.process.exit") {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.exitCalled;
		runtime.failureMessage = "std.os.process.exit called during comptime evaluation";
		return false;
	}
	if (runtime.comptimeMode && runtime.comptimeMemory !is null && fp.string.startsWith(name, "std.os.heap.")
		&& runtime.comptimeMemory.lastFault != doir.core.std.memory.MemoryFault.none) {
		runtime.failed = true;
		runtime.trapCode = trapForMemoryFault(runtime.comptimeMemory.lastFault);
		runtime.failureMessage = runtime.comptimeMemory.faultDetail.length != 0 ? runtime.comptimeMemory.faultDetail : "MEM-Heap: comptime heap fault";
		return false;
	}
	return true;
}

private bool runComptimeMemSpec(ref doir.core.std.memory.ComptimeMemory memory, ref const MemSpec spec, ulong firstVal, ulong secondVal, ref ulong resultBits) @trusted {
	doir.core.std.memory.resetFault(memory);
	final switch (spec.kind) {
		case MemOpKind.enterFrame:
			doir.core.std.memory.enterFrame(memory);
			return true;
		case MemOpKind.exitFrame:
			doir.core.std.memory.exitFrame(memory);
			return true;
		case MemOpKind.stackAlloc:
			ubyte* slot = doir.core.std.memory.stackAllocate(memory, cast(size_t) spec.firstParam, cast(size_t) spec.secondParam);
			if (slot is null) return false;
			resultBits = cast(ulong) cast(size_t) slot;
			return true;
		case MemOpKind.stackPush:
			ubyte* slot = doir.core.std.memory.stackPush(memory, cast(size_t) firstVal, cast(size_t) secondVal);
			if (slot is null) return false;
			resultBits = cast(ulong) cast(size_t) slot;
			return true;
		case MemOpKind.stackRestore:
			if (!doir.core.std.memory.stackRestore(memory, cast(const(ubyte)*) cast(size_t) firstVal)) return false;
			resultBits = 0;
			return true;
		case MemOpKind.stackTop:
			resultBits = cast(ulong) cast(size_t) doir.core.std.memory.stackTop(memory);
			return true;
		case MemOpKind.stackLoad:
			const top = doir.core.std.memory.stackTop(memory);
			const target = top is null ? null : top + cast(size_t) firstVal;
			if (!doir.core.std.memory.checkedLoadScalar(memory, target, cast(size_t) spec.secondParam, resultBits)) return false;
			if (spec.firstParam == 1) resultBits &= 1;
			return true;
		case MemOpKind.stackStore:
			ubyte* target = doir.core.std.memory.stackTop(memory);
			if (target !is null) target += cast(size_t) secondVal;
			if (!doir.core.std.memory.checkedStoreScalar(memory, target, cast(size_t) spec.secondParam, firstVal)) return false;
			resultBits = firstVal;
			return true;
		case MemOpKind.ptrLoad:
			if (!doir.core.std.memory.checkedLoadScalar(memory, cast(const(ubyte)*) cast(size_t) firstVal, cast(size_t) spec.secondParam, resultBits)) return false;
			if (spec.firstParam == 1) resultBits &= 1;
			return true;
		case MemOpKind.ptrStore:
			if (!doir.core.std.memory.checkedStoreScalar(memory, cast(ubyte*) cast(size_t) firstVal, cast(size_t) spec.secondParam, secondVal)) return false;
			resultBits = secondVal;
			return true;
		case MemOpKind.ptrDiff:
			ptrdiff_t diff;
			diff = 0;
			if (!doir.core.std.memory.checkedDifference(memory, cast(const(ubyte)*) cast(size_t) firstVal, cast(const(ubyte)*) cast(size_t) secondVal, diff)) return false;
			resultBits = cast(ulong) diff;
			return true;
		case MemOpKind.ptrLoadField:
			return runComptimeFieldLoad(memory, cast(const(ubyte)*) cast(size_t) firstVal, spec.firstParam, spec.secondParam, resultBits);
		case MemOpKind.ptrStoreField:
			return runComptimeFieldStore(memory, cast(ubyte*) cast(size_t) firstVal, spec.firstParam, spec.secondParam, secondVal, resultBits);
	}
}

private bool runComptimeFieldLoad(ref doir.core.std.memory.ComptimeMemory memory, const(ubyte)* base, ulong bitOffset, ulong bitWidth, ref ulong resultBits) @trusted {
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	ulong raw;
	raw = 0;
	if (!doir.core.std.memory.checkedLoadScalar(memory, base + byteStart, spanBytes, raw)) return false;
	immutable mask = bitWidth >= 64 ? ulong.max : (1UL << bitWidth) - 1;
	resultBits = (raw >> bitShift) & mask;
	return true;
}

private bool runComptimeFieldStore(ref doir.core.std.memory.ComptimeMemory memory, ubyte* base, ulong bitOffset, ulong bitWidth, ulong valueBits, ref ulong resultBits) @trusted {
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	ubyte* target = base + byteStart;
	ulong current;
	current = 0;
	if (bitShift != 0 || bitWidth % 8 != 0)
		if (!doir.core.std.memory.checkedLoadScalar(memory, target, spanBytes, current)) return false;
	immutable mask = bitWidth >= 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable updated = (current & ~(mask << bitShift)) | ((valueBits & mask) << bitShift);
	if (!doir.core.std.memory.checkedStoreScalar(memory, target, spanBytes, updated)) return false;
	resultBits = valueBits & mask;
	return true;
}

private doir.core.primitives.Answer runComptimeMemoryPrimitive(doir.core.std.memory.ComptimeMemory* memory, PrimitiveKind kind, ulong firstBits, ulong secondBits, size_t length) @trusted {
	ubyte* dstPtr = cast(ubyte*) cast(size_t) firstBits;
	ubyte* srcPtr = cast(ubyte*) cast(size_t) secondBits;
	doir.core.std.memory.resetFault(*memory);
	if (kind == PrimitiveKind.memorySet) {
		fp.dynarray.DynamicArray!ubyte fill;
		scope(exit) fp.dynarray.free(fill);
		if (!fp.dynarray.resize(fill, length)) return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
		foreach (ref byteSlot; fp.dynarray.slice(fill)) byteSlot = cast(ubyte) (secondBits & 0xFF);
		return doir.core.std.memory.checkedStore(*memory, dstPtr, fill.ptr, length)
			? doir.core.primitives.Answer(firstBits) : doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	}
	if (kind == PrimitiveKind.memoryCopy || kind == PrimitiveKind.memoryMove) {
		fp.dynarray.DynamicArray!ubyte scratch;
		scope(exit) fp.dynarray.free(scratch);
		if (!fp.dynarray.resize(scratch, length)) return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
		immutable copied = doir.core.std.memory.checkedLoad(*memory, srcPtr, scratch.ptr, length)
			&& doir.core.std.memory.checkedStore(*memory, dstPtr, scratch.ptr, length);
		return copied ? doir.core.primitives.Answer(firstBits) : doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	}
	fp.dynarray.DynamicArray!ubyte leftBuf, rightBuf;
	scope(exit) { fp.dynarray.free(leftBuf); fp.dynarray.free(rightBuf); }
	if (!fp.dynarray.resize(leftBuf, length) || !fp.dynarray.resize(rightBuf, length))
		return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	if (!doir.core.std.memory.checkedLoad(*memory, dstPtr, leftBuf.ptr, length)
		|| !doir.core.std.memory.checkedLoad(*memory, srcPtr, rightBuf.ptr, length))
		return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	foreach (i; 0 .. length)
		if (leftBuf[i] != rightBuf[i])
			return doir.core.primitives.Answer(cast(ulong) (leftBuf[i] < rightBuf[i] ? -1L : 1L));
	return doir.core.primitives.Answer(0);
}

private doir.core.primitives.Answer runMemoryPrimitive(MizuRuntime* runtime, PrimitiveKind kind, ulong firstBits, ulong secondBits, ulong countBits) @trusted {
	immutable size_t length = cast(size_t) countBits;
	if (length == 0) return doir.core.primitives.Answer(kind == PrimitiveKind.memoryCompare ? 0 : firstBits);
	if (runtime !is null && runtime.comptimeMemory !is null)
		return runComptimeMemoryPrimitive(runtime.comptimeMemory, kind, firstBits, secondBits, length);
	ubyte* dstPtr = cast(ubyte*) cast(size_t) firstBits;
	ubyte* srcPtr = cast(ubyte*) cast(size_t) secondBits;
	if (kind == PrimitiveKind.memorySet) {
		foreach (i; 0 .. length) dstPtr[i] = cast(ubyte) (secondBits & 0xFF);
		return doir.core.primitives.Answer(firstBits);
	}
	if (kind == PrimitiveKind.memoryCopy || (kind == PrimitiveKind.memoryMove && dstPtr <= srcPtr)) {
		foreach (i; 0 .. length) dstPtr[i] = srcPtr[i];
		return doir.core.primitives.Answer(firstBits);
	}
	if (kind == PrimitiveKind.memoryMove) {
		for (size_t i = length; i > 0; --i) dstPtr[i - 1] = srcPtr[i - 1];
		return doir.core.primitives.Answer(firstBits);
	}
	foreach (i; 0 .. length)
		if (dstPtr[i] != srcPtr[i])
			return doir.core.primitives.Answer(cast(ulong) (dstPtr[i] < srcPtr[i] ? -1L : 1L));
	return doir.core.primitives.Answer(0);
}

private doir.core.primitives.Answer runCarryBorrowPrimitive(MizuRuntime* runtime, ref const PrimitiveSpec spec, bool isSub, ulong leftBits, ulong rightBits, ulong flagInBits, ulong outPtrBits) @trusted {
	immutable carryIn = (flagInBits & 1) != 0 ? doir.core.primitives.CarryFlag.set : doir.core.primitives.CarryFlag.clear;
	immutable stepped = isSub
		? doir.core.primitives.evaluateSubtractWithBorrow(spec.leftNumber, leftBits, rightBits, carryIn)
		: doir.core.primitives.evaluateAddWithCarry(spec.leftNumber, leftBits, rightBits, carryIn);
	if (stepped.answer.status != doir.core.primitives.Status.defined) return stepped.answer;
	ubyte* flagPtr = cast(ubyte*) cast(size_t) outPtrBits;
	if (runtime !is null && runtime.comptimeMemory !is null) {
		doir.core.std.memory.resetFault(*runtime.comptimeMemory);
		if (!doir.core.std.memory.checkedStoreScalar(*runtime.comptimeMemory, flagPtr, 1, stepped.carry ? 1UL : 0UL))
			return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	} else {
		*flagPtr = stepped.carry ? 1 : 0;
	}
	return stepped.answer;
}

private doir.core.primitives.Answer runPrimitiveSpec(MizuRuntime* runtime, ref const PrimitiveSpec spec, ulong* registers) @trusted {
	immutable leftBits = registers[scratchA];
	immutable rightBits = registers[scratchB];
	final switch (spec.kind) {
		case PrimitiveKind.evaluate:
			return doir.core.primitives.evaluate(spec.operation, spec.leftNumber, leftBits, rightBits);
		case PrimitiveKind.convert:
			return doir.core.primitives.convert(spec.leftNumber, spec.rightNumber, leftBits);
		case PrimitiveKind.wouldOverflow:
			return doir.core.primitives.wouldOverflow(spec.operation, spec.leftNumber, leftBits, rightBits);
		case PrimitiveKind.wouldOverflowTruncate:
			return doir.core.std.numbers.wouldOverflowTruncate(spec.leftNumber, spec.rightNumber, leftBits);
		case PrimitiveKind.squareRoot:
			return doir.core.std.numbers.squareRoot(spec.leftNumber, leftBits);
		case PrimitiveKind.isInfinite:
			return doir.core.std.numbers.isInfinite(spec.leftNumber, leftBits);
		case PrimitiveKind.isNotANumber:
			return doir.core.std.numbers.isNotANumber(spec.leftNumber, leftBits);
		case PrimitiveKind.loadFieldBits:
			return doir.core.primitives.Answer(readFieldBits(cast(const(ubyte)*) cast(size_t) leftBits, spec.bitOffset, spec.leftNumber.width));
		case PrimitiveKind.storeFieldBits:
			writeFieldBits(cast(ubyte*) cast(size_t) leftBits, spec.bitOffset, spec.leftNumber.width, rightBits);
			return doir.core.primitives.Answer(rightBits & doir.core.primitives.maskOf(spec.leftNumber.width));
		case PrimitiveKind.bitOp:
			return doir.core.primitives.evaluateBitOp(cast(doir.core.primitives.BitOp) spec.subOperation, spec.leftNumber, leftBits, rightBits);
		case PrimitiveKind.floatExtra:
			return doir.core.primitives.evaluateFloatExtra(cast(doir.core.primitives.FloatExtraOp) spec.subOperation, spec.leftNumber, leftBits, rightBits, registers[scratchC]);
		case PrimitiveKind.addWithCarry:
			return runCarryBorrowPrimitive(runtime, spec, false, leftBits, rightBits, registers[scratchC], registers[indirectTargetReg]);
		case PrimitiveKind.subtractWithBorrow:
			return runCarryBorrowPrimitive(runtime, spec, true, leftBits, rightBits, registers[scratchC], registers[indirectTargetReg]);
		case PrimitiveKind.memoryCopy, PrimitiveKind.memoryMove, PrimitiveKind.memorySet, PrimitiveKind.memoryCompare:
			return runMemoryPrimitive(runtime, spec.kind, leftBits, rightBits, registers[scratchC]);
		case PrimitiveKind.assumeCheck:
			return (leftBits & 1) != 0 ? doir.core.primitives.Answer(0) : doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
	}
}

private void copyVectorRegBytes(ulong* registers, mizu.opcode.Register reg, ref ubyte[doir.core.std.vector.maxVectorBytes] buffer, size_t byteSize) @trusted {
	const raw = mizu.instructions.vector.integer.register!ubyte(registers, reg);
	immutable copyLen = byteSize < 16 ? byteSize : 16;
	buffer[] = 0;
	foreach (i; 0 .. copyLen) buffer[i] = raw[i];
}

private void storeVectorRegBytes(ulong* registers, mizu.opcode.Register reg, const(ubyte)[] source, size_t byteSize) @trusted {
	auto target = &mizu.instructions.vector.integer.register!ubyte(registers, reg);
	(*target)[] = 0;
	immutable copyLen = byteSize < 16 ? byteSize : 16;
	foreach (i; 0 .. copyLen) (*target)[i] = source[i];
}

private pragma(inline, false) bool execDoirVectorOp(MizuRuntime* runtime, uint index, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	if (runtime is null || index >= fp.dynarray.size(runtime.vectorSpecs)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu vector descriptor out of range");
		return false;
	}
	immutable spec = runtime.vectorSpecs[index];
	if (spec.kind >= VectorOpKind.pointerLoadBytes)
		return runVectorMemoryOp(*runtime, spec, programCounter, registers, environment, stackPointer);
	return runVectorComputeOp(*runtime, spec, programCounter, registers, environment);
}

private ubyte* resolveComptimeVectorAddress(ref MizuRuntime runtime, VectorOpKind kind, ulong rawAddress) @trusted {
	if (runtime.comptimeMemory is null) return null;
	if (kind == VectorOpKind.comptimeStackLoad || kind == VectorOpKind.comptimeStackStore) {
		ubyte* top = doir.core.std.memory.stackTop(*runtime.comptimeMemory);
		return top is null ? null : top + cast(size_t) rawAddress;
	}
	return cast(ubyte*) cast(size_t) rawAddress;
}

private bool runVectorMemoryOp(ref MizuRuntime runtime, ref const VectorSpec spec, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	immutable size_t byteSize = cast(size_t) spec.sourceDescriptor.totalBytes;
	ubyte[doir.core.std.vector.maxVectorBytes] buffer = 0;
	switch (spec.kind) {
		case VectorOpKind.pointerLoadBytes:
			const ptr = cast(const(ubyte)*) cast(size_t) registers[scratchA];
			foreach (i; 0 .. byteSize) buffer[i] = ptr[i];
			storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		case VectorOpKind.pointerStoreBytes:
			copyVectorRegBytes(registers, vScratchA, buffer, byteSize);
			ubyte* destination = cast(ubyte*) cast(size_t) registers[scratchA];
			foreach (i; 0 .. byteSize) destination[i] = buffer[i];
			if (isVectorReg(programCounter.out_)) storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		case VectorOpKind.stackLoadBytes:
			const ptr = stackPointer + cast(size_t) registers[scratchA];
			foreach (i; 0 .. byteSize) buffer[i] = ptr[i];
			storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		case VectorOpKind.stackStoreBytes:
			copyVectorRegBytes(registers, vScratchA, buffer, byteSize);
			ubyte* destination = stackPointer + cast(size_t) registers[scratchA];
			foreach (i; 0 .. byteSize) destination[i] = buffer[i];
			if (isVectorReg(programCounter.out_)) storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		case VectorOpKind.comptimePointerLoad, VectorOpKind.comptimeStackLoad:
			const base = resolveComptimeVectorAddress(runtime, spec.kind, registers[scratchA]);
			if (runtime.comptimeMemory is null || !doir.core.std.memory.checkedLoad(*runtime.comptimeMemory, base, buffer.ptr, byteSize))
				return failVectorMemory(runtime, programCounter, environment);
			storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		case VectorOpKind.comptimePointerStore, VectorOpKind.comptimeStackStore:
			copyVectorRegBytes(registers, vScratchA, buffer, byteSize);
			ubyte* base = resolveComptimeVectorAddress(runtime, spec.kind, registers[scratchA]);
			if (runtime.comptimeMemory is null || !doir.core.std.memory.checkedStore(*runtime.comptimeMemory, base, buffer.ptr, byteSize))
				return failVectorMemory(runtime, programCounter, environment);
			if (isVectorReg(programCounter.out_)) storeVectorRegBytes(registers, programCounter.out_, buffer[], byteSize);
			return true;
		default:
			return false;
	}
}

private bool failVectorMemory(ref MizuRuntime runtime, mizu.opcode.Opcode* programCounter, mizu.opcode.RegistersAndStack* environment) @trusted {
	runtime.failed = true;
	if (runtime.comptimeMemory !is null) {
		runtime.trapCode = trapForMemoryFault(runtime.comptimeMemory.lastFault);
		runtime.failureMessage = runtime.comptimeMemory.faultDetail.length != 0 ? runtime.comptimeMemory.faultDetail : "MEM-Access: comptime memory violation";
	} else {
		runtime.trapCode = doir.core.jit.TrapCode.memoryFault;
		runtime.failureMessage = "MEM-Access: comptime memory inactive";
	}
	mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
	return false;
}

private doir.core.primitives.Status evaluateVectorSpec(
	ref const VectorSpec spec,
	const(ubyte)[] first,
	const(ubyte)[] second,
	const(ubyte)[] third,
	ulong scalarA,
	ulong scalarB,
	ubyte[] output,
	ref ulong scalarOut,
	ref bool writesScalar,
) {
	switch (spec.kind) {
		case VectorOpKind.splat:
			doir.core.std.vector.evalSplat(spec.sourceDescriptor, scalarA, output);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.extractLane:
			writesScalar = true;
			scalarOut = doir.core.std.vector.evalExtractLane(spec.sourceDescriptor, first, scalarB);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.insertLane:
			doir.core.std.vector.evalInsertLane(spec.sourceDescriptor, first, scalarA, scalarB, output);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.shuffleBytes:
			doir.core.std.vector.evalShuffleBytes(first, second, output);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.laneBitmask:
			writesScalar = true;
			scalarOut = doir.core.std.vector.evalLaneBitmask(spec.sourceDescriptor, first);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.bitwise:
			doir.core.std.vector.evalBitwise(cast(doir.core.std.vector.VectorBitwiseOp) spec.subOperation, first, second, output);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.selectBits:
			doir.core.std.vector.evalSelectBits(first, second, third, output);
			return doir.core.primitives.Status.defined;
		case VectorOpKind.binary:
			return doir.core.std.vector.evalLaneBinary(cast(doir.core.std.vector.VectorBinaryOp) spec.subOperation, spec.sourceDescriptor, first, second, output);
		case VectorOpKind.fusedMultiplyAdd:
			return doir.core.std.vector.evalFusedMultiplyAdd(spec.sourceDescriptor, first, second, third, output);
		case VectorOpKind.squareRoot:
			return doir.core.std.vector.evalSquareRoot(spec.sourceDescriptor, first, output);
		case VectorOpKind.shift:
			return doir.core.std.vector.evalShift(cast(doir.core.std.vector.VectorShiftDirection) spec.subOperation, spec.sourceDescriptor, first, scalarA, output);
		case VectorOpKind.compare:
			return doir.core.std.vector.evalCompare(cast(doir.core.std.vector.VectorCompareOp) spec.subOperation, spec.sourceDescriptor, spec.targetDescriptor, first, second, output);
		case VectorOpKind.overflow:
			return doir.core.std.vector.evalOverflow(cast(doir.core.std.vector.VectorOverflowOp) spec.subOperation, spec.sourceDescriptor, spec.targetDescriptor, first, second, scalarA, output);
		case VectorOpKind.convertLanes:
			return doir.core.std.vector.evalConvertLanes(spec.sourceDescriptor, spec.targetDescriptor, first, output);
		case VectorOpKind.promoteLanes:
			return doir.core.std.vector.evalPromoteLanes(spec.sourceDescriptor, spec.targetDescriptor, first, output);
		case VectorOpKind.packLanes:
			return doir.core.std.vector.evalPackLanes(spec.sourceDescriptor, spec.targetDescriptor, first, second, output);
		default:
			return doir.core.primitives.Status.unsupported;
	}
}

private bool runVectorComputeOp(ref MizuRuntime runtime, ref const VectorSpec spec, mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment) @trusted {
	ubyte[doir.core.std.vector.maxVectorBytes] first = 0, second = 0, third = 0, output = 0;
	immutable srcBytes = cast(size_t) spec.sourceDescriptor.totalBytes;
	immutable dstBytes = spec.targetDescriptor.totalBytes != 0 ? cast(size_t) spec.targetDescriptor.totalBytes : srcBytes;
	copyVectorRegBytes(registers, vScratchA, first, srcBytes);
	copyVectorRegBytes(registers, vScratchB, second, srcBytes);
	copyVectorRegBytes(registers, vScratchC, third, srcBytes);
	ulong scalarOut;
	scalarOut = 0;
	bool writesScalar;
	writesScalar = false;
	immutable status = evaluateVectorSpec(spec, first[0 .. srcBytes], second[0 .. srcBytes], third[0 .. srcBytes], registers[scratchA], registers[scratchB], output[0 .. dstBytes], scalarOut, writesScalar);
	if (status != doir.core.primitives.Status.defined) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.undefinedOperation;
		runtime.failureMessage = status == doir.core.primitives.Status.undefined ? "undefined vector operation at runtime" : "unsupported vector operation at runtime";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.divisionByZero, runtime.failureMessage);
		return false;
	}
	if (writesScalar) {
		if (programCounter.out_ != mizu.opcode.Registers.zero)
			registers[programCounter.out_] = scalarOut;
	} else if (isVectorReg(programCounter.out_)) {
		storeVectorRegBytes(registers, programCounter.out_, output[], dstBytes);
	}
	return true;
}

private ulong readFieldBits(const(ubyte)* base, ulong bitOffset, ulong bitWidth) @trusted {
	if (bitWidth == 0 || bitWidth > 64) return 0;
	ulong value = 0;
	foreach (bit; 0 .. bitWidth) {
		immutable total = bitOffset + bit;
		immutable ubyte octet = base[cast(size_t) (total / 8)];
		if (((octet >> (total % 8)) & 1) != 0) value |= (1UL << bit);
	}
	return value;
}

private void writeFieldBits(ubyte* base, ulong bitOffset, ulong bitWidth, ulong value) @trusted {
	if (bitWidth == 0 || bitWidth > 64) return;
	foreach (bit; 0 .. bitWidth) {
		immutable total = bitOffset + bit;
		auto bytePtr = &base[cast(size_t) (total / 8)];
		immutable ubyte mask = cast(ubyte) (1u << (total % 8));
		if (((value >> bit) & 1) != 0) *bytePtr |= mask;
		else *bytePtr &= cast(ubyte) ~mask;
	}
}


// --- emitter state and low-level helpers -------------------------------------

private struct LabelTarget {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	size_t opcodeIndex = 0;
}

private struct BranchPatch {
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	size_t opcodeIndex = 0;
	bool conditional = false;
	bool toEpilogue = false;
}

private struct Emitter {
	doir.core.evaluation.Evaluation* evaluation = null;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	const(doir.core.regalloc.AllocationResult)* allocation = null;
	const(doir.core.regalloc.RegisterProfile)* profile = null;
	MizuRuntime* runtime = null;
	doir.core.regalloc.SlotResolver resolveSlot = null;
	void* slotContext = null;
	MizuFunction* output = null;
	fp.dynarray.DynamicArray!LabelTarget labels;
	fp.dynarray.DynamicArray!BranchPatch patches;
	mizu.opcode.Register[80] savedRegs;
	size_t savedCount = 0;
	uint saveBaseOffset = 0;
	uint sretSlotOffset = uint.max;
	uint vaRegSaveOffset = uint.max;
	uint vaCallBufOffset = uint.max;
	uint totalFrameBytes = 0;
	size_t epilogueIndex = 0;
	bool hasSret = false;
	bool hasVaRegSave = false;
}

private void freeEmitter(ref Emitter emitter) {
	fp.dynarray.free(emitter.labels);
	fp.dynarray.free(emitter.patches);
}

private bool abortCompile(ref MizuFunction output) {
	free(output);
	return false;
}

private bool refuse(ref Emitter emitter) {
	emitter.evaluation.refused = true;
	return false;
}

private bool failCompile(ref Emitter emitter, ecrs.registry.EntityId site, string message, string hint) {
	cast(void) doir.core.evaluation.report(*emitter.evaluation, site, diagnose.Kind.error, message, hint);
	return false;
}

private struct Destination {
	uint spillOffset = 0;
	mizu.opcode.Register register = mizu.opcode.Registers.zero;
	bool isSpilled = false;
}

private bool emit(ref Emitter emitter, mizu.opcode.Opcode opcode) {
	if (!fp.dynarray.pushBack(emitter.output.code, opcode)) return refuse(emitter);
	return true;
}

private bool emitLoadConst(ref Emitter emitter, mizu.opcode.Register target, ulong value) {
	if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.loadImmediate, target), cast(uint) value)))
		return false;
	immutable high = cast(uint) (value >> 32);
	if (high != 0)
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.loadUpperImmediate, target), high));
	return true;
}

private bool emitMove(ref Emitter emitter, mizu.opcode.Register target, mizu.opcode.Register source) {
	if (target == source || target == mizu.opcode.Registers.zero) return true;
	if (isVectorReg(target) && isVectorReg(source))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.bitwiseOr, target, source, source));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.convertToU64, target, source));
}

private bool usesFramePointer(ref const Emitter emitter) {
	return emitter.allocation.hasDynamicStack && !(emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null);
}

private bool emitFrameAddr(ref Emitter emitter, mizu.opcode.Register target, uint offset) {
	immutable instruction = usesFramePointer(emitter) ? &doirFrameAddress : &doirStackAddress;
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(instruction, target), offset));
}

private bool emitSpillLoadRaw(ref Emitter emitter, mizu.opcode.Register target, uint offset) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	if (isVectorReg(target))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.stackLoad, target, scratchC));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackLoadU64, target, scratchC));
}

private bool emitSpillStoreRaw(ref Emitter emitter, mizu.opcode.Register valueReg, uint offset) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	if (isVectorReg(valueReg))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.stackStore, mizu.opcode.Registers.zero, valueReg, scratchC));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackStoreU64, mizu.opcode.Registers.zero, valueReg, scratchC));
}

private bool emitSpillLoad(ref Emitter emitter, mizu.opcode.Register target, uint offset) {
	if (!usesFramePointer(emitter)) return emitSpillLoadRaw(emitter, target, offset);
	if (!emitLoadConst(emitter, scratchC, offset)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, framePointerReg, scratchC)))
		return false;
	if (isVectorReg(target))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerLoad, target, scratchC));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, target, scratchC));
}

private bool emitSpillStore(ref Emitter emitter, mizu.opcode.Register valueReg, uint offset) {
	if (!usesFramePointer(emitter)) return emitSpillStoreRaw(emitter, valueReg, offset);
	if (!emitLoadConst(emitter, scratchC, offset)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, framePointerReg, scratchC)))
		return false;
	if (isVectorReg(valueReg))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerStore, mizu.opcode.Registers.zero, valueReg, scratchC));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, valueReg, scratchC));
}

private bool isVectorEntity(ref Emitter emitter, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, entity);
	return declared !is null && doir.core.regalloc.registerClassOf(*emitter.evaluation, declared.type) == doir.core.regalloc.RegisterClass.vector;
}

private bool emitLoadVectorConst(ref Emitter emitter, mizu.opcode.Register target, ref const doir.core.components.semantics.Comptime constant) {
	ulong lowWord = 0, highWord = 0;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.vector && emitter.evaluation.strings !is null) {
		const raw = cast(const(ubyte)[]) doir.core.strings.text(*emitter.evaluation.strings, doir.core.strings.StringId(cast(uint) constant.bits));
		immutable lowLimit = raw.length < 8 ? raw.length : 8;
		foreach (i; 0 .. lowLimit)
			lowWord |= cast(ulong) raw[i] << (i * 8);
		immutable highLimit = raw.length < 16 ? raw.length : 16;
		foreach (i; 8 .. highLimit)
			highWord |= cast(ulong) raw[i] << ((i - 8) * 8);
	}
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))
		&& emitLoadConst(emitter, scratchA, lowWord)
		&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, target, scratchA, mizu.opcode.Registers.zero))
		&& emitLoadConst(emitter, scratchA, highWord)
		&& emitLoadConst(emitter, scratchB, 1)
		&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, target, scratchA, scratchB));
}

private ulong resolveImportedDataAddress(ref Emitter emitter, ecrs.registry.EntityId targetEntity, ulong byteOffset) @trusted {
	if (emitter.runtime.comptimeMode || emitter.evaluation.strings is null) return 0;
	auto store = emitter.evaluation.store;
	const imported = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*store, targetEntity);
	if (imported is null) return 0;
	const library = ecrs.context.findComponent!(doir.core.components.types.Library)(*store, imported.library);
	if (library is null) return 0;
	const(char)[] symName = null;
	if (const renamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*store, targetEntity))
		symName = doir.core.strings.text(*emitter.evaluation.strings, renamed.value);
	else if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, targetEntity))
		symName = doir.core.strings.text(*emitter.evaluation.strings, named.value);
	if (symName.length == 0) return 0;
	auto cSym = fp.string.clone(symName);
	if (cSym.isNull) return 0;
	scope(exit) fp.string.free(cSym.get);
	if (!fp.string.append(cSym.get, '\0')) return 0;
	foreach (pathId; fp.dynarray.slice(library.paths)) {
		const pathText = doir.core.strings.text(*emitter.evaluation.strings, pathId);
		auto handle = fp.io.library.loadShared(pathText);
		if (handle is null) continue;
		void* found = fp.io.library.lookup(fp.string.slice(cSym.get).ptr, handle);
		if (found !is null) {
			cast(void) fp.dynarray.pushBack(emitter.runtime.loadedLibraries, handle);
			return cast(ulong) cast(size_t) (cast(ubyte*) found + cast(size_t) byteOffset);
		}
		cast(void) fp.io.library.close(handle);
	}
	return 0;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
private ulong resolveStaticAddress(ref Emitter emitter, ecrs.registry.EntityId slotEntity, ulong byteOffset, size_t depth = 0) @trusted {
	if (depth >= doir.core.limits.maxNesting || slotEntity == ecrs.registry.invalidEntity) return 0;
	const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*emitter.evaluation.store, slotEntity);
	if (slot is null) {
		if (emitter.runtime.jitHost !is null && doir.core.evaluation.hasBody(*emitter.evaluation.store, slotEntity)) {
			immutable fnSlot = doir.core.jit.resolveFunctionSlot(emitter.runtime.jitHost, slotEntity);
			if (fnSlot == fp.pointer.notFound) return 0;
			if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
				immutable tagged = mizuComptimeFnTag | cast(ulong) (fnSlot + 1);
				cast(void) doir.core.std.memory.registerFunctionAddress(*emitter.runtime.comptimeMemory, slotEntity, tagged);
				return tagged;
			}
			return cast(ulong) (fnSlot + 1);
		}
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			immutable locality = doir.core.host_memory.isThreadLocalEntity(*emitter.evaluation, slotEntity)
				? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
			immutable anchor = doir.core.std.memory.registerSymbolicTarget(*emitter.runtime.comptimeMemory, slotEntity, locality);
			return anchor == 0 ? 0 : cast(ulong) (cast(long) anchor + cast(long) byteOffset);
		}
		return resolveImportedDataAddress(emitter, slotEntity, byteOffset);
	}
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
		return resolveComptimeStaticSlot(emitter, slotEntity, slot, byteOffset, depth);
	return resolveRuntimeStaticSlot(emitter, slotEntity, slot, byteOffset, depth);
}

private ulong resolveComptimeStaticSlot(ref Emitter emitter, ecrs.registry.EntityId slotEntity, const(doir.core.components.types.StaticSlot)* slot, ulong byteOffset, size_t depth) @trusted {
	auto mem = emitter.runtime.comptimeMemory;
	immutable alreadyRegistered = doir.core.std.memory.findStaticBytes(*mem, slotEntity).length != 0;
	immutable access = slot.role == doir.core.components.types.StaticRole.readOnly
		? doir.core.std.memory.AccessMode.readOnly : doir.core.std.memory.AccessMode.readWrite;
	immutable locality = slot.role == doir.core.components.types.StaticRole.threadLocal
		? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
	ubyte* base = doir.core.std.memory.registerStatic(*mem, slotEntity, fp.dynarray.slice(slot.bytes), cast(size_t) slot.sizeBytes, cast(size_t) slot.alignBytes, access, locality);
	if (base is null) return 0;
	foreach (ref reloc; fp.dynarray.slice(slot.relocations)) {
		immutable isFn = reloc.target != ecrs.registry.invalidEntity && doir.core.evaluation.hasBody(*emitter.evaluation.store, reloc.target);
		if (alreadyRegistered && !isFn) continue;
		immutable targetBase = resolveStaticAddress(emitter, reloc.target, 0, depth + 1);
		immutable entry = doir.core.std.memory.ComptimeRelocation(cast(size_t) reloc.offset, reloc.target, reloc.addend, cast(size_t) reloc.widthBytes);
		cast(void) doir.core.std.memory.seedStaticRelocation(*mem, slotEntity, entry, targetBase);
	}
	return cast(ulong) cast(size_t) (base + cast(ptrdiff_t) byteOffset);
}

private void patchMizuRuntimeReloc(ref Emitter emitter, ubyte* storage, size_t sizeBytes, ulong offset, ecrs.registry.EntityId target, long addend, ulong widthBytes, size_t depth) @trusted {
	if (offset > sizeBytes || sizeBytes - offset < widthBytes) return;
	immutable targetBase = resolveStaticAddress(emitter, target, 0, depth + 1);
	immutable patched = cast(ulong) (cast(long) targetBase + addend);
	foreach (i; 0 .. cast(size_t) widthBytes)
		storage[cast(size_t) offset + i] = cast(ubyte) ((patched >> (i * 8)) & 0xFF);
}

private ulong resolveRuntimeStaticSlot(ref Emitter emitter, ecrs.registry.EntityId slotEntity, const(doir.core.components.types.StaticSlot)* slot, ulong byteOffset, size_t depth) @trusted {
	foreach (ref existing; fp.dynarray.slice(emitter.runtime.staticBackings))
		if (existing.entity == slotEntity)
			return cast(ulong) cast(size_t) (existing.data + cast(ptrdiff_t) byteOffset);
	immutable sizeBytes = slot.sizeBytes == 0 ? 1 : cast(size_t) slot.sizeBytes;
	immutable alignBytes = slot.alignBytes == 0 ? 1 : cast(size_t) slot.alignBytes;
	ubyte* storage = doir.core.std.memory.runtimeAllocate(sizeBytes, alignBytes);
	if (storage is null) return 0;
	const comptimeBytes = slot.role != doir.core.components.types.StaticRole.readOnly
		? doir.core.std.memory.findStaticBytes(emitter.evaluation.comptimeMemory, slotEntity) : null;
	const slotBytes = fp.dynarray.slice(slot.bytes);
	const initial = slotBytes.length != 0 ? slotBytes : comptimeBytes;
	immutable copyBytes = initial.length < sizeBytes ? initial.length : sizeBytes;
	if (copyBytes > 0) fp.lifecycle.copy(storage[0 .. copyBytes], initial[0 .. copyBytes]);
	if (!fp.dynarray.pushBack(emitter.runtime.staticBackings, StaticBacking(slotEntity, storage, sizeBytes))) {
		doir.core.std.memory.runtimeFree(storage);
		return 0;
	}
	if (slot.role != doir.core.components.types.StaticRole.readOnly && comptimeBytes.length != 0) {
		foreach (ref reloc; doir.core.std.memory.findStaticRelocations(emitter.evaluation.comptimeMemory, slotEntity))
			patchMizuRuntimeReloc(emitter, storage, sizeBytes, reloc.offset, reloc.target, reloc.addend, reloc.widthBytes, depth);
	} else {
		foreach (ref reloc; fp.dynarray.slice(slot.relocations))
			patchMizuRuntimeReloc(emitter, storage, sizeBytes, reloc.offset, reloc.target, reloc.addend, reloc.widthBytes, depth);
	}
	return cast(ulong) cast(size_t) (storage + cast(ptrdiff_t) byteOffset);
}

private ulong comptimeBitsOf(ref Emitter emitter, ref const doir.core.components.semantics.Comptime constant) {
	if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) return cast(ulong) constant.entity;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.coreAttribute)
		return cast(ulong) constant.entity | ((constant.bits & 0xFFFF_FFFFUL) << 32);
	if (constant.kind == doir.core.components.semantics.ComptimeKind.bytes && emitter.runtime.comptimeMode)
		return doir.core.components.semantics.comptimeBytesTag | (constant.bits & 0xFFFF_FFFFUL);
	if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer)
		return resolveStaticAddress(emitter, constant.entity, constant.bits);
	return constant.bits;
}

private bool loadOperand(ref Emitter emitter, ecrs.registry.EntityId operand, mizu.opcode.Register targetReg) {
	auto store = emitter.evaluation.store;
	if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
			return emitMove(emitter, targetReg, cast(mizu.opcode.Register) phys.value);
		return emitSpillLoad(emitter, targetReg, phys.value);
	}
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) {
		if (isVectorReg(targetReg))
			return emitLoadVectorConst(emitter, targetReg, *constant);
		return emitLoadConst(emitter, targetReg, comptimeBitsOf(emitter, *constant));
	}
	if (isVectorReg(targetReg))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, targetReg, mizu.opcode.Registers.zero));
	return emitLoadConst(emitter, targetReg, 0);
}

private Destination destinationOf(ref Emitter emitter, ecrs.registry.EntityId statement) {
	const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*emitter.evaluation.store, statement, emitter.profile.targetIndex);
	if (phys is null) return Destination.init;
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
		return Destination(0, cast(mizu.opcode.Register) phys.value, false);
	immutable scratch = isVectorEntity(emitter, statement) ? vScratchA : scratchA;
	return Destination(phys.value, scratch, true);
}

private bool commitDestination(ref Emitter emitter, Destination destination) {
	if (!destination.isSpilled) return true;
	return emitSpillStore(emitter, destination.register, destination.spillOffset);
}


// --- prologue, epilogue, and parallel register moves -------------------------

private struct MizuVariadicCallInfo {
	bool isVariadic = false;
	size_t fixedCount = 0;
}

private MizuVariadicCallInfo variadicCallInfoOf(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return MizuVariadicCallInfo.init;
	immutable callee = doir.core.types.through(*store, call.callee);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (declared is null) return MizuVariadicCallInfo.init;
	ecrs.registry.EntityId functionType = doir.core.types.demandThrough(evaluation, declared.type);
	if (doir.core.lowering.isIndirectCall(lowered, statement)) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, functionType);
		if (pointer is null || pointer.kind != doir.core.components.types.PointerKind.functionPointer)
			return MizuVariadicCallInfo.init;
		functionType = doir.core.types.demandThrough(evaluation, pointer.pointee);
	}
	if (!doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType))
		return MizuVariadicCallInfo.init;
	return MizuVariadicCallInfo(true, doir.core.types.runtimeVariadicFixedCount(evaluation, functionType));
}

private uint mizuVariadicArgBytes(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (doir.core.regalloc.isFrameBackedValueType(evaluation, type)) {
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(evaluation, type);
		return byteSize == 0 ? 8 : cast(uint) fp.algorithms.alignUp(byteSize, 8);
	}
	return doir.core.regalloc.registerClassOf(evaluation, type) == doir.core.regalloc.RegisterClass.vector ? 16 : 8;
}

private uint maxVariadicCallBytes(ref Emitter emitter) {
	auto store = emitter.evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, emitter.lowered.root);
	if (block is null) return 0;
	uint maxBytes = 0;
	foreach (statement; fp.dynarray.slice(block.related)) {
		immutable info = variadicCallInfoOf(*emitter.evaluation, *emitter.lowered, statement);
		if (!info.isVariadic) continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null || fp.dynarray.size(inputs.related) <= info.fixedCount) continue;
		uint total = 0;
		foreach (operand; fp.dynarray.slice(inputs.related)[info.fixedCount .. $]) {
			const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operand);
			immutable opType = declared is null ? ecrs.registry.invalidEntity : declared.type;
			total += mizuVariadicArgBytes(*emitter.evaluation, opType);
		}
		if (total > maxBytes) maxBytes = total;
	}
	return maxBytes;
}

private void collectSavedRegs(ref Emitter emitter) {
	emitter.savedCount = 0;
	uint extraCursor = emitter.allocation.stackFrameBytes;
	if (emitter.lowered.source != emitter.evaluation.program
		&& doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, doir.core.regalloc.functionReturnTypeOf(*emitter.evaluation, emitter.lowered.source)) > 0) {
		emitter.hasSret = true;
		emitter.sretSlotOffset = extraCursor;
		extraCursor += 8;
	}
	if (emitter.lowered.isRuntimeVariadic) {
		emitter.hasVaRegSave = true;
		emitter.vaRegSaveOffset = extraCursor;
		extraCursor += 16;
	}
	immutable vaBufBytes = maxVariadicCallBytes(emitter);
	if (vaBufBytes > 0) {
		emitter.vaCallBufOffset = extraCursor;
		extraCursor += vaBufBytes;
	}
	emitter.saveBaseOffset = extraCursor;
	uint saveBytes = usesFramePointer(emitter) ? 16 : 8; // Saved `ra`, plus `framePointerReg` when dynamic stack is used.
	foreach (uint reg; 0 .. doir.core.regalloc.maxPhysicalRegs) {
		if (!doir.core.regalloc.hasMaskBit(emitter.allocation.usedCalleeSavedMask, reg)) continue;
		immutable mizuReg = cast(mizu.opcode.Register) reg;
		emitter.savedRegs[emitter.savedCount++] = mizuReg;
		saveBytes += isVectorReg(mizuReg) ? 16 : 8;
	}
	emitter.totalFrameBytes = emitter.saveBaseOffset + saveBytes;
}

private bool emitParallelRegMoves(ref Emitter emitter, mizu.opcode.Register[] sources, mizu.opcode.Register[] destinations, mizu.opcode.Register cycleScratch = scratchC) {
	bool[16] done = false;
	immutable count = sources.length;
	size_t remaining = 0;
	foreach (i; 0 .. count) {
		if (sources[i] == destinations[i]) done[i] = true;
		else ++remaining;
	}
	while (remaining > 0) {
		bool progressed = false;
		foreach (i; 0 .. count) {
			if (done[i]) continue;
			bool blocked = false;
			foreach (j; 0 .. count)
				if (!done[j] && j != i && sources[j] == destinations[i]) {
					blocked = true;
					break;
				}
			if (blocked) continue;
			if (!emitMove(emitter, destinations[i], sources[i])) return false;
			done[i] = true;
			--remaining;
			progressed = true;
		}
		if (progressed) continue;
		foreach (i; 0 .. count) {
			if (done[i]) continue;
			if (!emitMove(emitter, cycleScratch, sources[i])) return false;
			immutable broken = sources[i];
			foreach (j; 0 .. count)
				if (!done[j] && sources[j] == broken) sources[j] = cycleScratch;
			break;
		}
	}
	return true;
}

private bool emitComptimeMemCall(ref Emitter emitter, MemSpec spec, Destination target) {
	immutable specIndex = cast(uint) fp.dynarray.size(emitter.runtime.memSpecs);
	if (!fp.dynarray.pushBack(emitter.runtime.memSpecs, spec)) return refuse(emitter);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirComptimeMem, target.register), specIndex))
		&& commitDestination(emitter, target);
}

private ubyte alignLog2Of(uint alignment) {
	ubyte shift = 0;
	while ((1u << shift) < alignment && shift < 31) ++shift;
	return shift;
}

private bool emitPrologue(ref Emitter emitter) {
	if (emitter.allocation.stackFrameAlignment > 8) {
		immutable shift = alignLog2Of(emitter.allocation.stackFrameAlignment);
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirAlignFramePush, shift), emitter.totalFrameBytes)))
			return false;
	} else if (emitter.totalFrameBytes > 0) {
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.stackPushImmediate), emitter.totalFrameBytes)))
			return false;
	}
	uint cursor = emitter.saveBaseOffset;
	if (!emitSpillStoreRaw(emitter, mizu.opcode.Registers.ra, cursor)) return false;
	cursor += 8;
	if (usesFramePointer(emitter)) {
		if (!emitSpillStoreRaw(emitter, framePointerReg, cursor)) return false;
		cursor += 8;
	}
	foreach (i; 0 .. emitter.savedCount) {
		immutable reg = emitter.savedRegs[i];
		if (!emitSpillStoreRaw(emitter, reg, cursor)) return false;
		cursor += isVectorReg(reg) ? 16 : 8;
	}
	if (usesFramePointer(emitter)) {
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, framePointerReg), 0))) return false;
	}
	if (emitter.hasVaRegSave) {
		if (!emitSpillStore(emitter, mizu.opcode.Registers.t(13), emitter.vaRegSaveOffset)
			|| !emitSpillStore(emitter, mizu.opcode.Registers.t(14), emitter.vaRegSaveOffset + 8))
			return false;
	}
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
		if (!emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.enterFrame), Destination.init)) return false;
	}
	// Poll Mizu's deadline at function entry so pure recursive functions respect `IL-Steps`.
	if (emitter.runtime.comptimeMode) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.label))) return false;
	}
	return emitIncomingParameters(emitter);
}

private bool emitIncomingParameters(ref Emitter emitter) {
	auto store = emitter.evaluation.store;
	mizu.opcode.Register[16] scalarSources, scalarDests, vectorSources, vectorDests;
	size_t scalarMoveCount = 0, vectorMoveCount = 0, scalarSlot = 0, vectorSlot = 0;
	if (emitter.hasSret) {
		if (!emitSpillStore(emitter, mizu.opcode.Registers.a(0), emitter.sretSlotOffset))
			return false;
		scalarSlot = 1;
	}
	foreach (parameter; fp.dynarray.slice(emitter.lowered.parameters)) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, parameter, emitter.profile.targetIndex);
		if (declared !is null && doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type)) {
			immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
			if (byteSize == 0) continue;
			immutable slot = scalarSlot++;
			if (slot >= 16 || phys is null) continue;
			if (!emitMove(emitter, scratchA, mizu.opcode.Registers.a(slot))
				|| !emitCopyPtrToStack(emitter, phys.value, byteSize))
				return false;
			continue;
		}
		immutable isVec = isVectorEntity(emitter, parameter);
		if (isVec) {
			immutable slot = vectorSlot++;
			if (slot >= 8 || phys is null) continue;
			immutable incoming = mizu.opcode.Registers.v(slot);
			if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
				if (!emitSpillStore(emitter, incoming, phys.value)) return false;
			} else {
				vectorSources[vectorMoveCount] = incoming;
				vectorDests[vectorMoveCount++] = cast(mizu.opcode.Register) phys.value;
			}
			continue;
		}
		immutable slot = scalarSlot++;
		if (slot >= 16 || phys is null) continue;
		immutable incoming = mizu.opcode.Registers.a(slot);
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			if (!emitSpillStore(emitter, incoming, phys.value)) return false;
		} else {
			scalarSources[scalarMoveCount] = incoming;
			scalarDests[scalarMoveCount++] = cast(mizu.opcode.Register) phys.value;
		}
	}
	return emitParallelRegMoves(emitter, scalarSources[0 .. scalarMoveCount], scalarDests[0 .. scalarMoveCount], scratchC)
		&& emitParallelRegMoves(emitter, vectorSources[0 .. vectorMoveCount], vectorDests[0 .. vectorMoveCount], vScratchC);
}

private bool emitFrameRestore(ref Emitter emitter) {
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
		if (!emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.exitFrame), Destination.init)) return false;
	}
	if (usesFramePointer(emitter)) {
		if (!emit(emitter, mizu.opcode.Opcode(&doirRestoreFrameSp))) return false;
	}
	uint cursor = emitter.saveBaseOffset;
	if (!emitSpillLoadRaw(emitter, mizu.opcode.Registers.ra, cursor)) return false;
	cursor += 8;
	if (usesFramePointer(emitter)) {
		if (!emitSpillLoadRaw(emitter, framePointerReg, cursor)) return false;
		cursor += 8;
	}
	foreach (i; 0 .. emitter.savedCount) {
		immutable reg = emitter.savedRegs[i];
		if (!emitSpillLoadRaw(emitter, reg, cursor)) return false;
		cursor += isVectorReg(reg) ? 16 : 8;
	}
	if (emitter.allocation.stackFrameAlignment > 8) {
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirAlignFramePop), emitter.totalFrameBytes)))
			return false;
	} else if (emitter.totalFrameBytes > 0) {
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.stackPopImmediate), emitter.totalFrameBytes)))
			return false;
	}
	return true;
}

private bool emitEpilogue(ref Emitter emitter) {
	emitter.epilogueIndex = fp.dynarray.size(emitter.output.code);
	if (!emitFrameRestore(emitter)) return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpTo, mizu.opcode.Registers.zero, mizu.opcode.Registers.ra));
}


// --- statement emission ------------------------------------------------------

private bool tryEmitFastCompilerBuiltin(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] builtin, ref bool handled) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (builtin == "truncate_to_byte" && operands.length == 1) {
		handled = true;
		immutable target = destinationOf(emitter, statement);
		return loadOperand(emitter, operands[0], scratchA)
			&& emitLoadConst(emitter, scratchB, 0xFF)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	if (builtin == "shift_right" && operands.length == 2) {
		handled = true;
		immutable target = destinationOf(emitter, statement);
		return loadOperand(emitter, operands[0], scratchA)
			&& loadOperand(emitter, operands[1], scratchB)
			&& emitLoadConst(emitter, scratchC, 64)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfLess, scratchC, scratchB, scratchC))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.subtract, scratchC, mizu.opcode.Registers.zero, scratchC))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.shiftRightLogical, target.register, scratchA, scratchB))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, target.register, scratchC))
			&& commitDestination(emitter, target);
	}
	if (builtin == "handle_equal" && operands.length == 2
		&& !isVectorEntity(emitter, operands[0]) && !isVectorEntity(emitter, operands[1])) {
		handled = true;
		immutable target = destinationOf(emitter, statement);
		return loadOperand(emitter, operands[0], scratchA)
			&& loadOperand(emitter, operands[1], scratchB)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfEqual, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	return true;
}

private bool tryEmitControlFlow(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin, ref bool handled) {
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register" || builtin == "assembler.clobber_registers") {
		handled = true;
		return true;
	}
	if (path == "return" || builtin == "return") {
		handled = true;
		return emitReturn(emitter, statement);
	}
	if (builtin.length != 0) {
		immutable fastOk = tryEmitFastCompilerBuiltin(emitter, statement, builtin, handled);
		if (handled) return fastOk;
	}
	if (builtin.length != 0 && emitter.runtime.statementCallback !is null) {
		handled = true;
		return emitStatementHookCall(emitter, statement, builtin);
	}
	if (path == "place_label") {
		handled = true;
		return emitPlaceLabel(emitter, statement);
	}
	if (path == "jump_to" || path == "jump_to_if") {
		handled = true;
		return emitJump(emitter, statement, path == "jump_to_if");
	}
	if (path == "jump_table") {
		handled = true;
		return emitJumpTable(emitter, statement);
	}
	if (path == "halt") {
		handled = true;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.halt));
	}
	if (path == "unreachable") {
		handled = true;
		if (emitter.runtime.comptimeMode) {
			if (!emitLoadConst(emitter, scratchA, 0)) return false;
			PrimitiveSpec spec;
			spec.kind = PrimitiveKind.assumeCheck;
			return emitPrimitiveCall(emitter, spec, Destination.init);
		}
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.halt));
	}
	if (path == "assume") {
		handled = true;
		if (!emitter.runtime.comptimeMode) return true;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
		if (inputs is null || fp.dynarray.size(inputs.related) < 1) return true;
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.assumeCheck;
		return emitPrimitiveCall(emitter, spec, Destination.init);
	}
	if (path == "prefetch") {
		handled = true;
		return true;
	}
	return true;
}

private bool emitStatement(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (callComp is null) return true;
	immutable callee = doir.core.types.through(*store, callComp.callee);
	char[256] buffer;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(*emitter.evaluation, callee, buffer);
	const builtin = doir.core.profile.builtinPath(*emitter.evaluation, callee, builtinBuf);
	if (doir.core.lowering.isIndirectCall(*emitter.lowered, statement))
		return emitIndirectCall(emitter, statement, callee);
	bool handledFlow;
	handledFlow = false;
	immutable flowOk = tryEmitControlFlow(emitter, statement, path, builtin, handledFlow);
	if (handledFlow) return flowOk;
	if (path == "comptime_to_runtime") return emitComptimeToRuntime(emitter, statement);
	if (path == "copy" || path == "reinterpret_bits" || path == "expect") return emitCopyOrReinterpret(emitter, statement, path != "reinterpret_bits");
	if (fp.string.startsWith(path, "stack.")) return emitStackOp(emitter, statement, path);
	if (fp.string.startsWith(path, "memory.")) return emitMemoryOp(emitter, statement, path);
	if (fp.string.startsWith(path, "pointers.") || path == "types.field_pointer") return emitPointerOp(emitter, statement, path);
	if (fp.string.startsWith(path, "atomics.")) return emitAtomicOp(emitter, statement, path["atomics.".length .. $]);
	if (path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert" || path == "would_overflow.truncate")
		return emitConversionOp(emitter, statement, path);
	if (path == "square_root" || path == "is_infinite" || path == "is_not_a_number")
		return emitFloatQueryOp(emitter, statement, path);
	if (fp.string.startsWith(path, "would_overflow.")) return emitOverflowOp(emitter, statement, path);
	if (fp.string.startsWith(path, "vector.")) return emitVectorOp(emitter, statement, path["vector.".length .. $]);
	if (fp.string.startsWith(path, "variadic.")) return emitVariadicOp(emitter, statement, path["variadic.".length .. $]);
	if (!doir.core.regalloc.operationOf(path).isNull) return emitNumericOp(emitter, statement, path);
	bool handledExtra;
	handledExtra = false;
	immutable extraOk = tryEmitExtraNumericOp(emitter, statement, path, handledExtra);
	if (handledExtra) return extraOk;
	return emitCallOrHook(emitter, statement, callee, path);
}

private bool emitCallOrHook(ref Emitter emitter, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, const(char)[] path) {
	if (fp.string.startsWith(path, "os.")) return emitOsCall(emitter, statement, path);
	if (emitter.runtime.statementCallback !is null && ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*emitter.evaluation.store, callee))
		return emitStatementHookCall(emitter, statement, "bind_query");
	if (path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null) {
		if (emitter.runtime.statementCallback !is null)
			return emitStatementHookCall(emitter, statement, path);
		return emitHostHookCall(emitter, statement, path);
	}
	if (path.length == 0 && emitter.runtime.jitHost !is null) {
		if (const ext = doir.core.jit.resolveExternalForCallee(emitter.runtime.jitHost, callee))
			return emitExternalCall(emitter, statement, callee, *ext);
	}
	return emitDirectCall(emitter, statement);
}

private bool emitPlaceLabel(ref Emitter emitter, ecrs.registry.EntityId statement) {
	immutable position = fp.dynarray.size(emitter.output.code);
	if (!fp.dynarray.pushBack(emitter.labels, LabelTarget(statement, position))) return refuse(emitter);
	// Emitting `label` allows Mizu's deadline counter to bound infinite loops.
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.label));
}

private bool emitJump(ref Emitter emitter, ecrs.registry.EntityId statement, bool conditional) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < (conditional ? 2 : 1))
		return failCompile(emitter, statement, "Mizu: malformed jump instruction", "verify lowering emitted a label target");
	if (conditional) {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	}
	immutable targetArg = inputs.related[conditional ? 1 : 0];
	ecrs.registry.EntityId targetLabel = targetArg;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, targetArg))
		if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) targetLabel = constant.entity;
	immutable patchIndex = fp.dynarray.size(emitter.output.code);
	if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(targetLabel, patchIndex, conditional, false))) return refuse(emitter);
	if (conditional)
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.branchRelativeImmediate, mizu.opcode.Registers.zero, scratchA));
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero));
}

private ecrs.registry.EntityId unwrapJumpLabel(ref const ecrs.context.Context store, ecrs.registry.EntityId operand) {
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, operand))
		if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) return constant.entity;
	return operand;
}

private bool emitJumpTable(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 2)
		return failCompile(emitter, statement, "Mizu: malformed `std.jump_table` instruction", "pass index and default target label");
	const operands = fp.dynarray.slice(inputs.related);
	immutable defaultLabel = unwrapJumpLabel(*store, operands[1]);
	const targetArgs = operands[2 .. $];
	immutable caseCount = targetArgs.length;
	if (caseCount == 0) {
		immutable patchIndex = fp.dynarray.size(emitter.output.code);
		if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(defaultLabel, patchIndex, false, false))) return refuse(emitter);
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero));
	}
	if (!loadOperand(emitter, operands[0], scratchA)) return false;
	if (!emitLoadConst(emitter, scratchB, cast(ulong) caseCount)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfGreaterEqual, scratchC, scratchA, scratchB))) return false;
	immutable defPatch = fp.dynarray.size(emitter.output.code);
	if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(defaultLabel, defPatch, true, false))) return refuse(emitter);
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.branchRelativeImmediate, mizu.opcode.Registers.zero, scratchC))) return false;
	if (!emitLoadConst(emitter, scratchB, 1UL)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, scratchA, scratchB))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelative, mizu.opcode.Registers.zero, scratchC))) return false;
	foreach (targetArg; operands[2 .. $]) {
		immutable targetLabel = unwrapJumpLabel(*store, targetArg);
		immutable entryPatch = fp.dynarray.size(emitter.output.code);
		if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(targetLabel, entryPatch, false, false))) return refuse(emitter);
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero))) return false;
	}
	return true;
}

private bool emitReturn(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (emitter.hasSret && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		immutable valEntity = inputs.related[0];
		const valType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, valEntity);
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, valEntity, emitter.profile.targetIndex);
		immutable byteSize = valType is null ? 0u : doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, valType.type);
		if (byteSize > 0 && srcPhys !is null) {
			if (!emitSpillLoad(emitter, scratchA, emitter.sretSlotOffset)
				|| !emitCopyStackToPtr(emitter, srcPhys.value, byteSize))
				return false;
		}
		if (!emitSpillLoad(emitter, mizu.opcode.Registers.a(0), emitter.sretSlotOffset)) return false;
	} else if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		immutable retReg = isVectorEntity(emitter, inputs.related[0]) ? mizu.opcode.Registers.v(0) : mizu.opcode.Registers.a(0);
		if (!loadOperand(emitter, inputs.related[0], retReg)) return false;
	} else {
		if (!emitLoadConst(emitter, mizu.opcode.Registers.a(0), 0)) return false;
	}
	immutable patchIndex = fp.dynarray.size(emitter.output.code);
	if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(ecrs.registry.invalidEntity, patchIndex, false, true))) return refuse(emitter);
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero));
}

private bool emitComptimeToRuntime(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
		if (constant !is null && doir.core.components.semantics.isWideNumberKind(constant.kind)) {
			const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
			if (dstPhys is null) return true;
			ubyte[16] rawBytes = 0;
			if (emitter.evaluation.strings !is null)
				cast(void) doir.core.wide_numbers.readWideBytes(*emitter.evaluation.strings, constant.bits, rawBytes);
			immutable pair = doir.core.wide_numbers.u128FromBytes(rawBytes);
			return emitLoadConst(emitter, scratchA, pair.low)
				&& emitSpillStore(emitter, scratchA, dstPhys.value)
				&& emitLoadConst(emitter, scratchA, pair.high)
				&& emitSpillStore(emitter, scratchA, dstPhys.value + 8);
		}
	}
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
		if (constant !is null && isVectorReg(target.register))
			return emitLoadVectorConst(emitter, target.register, *constant) && commitDestination(emitter, target);
		if (constant !is null)
			return emitLoadConst(emitter, target.register, comptimeBitsOf(emitter, *constant)) && commitDestination(emitter, target);
	}
	if (isVectorReg(target.register))
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, target.register, mizu.opcode.Registers.zero))
			&& commitDestination(emitter, target);
	return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
}

private bool emitCopyOrReinterpret(ref Emitter emitter, ecrs.registry.EntityId statement, bool) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return false;
	immutable source = inputs.related[0];
	const dstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	const srcType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, source);
	immutable dstFrame = dstType !is null && doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, dstType.type);
	immutable srcFrame = srcType !is null && doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, srcType.type);
	if (dstFrame && srcFrame) {
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, dstType.type);
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, source, emitter.profile.targetIndex);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (byteSize == 0 || srcPhys is null || dstPhys is null || srcPhys.value == dstPhys.value) return true;
		return emitCopyStackToStack(emitter, dstPhys.value, srcPhys.value, byteSize);
	}
	if (dstFrame && isVectorEntity(emitter, source)) {
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (dstPhys is null) return true;
		return loadOperand(emitter, source, vScratchA) && emitSpillStore(emitter, vScratchA, dstPhys.value);
	}
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	if (srcFrame && isVectorReg(target.register)) {
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, source, emitter.profile.targetIndex);
		if (srcPhys is null) return true;
		return emitSpillLoad(emitter, target.register, srcPhys.value) && commitDestination(emitter, target);
	}
	immutable srcVec = isVectorEntity(emitter, source);
	immutable dstVec = isVectorReg(target.register);
	if (srcVec == dstVec)
		return loadOperand(emitter, source, target.register) && commitDestination(emitter, target);
	if (!srcVec && dstVec) {
		return loadOperand(emitter, source, scratchA)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, target.register, mizu.opcode.Registers.zero))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, target.register, scratchA, mizu.opcode.Registers.zero))
			&& commitDestination(emitter, target);
	}
	return loadOperand(emitter, source, vScratchA)
		&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))
		&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.extractLane, target.register, vScratchA, mizu.opcode.Registers.zero))
		&& commitDestination(emitter, target);
}


// --- stack and pointer emission ----------------------------------------------

private enum VectorMemoryDispatch : ubyte {
	notVector,
	done,
	failed,
}

private VectorMemoryDispatch tryEmitVectorStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	immutable comptimeMem = emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null;
	if (path == "stack.load" && operands.length >= 1 && describeEntityVector(emitter, statement, descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimeStackLoad), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.stackLoad, target.register, scratchA)) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.stackLoadBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if (path == "stack.store" && operands.length >= 2 && describeEntityVector(emitter, operands[0], descriptor)) {
		if (!loadOperand(emitter, operands[0], vScratchA) || !loadOperand(emitter, operands[1], scratchA)) return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimeStackStore), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.stackStore, mizu.opcode.Registers.zero, vScratchA, scratchA))
				&& emitMove(emitter, target.register, vScratchA) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.stackStoreBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	return VectorMemoryDispatch.notVector;
}

private VectorMemoryDispatch tryEmitVectorPointerOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	immutable comptimeMem = emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null;
	if ((path == "pointers.load" || path == "pointers.load_volatile") && operands.length >= 1 && describeEntityVector(emitter, statement, descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimePointerLoad), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerLoad, target.register, scratchA)) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.pointerLoadBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if ((path == "pointers.store" || path == "pointers.store_volatile") && operands.length >= 2 && describeEntityVector(emitter, operands[1], descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA) || !loadOperand(emitter, operands[1], vScratchA)) return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimePointerStore), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerStore, mizu.opcode.Registers.zero, vScratchA, scratchA))
				&& emitMove(emitter, target.register, vScratchA) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.pointerStoreBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	return VectorMemoryDispatch.notVector;
}

private VectorMemoryDispatch tryEmitFrameStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, bool comptimeMem) {
	auto store = emitter.evaluation.store;
	if (path == "stack.load" && operands.length >= 1) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (byteSize == 0 || dstPhys is null) return VectorMemoryDispatch.done;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimeStackLoad;
			spec.dstOffset = dstPhys.value;
			spec.byteSize = byteSize;
			spec.writesFrame = true;
			return emitWideSpecCall(emitter, spec, Destination.init) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		}
		immutable ok = emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, scratchB), 0))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchB, scratchA))
			&& emitCopyPtrToStack(emitter, dstPhys.value, byteSize);
		return ok ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if (path == "stack.store" && operands.length >= 2) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operands[0]);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		if (!loadOperand(emitter, operands[1], scratchA)) return VectorMemoryDispatch.failed;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operands[0], emitter.profile.targetIndex);
		if (byteSize == 0 || srcPhys is null) return VectorMemoryDispatch.done;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimeStackStore;
			spec.leftOffset = srcPhys.value;
			spec.byteSize = byteSize;
			if (!emitWideSpecCall(emitter, spec, Destination.init)) return VectorMemoryDispatch.failed;
		} else if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, scratchB), 0))
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchB, scratchA))
			|| !emitCopyStackToPtr(emitter, srcPhys.value, byteSize)) {
			return VectorMemoryDispatch.failed;
		}
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (dstPhys !is null && dstPhys.value != srcPhys.value && !emitCopyStackToStack(emitter, dstPhys.value, srcPhys.value, byteSize))
			return VectorMemoryDispatch.failed;
		return VectorMemoryDispatch.done;
	}
	return VectorMemoryDispatch.notVector;
}

private bool emitComptimeStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, Destination target) {
	if (path == "stack.allocate") {
		uint sizeBytes = 8, alignBytes = 8;
		bool found = false;
		foreach (ref slot; fp.dynarray.slice(emitter.allocation.stackAllocations))
			if (slot.statement == statement) {
				sizeBytes = slot.sizeBytes;
				alignBytes = slot.alignBytes;
				found = true;
				break;
			}
		if (!found) return failCompile(emitter, statement, "Mizu: missing stack slot for stack.allocate", "run register allocation before Mizu emission");
		return emitComptimeMemCall(emitter, MemSpec(sizeBytes, alignBytes, MemOpKind.stackAlloc), target);
	}
	if (path == "stack.top")
		return emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.stackTop), target);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable vecDispatched = tryEmitVectorStackOp(emitter, statement, path, operands, target);
	if (vecDispatched != VectorMemoryDispatch.notVector) return vecDispatched == VectorMemoryDispatch.done;
	immutable frameDispatched = tryEmitFrameStackOp(emitter, statement, path, operands, true);
	if (frameDispatched != VectorMemoryDispatch.notVector) return frameDispatched == VectorMemoryDispatch.done;
	if (path == "stack.load" && operands.length >= 1)
		return emitComptimeScalarStackOp(emitter, statement, operands[0], ecrs.registry.invalidEntity, MemOpKind.stackLoad, target);
	if (path == "stack.store" && operands.length >= 2)
		return emitComptimeScalarStackOp(emitter, operands[0], operands[0], operands[1], MemOpKind.stackStore, target);
	if (path == "stack.push" && operands.length >= 1) {
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		if (operands.length >= 2) {
			if (!loadOperand(emitter, operands[1], scratchB)) return false;
		} else if (!emitLoadConst(emitter, scratchB, 8)) return false;
		return emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.stackPush), target);
	}
	if (path == "stack.restore" && operands.length >= 1) {
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		return emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.stackRestore), Destination.init);
	}
	return failCompile(emitter, statement, "Mizu: unsupported stack operation", "use stack.allocate, top, load, store, push, or restore");
}

private bool emitComptimeScalarStackOp(ref Emitter emitter, ecrs.registry.EntityId typedEntity, ecrs.registry.EntityId firstOperand, ecrs.registry.EntityId secondOperand, MemOpKind kind, Destination target) {
	if (!loadOperand(emitter, firstOperand, scratchA)) return false;
	if (secondOperand != ecrs.registry.invalidEntity && !loadOperand(emitter, secondOperand, scratchB)) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, typedEntity);
	immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
	if (width == 0) return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
	immutable isBoolLoad = kind == MemOpKind.stackLoad && width == 1;
	return emitComptimeMemCall(emitter, MemSpec(isBoolLoad ? 1 : 0, (width + 7) / 8, kind), target);
}

private bool emitRuntimeStackPushRestore(ref Emitter emitter, const(char)[] path, const(ecrs.registry.EntityId)[] operands, Destination target) {
	if (!loadOperand(emitter, operands[0], scratchA)) return false;
	if (path == "stack.push") {
		if (operands.length >= 2) {
			if (!loadOperand(emitter, operands[1], scratchB)) return false;
		} else if (!emitLoadConst(emitter, scratchB, 8)) return false;
		return emit(emitter, mizu.opcode.Opcode(&doirDynamicStackPush, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	return emit(emitter, mizu.opcode.Opcode(&doirDynamicStackRestore, mizu.opcode.Registers.zero, scratchA));
}

private bool emitStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
		return emitComptimeStackOp(emitter, statement, path, target);
	if (path == "stack.allocate") {
		immutable offset = doir.core.regalloc.stackOffsetOf(*emitter.allocation, statement);
		if (offset == uint.max) return failCompile(emitter, statement, "Mizu: missing stack slot for stack.allocate", "run register allocation before Mizu emission");
		return emitFrameAddr(emitter, target.register, offset)
			&& commitDestination(emitter, target);
	}
	if (path == "stack.top")
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, target.register), 0))
			&& commitDestination(emitter, target);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable vecDispatched = tryEmitVectorStackOp(emitter, statement, path, operands, target);
	if (vecDispatched != VectorMemoryDispatch.notVector) return vecDispatched == VectorMemoryDispatch.done;
	immutable frameDispatched = tryEmitFrameStackOp(emitter, statement, path, operands, false);
	if (frameDispatched != VectorMemoryDispatch.notVector) return frameDispatched == VectorMemoryDispatch.done;
	if (path == "stack.load" && operands.length >= 1) {
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		if (width == 0) return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
		return emit(emitter, mizu.opcode.Opcode(stackLoadInstruction(width), target.register, scratchA)) && commitDestination(emitter, target);
	}
	if (path == "stack.store" && operands.length >= 2) {
		if (!loadOperand(emitter, operands[0], scratchA) || !loadOperand(emitter, operands[1], scratchB)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, operands[0]);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		if (width == 0) return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
		return emit(emitter, mizu.opcode.Opcode(stackStoreInstruction(width), target.register, scratchA, scratchB)) && commitDestination(emitter, target);
	}
	if ((path == "stack.push" || path == "stack.restore") && operands.length >= 1)
		return emitRuntimeStackPushRestore(emitter, path, operands, target);
	return failCompile(emitter, statement, "Mizu: unsupported stack operation", "use stack.allocate, top, load, store, push, or restore");
}

private VectorMemoryDispatch tryEmitAggregatePointerOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	auto store = emitter.evaluation.store;
	immutable comptimeMem = emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null;
	if ((path == "pointers.load" || path == "pointers.load_volatile") && operands.length >= 1) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (byteSize == 0 || dstPhys is null) return VectorMemoryDispatch.done;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimePtrLoad;
			spec.dstOffset = dstPhys.value;
			spec.byteSize = byteSize;
			spec.writesFrame = true;
			return emitWideSpecCall(emitter, spec, Destination.init) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		}
		return emitCopyPtrToStack(emitter, dstPhys.value, byteSize) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if ((path == "pointers.store" || path == "pointers.store_volatile") && operands.length >= 2) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operands[1]);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operands[1], emitter.profile.targetIndex);
		if (byteSize == 0 || srcPhys is null) return VectorMemoryDispatch.done;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimePtrStore;
			spec.leftOffset = srcPhys.value;
			spec.byteSize = byteSize;
			if (!emitWideSpecCall(emitter, spec, Destination.init)) return VectorMemoryDispatch.failed;
		} else if (!emitCopyStackToPtr(emitter, srcPhys.value, byteSize)) {
			return VectorMemoryDispatch.failed;
		}
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (dstPhys !is null && dstPhys.value != srcPhys.value && !emitCopyStackToStack(emitter, dstPhys.value, srcPhys.value, byteSize))
			return VectorMemoryDispatch.failed;
		return VectorMemoryDispatch.done;
	}
	return VectorMemoryDispatch.notVector;
}

private bool emitPointerOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (path == "pointers.null")
		return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
	if (operands.length >= 1) {
		const ptrConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operands[0]);
		if (ptrConst !is null && ptrConst.kind == doir.core.components.semantics.ComptimeKind.bytes)
			return failCompile(emitter, statement, "MEM-String: comptime byte string handle cannot be dereferenced as a raw pointer", "allocate in static storage before taking a pointer");
	}
	if (path == "pointers.is_null" && operands.length >= 1) {
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfEqual, target.register, scratchA, mizu.opcode.Registers.zero))
			&& commitDestination(emitter, target);
	}
	immutable vecDispatched = tryEmitVectorPointerOp(emitter, statement, path, operands, target);
	if (vecDispatched != VectorMemoryDispatch.notVector) return vecDispatched == VectorMemoryDispatch.done;
	immutable aggDispatched = tryEmitAggregatePointerOp(emitter, statement, path, operands);
	if (aggDispatched != VectorMemoryDispatch.notVector) return aggDispatched == VectorMemoryDispatch.done;
	if ((path == "pointers.load" || path == "pointers.load_volatile") && operands.length >= 1)
		return emitScalarPointerLoad(emitter, statement, operands[0], target);
	if ((path == "pointers.store" || path == "pointers.store_volatile") && operands.length >= 2)
		return emitScalarPointerStore(emitter, operands[0], operands[1], target);
	return emitPointerArithmeticOrField(emitter, statement, path, target);
}

private bool emitScalarPointerLoad(ref Emitter emitter, ecrs.registry.EntityId statement, ecrs.registry.EntityId ptrOperand, Destination target) {
	if (!loadOperand(emitter, ptrOperand, scratchA)) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
	immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
	if (width == 0) return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
		return emitComptimeMemCall(emitter, MemSpec(width == 1 ? 1 : 0, (width + 7) / 8, MemOpKind.ptrLoad), target);
	if (!emit(emitter, mizu.opcode.Opcode(pointerLoadInstruction(width), target.register, scratchA))) return false;
	if (width == 1) {
		if (!emitLoadConst(emitter, scratchB, 1) || !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, target.register, scratchB)))
			return false;
	}
	return commitDestination(emitter, target);
}

private bool emitScalarPointerStore(ref Emitter emitter, ecrs.registry.EntityId ptrOperand, ecrs.registry.EntityId valueOperand, Destination target) {
	if (!loadOperand(emitter, ptrOperand, scratchA) || !loadOperand(emitter, valueOperand, scratchB)) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, valueOperand);
	immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
	if (width == 0) return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
		return emitComptimeMemCall(emitter, MemSpec(0, (width + 7) / 8, MemOpKind.ptrStore), target);
	return emit(emitter, mizu.opcode.Opcode(pointerStoreInstruction(width), target.register, scratchB, scratchA))
		&& commitDestination(emitter, target);
}

private bool emitPointerArithmeticOrField(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, Destination target) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 2)
		return failCompile(emitter, statement, "Mizu: pointer operation missing arguments", "pass pointer and index or offset");
	if (path == "pointers.offset") {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[1], scratchB)) return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	if (path == "pointers.difference") {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[1], scratchB)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
			return emitComptimeMemCall(emitter, MemSpec(0, 0, MemOpKind.ptrDiff), target);
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.subtract, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	if (path == "pointers.element_pointer") {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[1], scratchB)) return false;
		const ptrType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
		immutable strideBytes = ptrType is null ? 1 : doir.core.regalloc.pointeeStrideBytes(*emitter.evaluation, ptrType.type);
		return emitLoadConst(emitter, scratchC, strideBytes)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.multiply, scratchB, scratchB, scratchC))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	return emitFieldOp(emitter, statement, path, target);
}

private mizu.opcode.Instruction atomicPointerInstruction(const(char)[] operation, ulong width) {
	if (operation == "load") return width <= 8 ? &mizu.instructions.atomic.atomicLoad8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicLoad16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicLoad32Pointer : &mizu.instructions.atomic.atomicLoadPointer;
	if (operation == "store") return width <= 8 ? &mizu.instructions.atomic.atomicStore8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicStore16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicStore32Pointer : &mizu.instructions.atomic.atomicStorePointer;
	if (operation == "exchange") return width <= 8 ? &mizu.instructions.atomic.atomicExchange8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicExchange16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicExchange32Pointer : &mizu.instructions.atomic.atomicExchangePointer;
	if (operation == "compare_exchange") return width <= 8 ? &mizu.instructions.atomic.atomicCompareExchange8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicCompareExchange16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicCompareExchange32Pointer : &mizu.instructions.atomic.atomicCompareExchangePointer;
	if (operation == "fetch_add") return width <= 8 ? &mizu.instructions.atomic.atomicFetchAdd8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicFetchAdd16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicFetchAdd32Pointer : &mizu.instructions.atomic.atomicFetchAddPointer;
	if (operation == "fetch_subtract") return width <= 8 ? &mizu.instructions.atomic.atomicFetchSubtract8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicFetchSubtract16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicFetchSubtract32Pointer : &mizu.instructions.atomic.atomicFetchSubtractPointer;
	if (operation == "fetch_and") return width <= 8 ? &mizu.instructions.atomic.atomicFetchAnd8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicFetchAnd16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicFetchAnd32Pointer : &mizu.instructions.atomic.atomicFetchAndPointer;
	if (operation == "fetch_or") return width <= 8 ? &mizu.instructions.atomic.atomicFetchOr8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicFetchOr16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicFetchOr32Pointer : &mizu.instructions.atomic.atomicFetchOrPointer;
	if (operation == "fetch_xor") return width <= 8 ? &mizu.instructions.atomic.atomicFetchXor8Pointer : width <= 16 ? &mizu.instructions.atomic.atomicFetchXor16Pointer : width <= 32 ? &mizu.instructions.atomic.atomicFetchXor32Pointer : &mizu.instructions.atomic.atomicFetchXorPointer;
	return null;
}

private bool emitAtomicCas(ref Emitter emitter, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands, Destination target) {
	if (operands.length < 3) return failCompile(emitter, statement, "Mizu: malformed atomic compare_exchange", "pass pointer, expected pointer, and desired value");
	auto store = emitter.evaluation.store;
	const valType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operands[2]);
	immutable width = valType is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, valType.type).width;
	immutable casOp = atomicPointerInstruction("compare_exchange", width);
	if (!loadOperand(emitter, operands[1], scratchB)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(pointerLoadInstruction(width), scratchC, scratchB))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, vScratchA, scratchC, mizu.opcode.Registers.zero))) return false;
	if (!loadOperand(emitter, operands[0], scratchA) || !loadOperand(emitter, operands[2], scratchB)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(casOp, scratchC, scratchA, scratchB))) return false;
	if (!loadOperand(emitter, operands[1], scratchA)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(pointerStoreInstruction(width), mizu.opcode.Registers.zero, scratchC, scratchA))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.extractLane, scratchB, vScratchA, mizu.opcode.Registers.zero))) return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfEqual, target.register, scratchC, scratchB))
		&& commitDestination(emitter, target);
}

private bool emitAtomicCas128(ref Emitter emitter, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands, Destination target) {
	if (operands.length < 4) return failCompile(emitter, statement, "Mizu: malformed atomic compare_exchange_128", "pass pointer, expected pointer, desired_lo, and desired_hi");
	if (!loadOperand(emitter, operands[1], scratchB)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerLoad, vScratchA, scratchB))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.bitwiseOr, vScratchC, vScratchA, vScratchA))) return false;
	if (!loadOperand(emitter, operands[2], scratchA)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, mizu.opcode.VectorElementWidth.bits64))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, vScratchB, scratchA, mizu.opcode.Registers.zero))) return false;
	if (!loadOperand(emitter, operands[3], scratchA)) return false;
	if (!emitLoadConst(emitter, scratchC, 1)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, vScratchB, scratchA, scratchC))) return false;
	if (!loadOperand(emitter, operands[0], scratchA)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.atomic.atomicCompareExchange128Pointer, vScratchA, scratchA, vScratchB))) return false;
	if (!loadOperand(emitter, operands[1], scratchB)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerStore, mizu.opcode.Registers.zero, vScratchA, scratchB))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setIfEqual, vScratchA, vScratchA, vScratchC))) return false;
	if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.laneBitmask, scratchA, vScratchA))) return false;
	if (!emitLoadConst(emitter, scratchB, 0xFFFF)) return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfEqual, target.register, scratchA, scratchB))
		&& commitDestination(emitter, target);
}

private bool emitNormalizeNumber(ref Emitter emitter, mizu.opcode.Register reg, doir.core.primitives.Number number) {
	if (number.width == 0 || number.width >= 64) return true;
	immutable shift = 64 - number.width;
	immutable rightOp = number.signed ? &mizu.instructions.core.shiftRightArithmetic : &mizu.instructions.core.shiftRightLogical;
	return emitLoadConst(emitter, scratchC, shift)
		&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.shiftLeft, reg, reg, scratchC))
		&& emit(emitter, mizu.opcode.Opcode(rightOp, reg, reg, scratchC));
}

private bool emitAtomicOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] operation) {
	immutable target = destinationOf(emitter, statement);
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operation == "fence") return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.atomic.atomicFence));
	if (operation == "compare_exchange_strong" || operation == "compare_exchange_weak") return emitAtomicCas(emitter, statement, operands, target);
	if (operation == "compare_exchange_128") return emitAtomicCas128(emitter, statement, operands, target);
	if (operation == "load" && operands.length >= 1) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable info = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		if (!emit(emitter, mizu.opcode.Opcode(atomicPointerInstruction("load", info.width), target.register, scratchA))) return false;
		return emitNormalizeNumber(emitter, target.register, info) && commitDestination(emitter, target);
	}
	if (operands.length < 2) return failCompile(emitter, statement, "Mizu: malformed atomic operation", "pass pointer and value");
	const valType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operands[1]);
	immutable info = valType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, valType.type);
	immutable instr = atomicPointerInstruction(operation, info.width);
	if (instr is null) return failCompile(emitter, statement, "Mizu: unsupported atomic operation", "use a std.atomics primitive");
	if (!loadOperand(emitter, operands[0], scratchA) || !loadOperand(emitter, operands[1], scratchB)) return false;
	if (!emit(emitter, mizu.opcode.Opcode(instr, target.register, scratchA, scratchB))) return false;
	return emitNormalizeNumber(emitter, target.register, info) && commitDestination(emitter, target);
}

private VectorMemoryDispatch tryEmitVectorFieldOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ulong bitOffset, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	immutable comptimeMem = emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null;
	if (path == "pointers.load_field" && operands.length >= 1 && describeEntityVector(emitter, statement, descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA)) return VectorMemoryDispatch.failed;
		if (bitOffset >= 8 && (!emitLoadConst(emitter, scratchB, bitOffset / 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchB))))
			return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimePointerLoad), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerLoad, target.register, scratchA)) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.pointerLoadBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if (path == "pointers.store_field" && operands.length >= 3 && describeEntityVector(emitter, operands[2], descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA) || !loadOperand(emitter, operands[2], vScratchA)) return VectorMemoryDispatch.failed;
		if (bitOffset >= 8 && (!emitLoadConst(emitter, scratchB, bitOffset / 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchB))))
			return VectorMemoryDispatch.failed;
		if (comptimeMem) return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.comptimePointerStore), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		if (descriptor.totalBytes == 16)
			return (emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerStore, mizu.opcode.Registers.zero, vScratchA, scratchA))
				&& emitMove(emitter, target.register, vScratchA) && commitDestination(emitter, target)) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.pointerStoreBytes), target) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	return VectorMemoryDispatch.notVector;
}

private bool emitFieldOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, Destination target) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const ptrType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	const fieldConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[1]);
	immutable hasEntityConst = fieldConst !is null && fieldConst.kind == doir.core.components.semantics.ComptimeKind.entity;
	immutable fieldEntity = hasEntityConst ? fieldConst.entity : inputs.related[1];
	immutable layout = ptrType is null ? doir.core.regalloc.FieldLayout.init : doir.core.regalloc.fieldLayoutOf(*emitter.evaluation, ptrType.type, fieldEntity);
	if (!layout.found)
		return failCompile(emitter, statement, "Mizu: could not resolve aggregate field layout", "pass a pointer to a defined aggregate and one of its field entities");
	if (path == "types.field_pointer") {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !emitLoadConst(emitter, scratchB, layout.bitOffset / 8))
			return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	immutable vecField = tryEmitVectorFieldOp(emitter, statement, path, fp.dynarray.slice(inputs.related), layout.bitOffset, target);
	if (vecField != VectorMemoryDispatch.notVector) return vecField == VectorMemoryDispatch.done;
	immutable frameField = tryEmitFrameBackedFieldOp(emitter, statement, path, fp.dynarray.slice(inputs.related), layout.bitOffset);
	if (frameField != VectorMemoryDispatch.notVector) return frameField == VectorMemoryDispatch.done;
	if (path == "pointers.load_field") {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
			return emitComptimeMemCall(emitter, MemSpec(layout.bitOffset, layout.number.width, MemOpKind.ptrLoadField), target);
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.loadFieldBits;
		spec.bitOffset = layout.bitOffset;
		spec.leftNumber = layout.number;
		return emitPrimitiveCall(emitter, spec, target);
	}
	if (path == "pointers.store_field" && fp.dynarray.size(inputs.related) >= 3) {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[2], scratchB)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
			return emitComptimeMemCall(emitter, MemSpec(layout.bitOffset, layout.number.width, MemOpKind.ptrStoreField), target);
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.storeFieldBits;
		spec.bitOffset = layout.bitOffset;
		spec.leftNumber = layout.number;
		return emitPrimitiveCall(emitter, spec, target);
	}
	return failCompile(emitter, statement, "Mizu: unsupported pointer field operation", "use field_pointer, load_field, or store_field");
}


// --- arithmetic, conversions, overflow, hooks, and calls ---------------------

private VectorMemoryDispatch tryEmitFrameBackedFieldOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ulong bitOffset) {
	auto store = emitter.evaluation.store;
	immutable comptimeMem = emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null;
	if (path == "pointers.load_field") {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (byteSize == 0 || dstPhys is null) return VectorMemoryDispatch.done;
		if (!loadOperand(emitter, operands[0], scratchA)
			|| !emitLoadConst(emitter, scratchB, bitOffset / 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchB)))
			return VectorMemoryDispatch.failed;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimePtrLoad;
			spec.dstOffset = dstPhys.value;
			spec.byteSize = byteSize;
			spec.writesFrame = true;
			return emitWideSpecCall(emitter, spec, Destination.init) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
		}
		return emitCopyPtrToStack(emitter, dstPhys.value, byteSize) ? VectorMemoryDispatch.done : VectorMemoryDispatch.failed;
	}
	if (path == "pointers.store_field" && operands.length >= 3) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operands[2]);
		if (declared is null || !doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, declared.type))
			return VectorMemoryDispatch.notVector;
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, declared.type);
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operands[2], emitter.profile.targetIndex);
		if (byteSize == 0 || srcPhys is null) return VectorMemoryDispatch.done;
		if (!loadOperand(emitter, operands[0], scratchA)
			|| !emitLoadConst(emitter, scratchB, bitOffset / 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchB)))
			return VectorMemoryDispatch.failed;
		if (comptimeMem) {
			WideSpec spec;
			spec.kind = WideOpKind.comptimePtrStore;
			spec.leftOffset = srcPhys.value;
			spec.byteSize = byteSize;
			if (!emitWideSpecCall(emitter, spec, Destination.init)) return VectorMemoryDispatch.failed;
		} else if (!emitCopyStackToPtr(emitter, srcPhys.value, byteSize)) {
			return VectorMemoryDispatch.failed;
		}
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (dstPhys !is null && dstPhys.value != srcPhys.value && !emitCopyStackToStack(emitter, dstPhys.value, srcPhys.value, byteSize))
			return VectorMemoryDispatch.failed;
		return VectorMemoryDispatch.done;
	}
	return VectorMemoryDispatch.notVector;
}

private bool emitWideSpecCall(ref Emitter emitter, WideSpec spec, Destination target) {
	spec.useFramePointer = usesFramePointer(emitter);
	immutable specIndex = cast(uint) fp.dynarray.size(emitter.runtime.wideSpecs);
	if (!fp.dynarray.pushBack(emitter.runtime.wideSpecs, spec)) return refuse(emitter);
	immutable outReg = spec.writesFrame ? mizu.opcode.Registers.zero : target.register;
	if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirWideOp, outReg), specIndex)))
		return false;
	return spec.writesFrame ? true : commitDestination(emitter, target);
}

private bool emitPrimitiveCall(ref Emitter emitter, PrimitiveSpec spec, Destination target) {
	immutable specIndex = cast(uint) fp.dynarray.size(emitter.runtime.primitives);
	if (!fp.dynarray.pushBack(emitter.runtime.primitives, spec)) return refuse(emitter);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirPrimitive, target.register), specIndex))
		&& commitDestination(emitter, target);
}

private bool tryEmitFastNumeric(ref Emitter emitter, doir.core.primitives.Operation operation, doir.core.primitives.Number number, size_t operandCount, Destination target, ref bool handled) {
	if (number.float_ || number.signed) return true;
	if (number.width == 64 && operandCount >= 2) {
		if (auto fast = fastUnsigned64Instruction(operation)) {
			handled = true;
			return emit(emitter, mizu.opcode.Opcode(fast, target.register, scratchA, scratchB)) && commitDestination(emitter, target);
		}
		if (operation == doir.core.primitives.Operation.isGreater) {
			handled = true;
			return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfLess, target.register, scratchB, scratchA)) && commitDestination(emitter, target);
		}
		if (operation == doir.core.primitives.Operation.isLessEqual || operation == doir.core.primitives.Operation.isGreaterEqual) {
			handled = true;
			immutable left = operation == doir.core.primitives.Operation.isLessEqual ? scratchB : scratchA;
			immutable right = operation == doir.core.primitives.Operation.isLessEqual ? scratchA : scratchB;
			return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfLess, scratchC, left, right))
				&& emitLoadConst(emitter, scratchA, 1)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseXor, target.register, scratchC, scratchA))
				&& commitDestination(emitter, target);
		}
	}
	if (operation == doir.core.primitives.Operation.logicalAnd && operandCount >= 2) {
		handled = true;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, scratchA, scratchA, scratchB))
			&& emitLoadConst(emitter, scratchC, 1)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, scratchA, scratchC))
			&& commitDestination(emitter, target);
	}
	if (operation == doir.core.primitives.Operation.logicalOr && operandCount >= 2) {
		handled = true;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseOr, scratchA, scratchA, scratchB))
			&& emitLoadConst(emitter, scratchC, 1)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, scratchA, scratchC))
			&& commitDestination(emitter, target);
	}
	if (operation == doir.core.primitives.Operation.logicalNot) {
		handled = true;
		return emitLoadConst(emitter, scratchB, 1)
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, scratchA, scratchA, scratchB))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseXor, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	return true;
}

private bool emitNumericOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable number = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	immutable operation = doir.core.regalloc.operationOf(path).get;
	if (number.width > 64) {
		const leftPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, inputs.related[0], emitter.profile.targetIndex);
		const rightPhys = fp.dynarray.size(inputs.related) >= 2 ? doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, inputs.related[1], emitter.profile.targetIndex) : null;
		const dstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (leftPhys is null) return failCompile(emitter, statement, "Mizu: wide operand has no frame slot", "ensure wide operands live in frame slots");
		immutable writesFrame = dstType !is null && doir.core.regalloc.isWideScalarType(*emitter.evaluation, dstType.type);
		WideSpec spec;
		spec.kind = number.extendedFloat ? WideOpKind.evaluateF80 : WideOpKind.evaluateInt;
		spec.operation = operation;
		spec.leftNumber = number;
		spec.leftOffset = leftPhys.value;
		spec.rightOffset = rightPhys !is null ? rightPhys.value : 0;
		spec.dstOffset = dstPhys !is null ? dstPhys.value : 0;
		spec.writesFrame = writesFrame;
		return emitWideSpecCall(emitter, spec, target);
	}
	immutable operandCount = fp.dynarray.size(inputs.related);
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (operandCount >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	bool handledFast;
	handledFast = false;
	immutable fastOk = tryEmitFastNumeric(emitter, operation, number, operandCount, target, handledFast);
	if (handledFast) return fastOk;
	PrimitiveSpec spec;
	spec.kind = PrimitiveKind.evaluate;
	spec.operation = operation;
	spec.leftNumber = number;
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitWideConversionOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, ecrs.registry.EntityId valueEntity, doir.core.primitives.Number fromNum, doir.core.primitives.Number toNum, Destination target) {
	auto store = emitter.evaluation.store;
	const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, valueEntity, emitter.profile.targetIndex);
	const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
	WideSpec spec;
	spec.leftNumber = fromNum;
	spec.rightNumber = toNum;
	spec.leftOffset = srcPhys !is null ? srcPhys.value : 0;
	spec.dstOffset = dstPhys !is null ? dstPhys.value : 0;
	if (path == "would_overflow.truncate") {
		spec.kind = WideOpKind.wouldOverflowTruncate;
		spec.writesFrame = false;
		return emitWideSpecCall(emitter, spec, target);
	}
	if (path == "numbers.widen" || path == "numbers.truncate") {
		if (fromNum.width > 64 && toNum.width > 64)
			return (srcPhys is null || dstPhys is null || srcPhys.value == dstPhys.value) ? true : emitCopyStackToStack(emitter, dstPhys.value, srcPhys.value, 16);
		if (path == "numbers.widen") {
			if (!loadOperand(emitter, valueEntity, scratchA)) return false;
			spec.kind = WideOpKind.widenInt;
			spec.writesFrame = true;
			return dstPhys is null ? true : emitWideSpecCall(emitter, spec, target);
		}
		spec.kind = WideOpKind.truncateInt;
		spec.writesFrame = false;
		return emitWideSpecCall(emitter, spec, target);
	}
	if (fromNum.width <= 64 && !loadOperand(emitter, valueEntity, scratchA)) return false;
	spec.kind = WideOpKind.convertWide;
	spec.writesFrame = toNum.width > 64;
	if (spec.writesFrame && dstPhys is null) return true;
	return emitWideSpecCall(emitter, spec, target);
}

private bool emitConversionOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	if (path == "would_overflow.truncate") {
		immutable hasTypeArg = fp.dynarray.size(inputs.related) >= 2;
		immutable valueEntity = hasTypeArg ? inputs.related[1] : inputs.related[0];
		const valueType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, valueEntity);
		const dstFallback = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable fromNum = valueType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, valueType.type);
		doir.core.primitives.Number toNum;
		if (hasTypeArg) {
			const typeConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
			immutable dstEntity = (typeConst !is null && typeConst.kind == doir.core.components.semantics.ComptimeKind.entity) ? typeConst.entity : inputs.related[0];
			toNum = doir.core.regalloc.numberOf(*emitter.evaluation, dstEntity);
		} else {
			toNum = dstFallback is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, dstFallback.type);
		}
		if (fromNum.width > 64 || toNum.width > 64)
			return emitWideConversionOp(emitter, statement, path, valueEntity, fromNum, toNum, target);
		if (!loadOperand(emitter, valueEntity, scratchA)) return false;
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.wouldOverflowTruncate;
		spec.leftNumber = fromNum;
		spec.rightNumber = toNum;
		return emitPrimitiveCall(emitter, spec, target);
	}
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	const toType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable fromNum = fromType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type);
	immutable toNum = toType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, toType.type);
	if (fromNum.width > 64 || toNum.width > 64)
		return emitWideConversionOp(emitter, statement, path, inputs.related[0], fromNum, toNum, target);
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (!fromNum.float_ && !toNum.float_ && !fromNum.signed && fromNum.width > 0 && toNum.width > 0) {
		immutable minWidth = fromNum.width < toNum.width ? fromNum.width : toNum.width;
		if (minWidth == 64)
			return emitMove(emitter, target.register, scratchA) && commitDestination(emitter, target);
		return emitLoadConst(emitter, scratchB, doir.core.primitives.maskOf(minWidth))
			&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, scratchA, scratchB))
			&& commitDestination(emitter, target);
	}
	PrimitiveSpec spec;
	spec.kind = PrimitiveKind.convert;
	spec.leftNumber = fromNum;
	spec.rightNumber = toNum;
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitMemoryOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 3) return false;
	if (!loadOperand(emitter, inputs.related[0], scratchA)
		|| !loadOperand(emitter, inputs.related[1], scratchB)
		|| !loadOperand(emitter, inputs.related[2], scratchC))
		return false;
	PrimitiveSpec spec;
	if (path == "memory.copy") spec.kind = PrimitiveKind.memoryCopy;
	else if (path == "memory.move") spec.kind = PrimitiveKind.memoryMove;
	else if (path == "memory.set") spec.kind = PrimitiveKind.memorySet;
	else if (path == "memory.compare") spec.kind = PrimitiveKind.memoryCompare;
	else return false;
	return emitPrimitiveCall(emitter, spec, destinationOf(emitter, statement));
}

private bool classifyExtraNumericOp(const(char)[] path, ref PrimitiveSpec spec, ref size_t arity) {
	if (path == "integer.leading_zeros") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.leadingZeros; arity = 1; return true; }
	if (path == "integer.trailing_zeros") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.trailingZeros; arity = 1; return true; }
	if (path == "integer.count_ones") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.countOnes; arity = 1; return true; }
	if (path == "integer.byte_swap") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.byteSwap; arity = 1; return true; }
	if (path == "integer.rotate_left") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.rotateLeft; arity = 2; return true; }
	if (path == "integer.rotate_right") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.rotateRight; arity = 2; return true; }
	if (path == "integer.multiply_high") { spec.kind = PrimitiveKind.bitOp; spec.subOperation = doir.core.primitives.BitOp.multiplyHigh; arity = 2; return true; }
	if (path == "integer.add_with_carry") { spec.kind = PrimitiveKind.addWithCarry; arity = 4; return true; }
	if (path == "integer.subtract_with_borrow") { spec.kind = PrimitiveKind.subtractWithBorrow; arity = 4; return true; }
	if (path == "float.abs") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.abs; arity = 1; return true; }
	if (path == "float.copysign") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.copysign; arity = 2; return true; }
	if (path == "float.floor") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.floor; arity = 1; return true; }
	if (path == "float.ceil") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.ceil; arity = 1; return true; }
	if (path == "float.trunc") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.trunc; arity = 1; return true; }
	if (path == "float.round") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.round; arity = 1; return true; }
	if (path == "float.fused_multiply_add") { spec.kind = PrimitiveKind.floatExtra; spec.subOperation = doir.core.primitives.FloatExtraOp.fma; arity = 3; return true; }
	return false;
}

private bool tryEmitExtraNumericOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, ref bool handled) {
	PrimitiveSpec spec;
	size_t arity;
	arity = 0;
	if (!classifyExtraNumericOp(path, spec, arity)) return true;
	handled = true;
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < arity) return false;
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	spec.leftNumber = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (arity >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	if (arity >= 3 && !loadOperand(emitter, inputs.related[2], scratchC)) return false;
	if (arity >= 4 && !loadOperand(emitter, inputs.related[3], indirectTargetReg)) return false;
	return emitPrimitiveCall(emitter, spec, destinationOf(emitter, statement));
}

private bool emitFloatQueryOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable fromNum = fromType is null ? doir.core.primitives.Number(64, false, true) : doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type);
	if (fromNum.extendedFloat) {
		const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, inputs.related[0], emitter.profile.targetIndex);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (srcPhys is null) return failCompile(emitter, statement, "Mizu: f80 operand has no frame slot", "ensure wide operands live in frame slots");
		WideSpec spec;
		spec.leftNumber = fromNum;
		spec.leftOffset = srcPhys.value;
		spec.dstOffset = dstPhys !is null ? dstPhys.value : 0;
		if (path == "square_root") {
			spec.kind = WideOpKind.squareRootF80;
			spec.writesFrame = true;
			if (dstPhys is null) return true;
		} else {
			spec.kind = path == "is_infinite" ? WideOpKind.isInfiniteF80 : WideOpKind.isNotANumberF80;
			spec.writesFrame = false;
		}
		return emitWideSpecCall(emitter, spec, target);
	}
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	PrimitiveSpec spec;
	if (path == "square_root") spec.kind = PrimitiveKind.squareRoot;
	else if (path == "is_infinite") spec.kind = PrimitiveKind.isInfinite;
	else spec.kind = PrimitiveKind.isNotANumber;
	spec.leftNumber = fromNum;
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitOverflowOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	const operation = doir.core.regalloc.wouldOverflowOf(path);
	if (operation.isNull) return failCompile(emitter, statement, "Mizu: unknown would_overflow operation", "use standard would_overflow primitives");
	immutable target = destinationOf(emitter, statement);
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable number = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	if (number.width > 64) {
		const leftPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, inputs.related[0], emitter.profile.targetIndex);
		const rightPhys = fp.dynarray.size(inputs.related) >= 2 ? doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, inputs.related[1], emitter.profile.targetIndex) : null;
		if (leftPhys is null) return failCompile(emitter, statement, "Mizu: wide overflow operand has no frame slot", "ensure wide operands live in frame slots");
		WideSpec spec;
		spec.kind = WideOpKind.wouldOverflowInt;
		spec.operation = operation.get;
		spec.leftNumber = number;
		spec.leftOffset = leftPhys.value;
		spec.rightOffset = rightPhys !is null ? rightPhys.value : 0;
		spec.writesFrame = false;
		return emitWideSpecCall(emitter, spec, target);
	}
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	PrimitiveSpec spec;
	spec.kind = PrimitiveKind.wouldOverflow;
	spec.operation = operation.get;
	spec.leftNumber = number;
	return emitPrimitiveCall(emitter, spec, target);
}

private bool fillHookArguments(ref Emitter emitter, ecrs.registry.EntityId statement, ref HookSpec spec) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length > maxHookArguments)
		return failCompile(emitter, statement, "Mizu: host, OS, or compiler call exceeds maximum hook arguments", "pass at most eight arguments");
	spec.argCount = cast(ubyte) operands.length;
	foreach (i, operand; operands) {
		if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
			if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
				spec.argKinds[i] = HookArgKind.register;
			} else {
				const opTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operand);
				immutable isAggArg = spec.kind == HookKind.statementHook && opTypeComp !is null
					&& doir.core.regalloc.isAggregateValueType(*emitter.evaluation, opTypeComp.type);
				spec.argKinds[i] = isAggArg ? HookArgKind.spillAddress : HookArgKind.spill;
			}
			spec.argLocs[i] = phys.value;
		} else if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = comptimeBitsOf(emitter, *constant);
		} else {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = 0;
		}
	}
	return true;
}

private bool emitOsCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	if (path.length + 4 > HookSpec.osName.length)
		return failCompile(emitter, statement, "Mizu: std.os symbol name is too long", "use a standard std.os primitive");
	HookSpec spec;
	spec.statement = statement;
	spec.kind = HookKind.osCall;
	spec.useFramePointer = usesFramePointer(emitter);
	fp.lifecycle.copy(spec.osName[0 .. 4], "std.");
	fp.lifecycle.copy(spec.osName[4 .. 4 + path.length], path);
	spec.osNameLen = cast(ubyte) (4 + path.length);
	if (!fillHookArguments(emitter, statement, spec)) return false;
	const retTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
	const retPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*emitter.evaluation.store, statement, emitter.profile.targetIndex);
	if (retTypeComp !is null && retPhys !is null
		&& retPhys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill
		&& doir.core.regalloc.isAggregateValueType(*emitter.evaluation, retTypeComp.type)) {
		spec.resultInFrame = true;
		spec.resultSpillOffset = retPhys.value;
	}
	immutable hookIndex = cast(uint) fp.dynarray.size(emitter.runtime.hooks);
	if (!fp.dynarray.pushBack(emitter.runtime.hooks, spec)) return refuse(emitter);
	if (spec.resultInFrame)
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, mizu.opcode.Registers.zero), hookIndex));
	immutable target = destinationOf(emitter, statement);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, target.register), hookIndex))
		&& commitDestination(emitter, target);
}

private bool emitStatementHookCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	HookSpec spec;
	spec.statement = statement;
	spec.path = path;
	spec.kind = HookKind.statementHook;
	spec.useFramePointer = usesFramePointer(emitter);
	if (!fillHookArguments(emitter, statement, spec)) return false;
	const retTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
	const retPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*emitter.evaluation.store, statement, emitter.profile.targetIndex);
	if (retTypeComp !is null && retPhys !is null
		&& retPhys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill
		&& doir.core.regalloc.isAggregateValueType(*emitter.evaluation, retTypeComp.type)) {
		spec.resultInFrame = true;
		spec.resultSpillOffset = retPhys.value;
	}
	immutable hookIndex = cast(uint) fp.dynarray.size(emitter.runtime.hooks);
	if (!fp.dynarray.pushBack(emitter.runtime.hooks, spec)) return refuse(emitter);
	if (spec.resultInFrame)
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, mizu.opcode.Registers.zero), hookIndex));
	immutable target = destinationOf(emitter, statement);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, target.register), hookIndex))
		&& commitDestination(emitter, target);
}

private bool emitHostHookCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	immutable target = destinationOf(emitter, statement);
	HookSpec spec;
	spec.path = path;
	if (path == "diagnostics.assert") {
		spec.kind = HookKind.assertHook;
		if (inputs !is null && fp.dynarray.size(inputs.related) >= 1 && !loadOperand(emitter, inputs.related[0], scratchA)) return false;
		if (inputs !is null && fp.dynarray.size(inputs.related) >= 2 && emitter.evaluation.strings !is null) {
			const msgConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[1]);
			if (msgConst !is null && msgConst.kind == doir.core.components.semantics.ComptimeKind.bytes)
				spec.message = doir.core.strings.text(*emitter.evaluation.strings, doir.core.strings.StringId(cast(uint) msgConst.bits));
		}
	} else {
		spec.kind = HookKind.customHook;
		if (inputs !is null && fp.dynarray.size(inputs.related) >= 1 && !loadOperand(emitter, inputs.related[0], scratchA)) return false;
		if (inputs !is null && fp.dynarray.size(inputs.related) >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	}
	immutable hookIndex = cast(uint) fp.dynarray.size(emitter.runtime.hooks);
	if (!fp.dynarray.pushBack(emitter.runtime.hooks, spec)) return refuse(emitter);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, target.register), hookIndex))
		&& commitDestination(emitter, target);
}

private mizu.ffi.trampoline.Kind trampolineKindForKind(doir.core.jit.ValueKind kind) {
	final switch (kind) {
		case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported: return mizu.ffi.trampoline.Kind.void_;
		case doir.core.jit.ValueKind.u1, doir.core.jit.ValueKind.u8: return mizu.ffi.trampoline.Kind.u8;
		case doir.core.jit.ValueKind.u16: return mizu.ffi.trampoline.Kind.u16;
		case doir.core.jit.ValueKind.u32: return mizu.ffi.trampoline.Kind.u32;
		case doir.core.jit.ValueKind.u64: return mizu.ffi.trampoline.Kind.u64;
		case doir.core.jit.ValueKind.i8: return mizu.ffi.trampoline.Kind.i8;
		case doir.core.jit.ValueKind.i16: return mizu.ffi.trampoline.Kind.i16;
		case doir.core.jit.ValueKind.i32: return mizu.ffi.trampoline.Kind.i32;
		case doir.core.jit.ValueKind.i64: return mizu.ffi.trampoline.Kind.i64;
		case doir.core.jit.ValueKind.f32: return mizu.ffi.trampoline.Kind.f32;
		case doir.core.jit.ValueKind.f64: return mizu.ffi.trampoline.Kind.f64;
		case doir.core.jit.ValueKind.pointer: return mizu.ffi.trampoline.Kind.pointer;
	}
}

private void packFfiArgument(ref ulong slot, doir.core.jit.ValueKind kind, ulong bits) @trusted {
	final switch (kind) {
		case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported:
			break;
		case doir.core.jit.ValueKind.u1:
			*cast(ubyte*) &slot = cast(ubyte) (bits & 1);
			break;
		case doir.core.jit.ValueKind.u8:
			*cast(ubyte*) &slot = cast(ubyte) bits;
			break;
		case doir.core.jit.ValueKind.u16:
			*cast(ushort*) &slot = cast(ushort) bits;
			break;
		case doir.core.jit.ValueKind.u32, doir.core.jit.ValueKind.f32:
			*cast(uint*) &slot = cast(uint) bits;
			break;
		case doir.core.jit.ValueKind.u64, doir.core.jit.ValueKind.f64:
			slot = bits;
			break;
		case doir.core.jit.ValueKind.i8:
			*cast(byte*) &slot = cast(byte) bits;
			break;
		case doir.core.jit.ValueKind.i16:
			*cast(short*) &slot = cast(short) bits;
			break;
		case doir.core.jit.ValueKind.i32:
			*cast(int*) &slot = cast(int) bits;
			break;
		case doir.core.jit.ValueKind.i64:
			*cast(long*) &slot = cast(long) bits;
			break;
		case doir.core.jit.ValueKind.pointer:
			*cast(void**) &slot = cast(void*) cast(size_t) bits;
			break;
	}
}

private ulong unpackFfiResult(ref ulong rawResult, doir.core.jit.ValueKind kind) @trusted {
	final switch (kind) {
		case doir.core.jit.ValueKind.void_, doir.core.jit.ValueKind.unsupported: return 0;
		case doir.core.jit.ValueKind.u1: return rawResult & 1UL;
		case doir.core.jit.ValueKind.u8: return rawResult & 0xFFUL;
		case doir.core.jit.ValueKind.u16: return rawResult & 0xFFFFUL;
		case doir.core.jit.ValueKind.u32: return rawResult & 0xFFFF_FFFFUL;
		case doir.core.jit.ValueKind.u64, doir.core.jit.ValueKind.i64, doir.core.jit.ValueKind.f64: return rawResult;
		case doir.core.jit.ValueKind.i8: return cast(ulong) cast(long) cast(byte) rawResult;
		case doir.core.jit.ValueKind.i16: return cast(ulong) cast(long) cast(short) rawResult;
		case doir.core.jit.ValueKind.i32: return cast(ulong) cast(long) cast(int) rawResult;
		case doir.core.jit.ValueKind.f32: return *cast(uint*) &rawResult;
		case doir.core.jit.ValueKind.pointer: return cast(ulong) cast(size_t) *cast(void**) &rawResult;
	}
}

private void invokeNativeExternal(ref const ExternalCallSpec spec, const(ulong)[] argBits, ref ulong resultBits) @trusted {
	resultBits = 0;
	static if (!mizu.config.noLibFFI) {
		ulong[doir.core.lowering.maxArguments] storage = 0;
		void*[doir.core.lowering.maxArguments] valuePtrs = null;
		foreach (i; 0 .. spec.signature.paramCount) {
			packFfiArgument(storage[i], spec.signature.paramKinds[i], argBits[i]);
			valuePtrs[i] = &storage[i];
		}
		ulong rawResult = 0;
		mizu.ffi.libffi.ffi_call(cast(void*) spec.cif.ptr, cast(void*) spec.nativeEntry, &rawResult, valuePtrs.ptr);
		resultBits = unpackFfiResult(rawResult, spec.signature.returnKind);
	} else {
		mizu.ffi.trampoline.invoke(spec.trampolineHandle, spec.nativeEntry, argBits.ptr, &resultBits);
	}
}

private bool dispatchExternalCall(ref MizuRuntime runtime, size_t index, ulong* registers, ubyte* stackPointer, ref ulong resultBits) @trusted {
	if (index >= fp.dynarray.size(runtime.externalCalls) || runtime.externalCalls[index] is null) {
		runtime.failed = true;
		runtime.trapCode = doir.core.jit.TrapCode.invalidCall;
		runtime.failureMessage = "Mizu: external host call descriptor out of range";
		return false;
	}
	const spec = runtime.externalCalls[index];
	ubyte* frameBase = spec.useFramePointer ? cast(ubyte*) cast(size_t) registers[framePointerReg] : stackPointer;
	ulong[doir.core.lowering.maxArguments] argBits = 0;
	foreach (i; 0 .. spec.argCount) {
		final switch (spec.argKinds[i]) {
			case HookArgKind.constant:
				argBits[i] = spec.argConsts[i];
				break;
			case HookArgKind.register:
				argBits[i] = registers[spec.argLocs[i]];
				break;
			case HookArgKind.spill:
				argBits[i] = *cast(const(ulong)*)(frameBase + spec.argLocs[i]);
				break;
			case HookArgKind.spillAddress:
				argBits[i] = cast(ulong) cast(size_t)(frameBase + spec.argLocs[i]);
				break;
		}
	}
	// Preserve outer trap state across potentially re-entrant C -> DOIR calls.
	immutable savedFailed = runtime.failed;
	immutable savedPending = runtime.hookPending;
	immutable savedMizuTrap = runtime.lastTrapCode;
	immutable savedTrap = runtime.trapCode;
	const savedMessage = runtime.failureMessage;
	if (spec.isNative) {
		invokeNativeExternal(*spec, argBits[0 .. spec.argCount], resultBits);
		runtime.failed = savedFailed;
		runtime.hookPending = savedPending;
		runtime.lastTrapCode = savedMizuTrap;
		runtime.trapCode = savedTrap;
		runtime.failureMessage = savedMessage;
		return true;
	}
	doir.core.jit.TrapCode outTrap = doir.core.jit.TrapCode.none;
	const(char)* outMsg = null;
	size_t outMsgLen = 0;
	immutable ok = spec.genericCallback !is null && spec.genericCallback(
		cast(void*) spec.userdata, argBits.ptr, spec.signature.paramKinds.ptr, spec.signature.paramCount,
		spec.signature.returnKind, &resultBits, &outTrap, &outMsg, &outMsgLen,
	);
	if (ok) {
		runtime.failed = savedFailed;
		runtime.hookPending = savedPending;
		runtime.lastTrapCode = savedMizuTrap;
		runtime.trapCode = savedTrap;
		runtime.failureMessage = savedMessage;
		return true;
	}
	runtime.failed = true;
	runtime.trapCode = outTrap != doir.core.jit.TrapCode.none ? outTrap : doir.core.jit.TrapCode.hookFailed;
	runtime.failureMessage = (outMsg !is null && outMsgLen != 0) ? outMsg[0 .. outMsgLen] : "host callback failed";
	return false;
}

private bool emitExternalCall(ref Emitter emitter, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, ref const doir.core.jit.ExternalFunction ext) @trusted {
	doir.core.jit.FunctionSignature sig;
	if (!doir.core.jit.signatureOf(*emitter.evaluation, callee, sig))
		return failCompile(emitter, statement, "Mizu: external host function signature is not representable in scalar C ABI", "use scalar integers, floats, pointers, or void");
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length != sig.paramCount)
		return failCompile(emitter, statement, "Mizu: external host call argument count does not match prototype", "pass one argument per runtime parameter");
	auto spec = cast(ExternalCallSpec*) fp.pointer.allocator(null, ExternalCallSpec.sizeof);
	if (spec is null) return refuse(emitter);
	*spec = ExternalCallSpec.init;
	spec.genericCallback = ext.genericCallback;
	spec.userdata = cast(void*) ext.userdata;
	spec.nativeEntry = cast(void*) ext.nativeEntry;
	spec.isNative = ext.isNative;
	spec.useFramePointer = usesFramePointer(emitter);
	spec.signature = sig;
	spec.argCount = cast(ubyte) operands.length;
	foreach (i, operand; operands) {
		if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
			spec.argKinds[i] = phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register ? HookArgKind.register : HookArgKind.spill;
			spec.argLocs[i] = phys.value;
		} else if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = comptimeBitsOf(emitter, *constant);
		} else {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = 0;
		}
	}
	if (spec.isNative && !prepareNativeExternalSpec(emitter, statement, *spec)) {
		cast(void) fp.pointer.allocator(spec, 0);
		return false;
	}
	immutable extIndex = fp.dynarray.size(emitter.runtime.externalCalls);
	if (!fp.dynarray.pushBack(emitter.runtime.externalCalls, spec)) {
		cast(void) fp.pointer.allocator(spec, 0);
		return refuse(emitter);
	}
	HookSpec hook;
	hook.statement = statement;
	hook.kind = HookKind.externalCall;
	hook.argConsts[0] = cast(ulong) extIndex;
	immutable hookIndex = cast(uint) fp.dynarray.size(emitter.runtime.hooks);
	if (!fp.dynarray.pushBack(emitter.runtime.hooks, hook)) return refuse(emitter);
	immutable target = destinationOf(emitter, statement);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirHostHook, target.register), hookIndex))
		&& commitDestination(emitter, target);
}

private bool prepareNativeExternalSpec(ref Emitter emitter, ecrs.registry.EntityId statement, ref ExternalCallSpec spec) @trusted {
	static if (!mizu.config.noLibFFI) {
		const retType = ffiTypeForKind(spec.signature.returnKind);
		if (retType is null)
			return failCompile(emitter, statement, "Mizu: unsupported native return type", "use a scalar C type");
		foreach (i; 0 .. spec.signature.paramCount) {
			spec.ffiArgTypes[i] = ffiTypeForKind(spec.signature.paramKinds[i]);
			if (spec.ffiArgTypes[i] is null)
				return failCompile(emitter, statement, "Mizu: unsupported native parameter type", "use scalar C parameter types");
		}
		if (mizu.ffi.libffi.ffi_prep_cif(spec.cif.ptr, mizu.ffi.libffi.defaultAbi, spec.signature.paramCount, cast(mizu.ffi.libffi.ffi_type*) retType, spec.ffiArgTypes.ptr) != mizu.ffi.libffi.ffi_status.FFI_OK)
			return failCompile(emitter, statement, "Mizu: failed to prepare libffi call interface for native host function", "check the native function signature");
		return true;
	} else {
		mizu.ffi.trampoline.Kind[doir.core.lowering.maxArguments + 1] kinds;
		kinds[0] = trampolineKindForKind(spec.signature.returnKind);
		foreach (i; 0 .. spec.signature.paramCount)
			kinds[i + 1] = trampolineKindForKind(spec.signature.paramKinds[i]);
		spec.trampolineHandle = mizu.ffi.trampoline.find(kinds[0 .. spec.signature.paramCount + 1]);
		if (!mizu.ffi.trampoline.isValid(spec.trampolineHandle))
			return failCompile(emitter, statement, "Mizu: native host function exceeds WASI trampoline arity limit", "use a generic doir_host_fn_t callback for >4 arguments on WASI");
		return true;
	}
}

private bool isMizuTailStatement(ref const ecrs.context.Context store, ecrs.registry.EntityId statement) {
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, statement);
	return flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0;
}

private bool emitFrameSlotLoad(ref Emitter emitter, mizu.opcode.Register targetReg, uint offset, bool isByte) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	if (usesFramePointer(emitter)) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, framePointerReg, scratchC))) return false;
		immutable inst = isByte ? &mizu.instructions.unsafe.pointerLoadU8 : &mizu.instructions.unsafe.pointerLoadU64;
		return emit(emitter, mizu.opcode.Opcode(inst, targetReg, scratchC));
	}
	immutable inst = isByte ? &mizu.instructions.core.stackLoadU8 : &mizu.instructions.core.stackLoadU64;
	return emit(emitter, mizu.opcode.Opcode(inst, targetReg, scratchC));
}

private bool emitFrameSlotStore(ref Emitter emitter, mizu.opcode.Register valueReg, uint offset, bool isByte) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	if (usesFramePointer(emitter)) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, framePointerReg, scratchC))) return false;
		immutable inst = isByte ? &mizu.instructions.unsafe.pointerStoreU8 : &mizu.instructions.unsafe.pointerStoreU64;
		return emit(emitter, mizu.opcode.Opcode(inst, mizu.opcode.Registers.zero, valueReg, scratchC));
	}
	immutable inst = isByte ? &mizu.instructions.core.stackStoreU8 : &mizu.instructions.core.stackStoreU64;
	return emit(emitter, mizu.opcode.Opcode(inst, mizu.opcode.Registers.zero, valueReg, scratchC));
}

private bool emitCopyPtrToStack(ref Emitter emitter, uint dstOffset, uint byteSize) {
	uint remaining = byteSize;
	uint cursor = dstOffset;
	while (remaining >= 8) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, scratchB, scratchA))
			|| !emitFrameSlotStore(emitter, scratchB, cursor, false)
			|| !emitLoadConst(emitter, scratchC, 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchC)))
			return false;
		cursor += 8;
		remaining -= 8;
	}
	while (remaining > 0) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU8, scratchB, scratchA))
			|| !emitFrameSlotStore(emitter, scratchB, cursor, true)
			|| !emitLoadConst(emitter, scratchC, 1)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchC)))
			return false;
		++cursor;
		--remaining;
	}
	return true;
}

private bool emitCopyStackToPtr(ref Emitter emitter, uint srcOffset, uint byteSize) {
	uint remaining = byteSize;
	uint cursor = srcOffset;
	while (remaining >= 8) {
		if (!emitFrameSlotLoad(emitter, scratchB, cursor, false)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, scratchB, scratchA))
			|| !emitLoadConst(emitter, scratchC, 8)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchC)))
			return false;
		cursor += 8;
		remaining -= 8;
	}
	while (remaining > 0) {
		if (!emitFrameSlotLoad(emitter, scratchB, cursor, true)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU8, mizu.opcode.Registers.zero, scratchB, scratchA))
			|| !emitLoadConst(emitter, scratchC, 1)
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchC)))
			return false;
		++cursor;
		--remaining;
	}
	return true;
}

private bool emitCopyStackToStack(ref Emitter emitter, uint dstOffset, uint srcOffset, uint byteSize) {
	uint remaining = byteSize;
	uint dstCursor = dstOffset;
	uint srcCursor = srcOffset;
	while (remaining >= 8) {
		if (!emitFrameSlotLoad(emitter, scratchB, srcCursor, false)
			|| !emitFrameSlotStore(emitter, scratchB, dstCursor, false))
			return false;
		dstCursor += 8;
		srcCursor += 8;
		remaining -= 8;
	}
	while (remaining > 0) {
		if (!emitFrameSlotLoad(emitter, scratchB, srcCursor, true)
			|| !emitFrameSlotStore(emitter, scratchB, dstCursor, true))
			return false;
		++dstCursor;
		++srcCursor;
		--remaining;
	}
	return true;
}

private bool emitVariadicStart(ref Emitter emitter, ecrs.registry.EntityId apOperand) {
	if (!loadOperand(emitter, apOperand, scratchA)) return false;
	if (!emitSpillLoad(emitter, scratchB, emitter.vaRegSaveOffset)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, scratchB, scratchA)))
		return false;
	if (!emitLoadConst(emitter, scratchC, 8)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchB, scratchA, scratchC))
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, mizu.opcode.Registers.zero, scratchB)))
		return false;
	if (!emitSpillLoad(emitter, scratchB, emitter.vaRegSaveOffset + 8)
		|| !emitLoadConst(emitter, scratchC, 16)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, scratchA, scratchC)))
		return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, scratchB, scratchC));
}

private bool emitVariadicCopy(ref Emitter emitter, ecrs.registry.EntityId dstOperand, ecrs.registry.EntityId srcOperand) {
	if (!loadOperand(emitter, dstOperand, scratchA) || !loadOperand(emitter, srcOperand, scratchB)) return false;
	foreach (word; 0 .. 3) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, scratchC, scratchB))
			|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, scratchC, scratchA)))
			return false;
		if (word < 2) {
			if (!emitLoadConst(emitter, scratchC, 8)
				|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchA, scratchC))
				|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchB, scratchB, scratchC)))
				return false;
		}
	}
	return true;
}

private bool emitVariadicArg(ref Emitter emitter, ecrs.registry.EntityId statement, ecrs.registry.EntityId apOperand) {
	auto store = emitter.evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable valType = declared is null ? ecrs.registry.invalidEntity : declared.type;
	immutable stepBytes = mizuVariadicArgBytes(*emitter.evaluation, valType);
	if (!loadOperand(emitter, apOperand, scratchA)
		|| !emitLoadConst(emitter, scratchC, 8)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchB, scratchA, scratchC))
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, scratchA, scratchB))
		|| !emitLoadConst(emitter, scratchC, stepBytes)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchC, scratchA, scratchC))
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerStoreU64, mizu.opcode.Registers.zero, scratchC, scratchB))
		|| !emitLoadConst(emitter, scratchC, 8)
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.subtract, scratchB, scratchB, scratchC))
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, scratchB, scratchB))
		|| !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.add, scratchA, scratchB, scratchA)))
		return false;
	if (doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, valType)) {
		immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, valType);
		const dstPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
		if (byteSize == 0 || dstPhys is null) return true;
		return emitCopyPtrToStack(emitter, dstPhys.value, byteSize);
	}
	immutable target = destinationOf(emitter, statement);
	if (isVectorReg(target.register)) {
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.pointerLoad, target.register, scratchA))
			&& commitDestination(emitter, target);
	}
	immutable number = valType == ecrs.registry.invalidEntity
		? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, valType);
	if (number.float_ && !number.bfloat && number.width == 32) {
		if (!emit(emitter, mizu.opcode.Opcode(&mizu.instructions.unsafe.pointerLoadU64, scratchA, scratchA))) return false;
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.convert;
		spec.leftNumber = doir.core.primitives.Number(64, false, true);
		spec.rightNumber = number;
		return emitPrimitiveCall(emitter, spec, target);
	}
	if (!emit(emitter, mizu.opcode.Opcode(pointerLoadInstruction(number.width), target.register, scratchA))) return false;
	return emitNormalizeNumber(emitter, target.register, number) && commitDestination(emitter, target);
}

private bool emitVariadicOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf) {
	if (leaf == "end") return true;
	if (emitter.runtime.comptimeMode)
		return failCompile(emitter, statement, "F-Pack: `std.variadic` cannot run during comptime evaluation", "call variadic functions at runtime");
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (leaf == "copy") {
		if (operands.length < 2) return failCompile(emitter, statement, "F-Pack: `std.variadic.copy` requires two `va_list` pointers", "pass destination and source `va_list` pointers");
		return emitVariadicCopy(emitter, operands[0], operands[1]);
	}
	if (operands.length < 1) return failCompile(emitter, statement, "F-Pack: `std.variadic` requires a `va_list` pointer", "pass a pointer to `std.variadic.list`");
	if (leaf == "start") return emitVariadicStart(emitter, operands[0]);
	return emitVariadicArg(emitter, statement, operands[0]);
}

private bool emitStageMizuVariadicArgs(ref Emitter emitter, const(ecrs.registry.EntityId)[] extraOperands, ref uint totalBytes) {
	totalBytes = 0;
	if (extraOperands.length == 0) return true;
	auto store = emitter.evaluation.store;
	uint cursor = emitter.vaCallBufOffset;
	foreach (operand; extraOperands) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operand);
		immutable opType = declared is null ? ecrs.registry.invalidEntity : declared.type;
		immutable strideBytes = mizuVariadicArgBytes(*emitter.evaluation, opType);
		if (doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, opType)) {
			immutable byteSize = doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, opType);
			const opPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex);
			if (opPhys is null) return failCompile(emitter, operand, "Mizu: aggregate variadic argument has no frame slot", "ensure aggregate arguments live in frame slots");
			if (!emitCopyStackToStack(emitter, cursor, opPhys.value, byteSize)) return false;
		} else if (isVectorEntity(emitter, operand)) {
			if (!loadOperand(emitter, operand, vScratchA) || !emitSpillStore(emitter, vScratchA, cursor)) return false;
		} else {
			if (!loadOperand(emitter, operand, scratchA) || !emitSpillStore(emitter, scratchA, cursor)) return false;
		}
		cursor += strideBytes;
		totalBytes += strideBytes;
	}
	return true;
}

private bool emitSetMizuVariadicRegs(ref Emitter emitter, uint totalBytes) {
	if (totalBytes > 0) {
		return emitFrameAddr(emitter, mizu.opcode.Registers.t(13), emitter.vaCallBufOffset)
			&& emitLoadConst(emitter, mizu.opcode.Registers.t(14), totalBytes);
	}
	return emitLoadConst(emitter, mizu.opcode.Registers.t(13), 0)
		&& emitLoadConst(emitter, mizu.opcode.Registers.t(14), 0);
}

private bool callHasFrameBackedOperand(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	if (const retType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement))
		if (doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, retType.type)) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null) return false;
	foreach (argument; fp.dynarray.slice(inputs.related))
		if (const argType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, argument))
			if (doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, argType.type)) return true;
	return false;
}

private bool emitMarshalCallArgsLimit(ref Emitter emitter, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] arguments) {
	auto store = emitter.evaluation.store;
	const retType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable retByteSize = retType is null ? 0u : doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, retType.type);
	immutable hasFrameRet = retByteSize > 0;
	const retPhys = hasFrameRet ? doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex) : null;
	mizu.opcode.Register[16] scalarSources, scalarDests, vectorSources, vectorDests;
	size_t scalarMoveCount = 0, vectorMoveCount = 0;
	size_t scalarSlot = hasFrameRet ? 1 : 0, vectorSlot = 0;
	foreach (argument; arguments) {
		const argType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, argument);
		if (argType !is null && doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, argType.type)) {
			if (doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, argType.type) > 0) ++scalarSlot;
			continue;
		}
		immutable isVec = isVectorEntity(emitter, argument);
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, argument, emitter.profile.targetIndex);
		immutable dstReg = isVec ? mizu.opcode.Registers.v(vectorSlot++) : mizu.opcode.Registers.a(scalarSlot++);
		if (phys !is null && phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
			if (isVec) {
				vectorSources[vectorMoveCount] = cast(mizu.opcode.Register) phys.value;
				vectorDests[vectorMoveCount++] = dstReg;
			} else {
				scalarSources[scalarMoveCount] = cast(mizu.opcode.Register) phys.value;
				scalarDests[scalarMoveCount++] = dstReg;
			}
		}
	}
	if (!emitParallelRegMoves(emitter, scalarSources[0 .. scalarMoveCount], scalarDests[0 .. scalarMoveCount], scratchC)
		|| !emitParallelRegMoves(emitter, vectorSources[0 .. vectorMoveCount], vectorDests[0 .. vectorMoveCount], vScratchC))
		return false;
	scalarSlot = 0;
	vectorSlot = 0;
	if (hasFrameRet) {
		immutable sretOff = retPhys !is null ? retPhys.value : 0;
		if (!emitFrameAddr(emitter, mizu.opcode.Registers.a(0), sretOff))
			return false;
		scalarSlot = 1;
	}
	foreach (argument; arguments) {
		const argType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, argument);
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, argument, emitter.profile.targetIndex);
		if (argType !is null && doir.core.regalloc.isFrameBackedValueType(*emitter.evaluation, argType.type)) {
			if (doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, argType.type) == 0) continue;
			immutable dstReg = mizu.opcode.Registers.a(scalarSlot++);
			if (phys is null) return failCompile(emitter, argument, "Mizu: frame-backed call argument has no frame slot", "ensure frame-backed values live in frame slots");
			if (!emitFrameAddr(emitter, dstReg, phys.value))
				return false;
			continue;
		}
		immutable isVec = isVectorEntity(emitter, argument);
		immutable dstReg = isVec ? mizu.opcode.Registers.v(vectorSlot++) : mizu.opcode.Registers.a(scalarSlot++);
		if (phys is null || phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			if (!loadOperand(emitter, argument, dstReg)) return false;
	}
	return true;
}

private bool emitMarshalCallArgs(ref Emitter emitter, ecrs.registry.EntityId statement, ref bool isVariadic) {
	isVariadic = false;
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable vaInfo = variadicCallInfoOf(*emitter.evaluation, *emitter.lowered, statement);
	if (!vaInfo.isVariadic) return emitMarshalCallArgsLimit(emitter, statement, arguments);
	isVariadic = true;
	immutable fixedCount = vaInfo.fixedCount <= arguments.length ? vaInfo.fixedCount : arguments.length;
	uint totalBytes;
	totalBytes = 0;
	if (!emitStageMizuVariadicArgs(emitter, arguments[fixedCount .. $], totalBytes)) return false;
	if (!emitMarshalCallArgsLimit(emitter, statement, arguments[0 .. fixedCount])) return false;
	return emitSetMizuVariadicRegs(emitter, totalBytes);
}

private bool emitCallResultOrTailReturn(ref Emitter emitter, ecrs.registry.EntityId statement, bool isTail) {
	auto store = emitter.evaluation.store;
	const retType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable retByteSize = retType is null ? 0u : doir.core.regalloc.frameBackedByteSize(*emitter.evaluation, retType.type);
	immutable hasFrameRet = retByteSize > 0;
	if (isTail) {
		if (hasFrameRet && emitter.hasSret) {
			const srcPhys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, statement, emitter.profile.targetIndex);
			if (srcPhys !is null) {
				if (!emitSpillLoad(emitter, scratchA, emitter.sretSlotOffset)
					|| !emitCopyStackToPtr(emitter, srcPhys.value, retByteSize)
					|| !emitSpillLoad(emitter, mizu.opcode.Registers.a(0), emitter.sretSlotOffset))
					return false;
			}
		}
		immutable patchIndex = fp.dynarray.size(emitter.output.code);
		if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(ecrs.registry.invalidEntity, patchIndex, false, true))) return refuse(emitter);
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero));
	}
	if (hasFrameRet) return true;
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	immutable retSource = isVectorReg(target.register) ? mizu.opcode.Registers.v(0) : mizu.opcode.Registers.a(0);
	return emitMove(emitter, target.register, retSource) && commitDestination(emitter, target);
}

private bool emitDirectCall(ref Emitter emitter, ecrs.registry.EntityId statement) {
	if (emitter.resolveSlot is null)
		return failCompile(emitter, statement, "Mizu: direct call has no slot resolver", "provide a SlotResolver when compiling functions with callees");
	immutable slot = emitter.resolveSlot(emitter.slotContext, statement);
	if (slot == fp.pointer.notFound)
		return failCompile(emitter, statement, "Mizu: direct callee slot could not be resolved", "register every direct callee in the JIT slot table");
	bool isVariadic;
	isVariadic = false;
	if (!emitMarshalCallArgs(emitter, statement, isVariadic)) return false;
	immutable isTail = isMizuTailStatement(*emitter.evaluation.store, statement);
	immutable canTail = isTail && !isVariadic && !emitter.hasSret && !callHasFrameBackedOperand(emitter, statement);
	if (canTail) {
		if (!emitFrameRestore(emitter)) return false;
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirTailCall), cast(uint) slot));
	}
	if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirIndirectCall), cast(uint) slot))) return false;
	return emitCallResultOrTailReturn(emitter, statement, isTail);
}

private bool emitIndirectCall(ref Emitter emitter, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetEntity) {
	if (!loadOperand(emitter, targetEntity, indirectTargetReg)) return false;
	bool isVariadic;
	isVariadic = false;
	if (!emitMarshalCallArgs(emitter, statement, isVariadic)) return false;
	immutable isTail = isMizuTailStatement(*emitter.evaluation.store, statement);
	immutable canTail = isTail && !isVariadic && !emitter.hasSret && !callHasFrameBackedOperand(emitter, statement);
	if (canTail) {
		if (!emitFrameRestore(emitter)) return false;
		return emit(emitter, mizu.opcode.Opcode(&doirTailCallReg, mizu.opcode.Registers.zero, indirectTargetReg));
	}
	if (!emit(emitter, mizu.opcode.Opcode(&doirIndirectCallReg, mizu.opcode.Registers.zero, indirectTargetReg))) return false;
	return emitCallResultOrTailReturn(emitter, statement, isTail);
}


// --- SIMD vector emission (`SIMD-Vector`) ------------------------------------

private bool emitVectorSpecCall(ref Emitter emitter, VectorSpec spec, Destination target) {
	immutable specIndex = cast(uint) fp.dynarray.size(emitter.runtime.vectorSpecs);
	if (!fp.dynarray.pushBack(emitter.runtime.vectorSpecs, spec)) return refuse(emitter);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirVectorOp, target.register), specIndex))
		&& commitDestination(emitter, target);
}

private mizu.opcode.VectorElementWidth vectorElementWidthFor(ulong widthBits) {
	if (widthBits == 8) return mizu.opcode.VectorElementWidth.bits8;
	if (widthBits == 16) return mizu.opcode.VectorElementWidth.bits16;
	if (widthBits == 64) return mizu.opcode.VectorElementWidth.bits64;
	return mizu.opcode.VectorElementWidth.bits32;
}

private bool emitSetVectorWidth(ref Emitter emitter, ulong widthBits) {
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.setElementWidth, 0, vectorElementWidthFor(widthBits)));
}

private bool describeEntityVector(ref Emitter emitter, ecrs.registry.EntityId entity, ref doir.core.std.vector.VectorDescriptor descriptor) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, entity);
	return declared !is null && doir.core.std.vector.describeVector(*emitter.evaluation, declared.type, descriptor);
}

private bool emitVectorOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable target = destinationOf(emitter, statement);
	if (leaf == "splat" || leaf == "extract_lane" || leaf == "insert_lane" || leaf == "shuffle_bytes" || leaf == "lane_bitmask")
		return emitVectorLaneOp(emitter, statement, leaf, operands, target);
	if (leaf == "convert_lanes" || leaf == "promote_lanes" || leaf == "pack_lanes")
		return emitVectorConvertOp(emitter, statement, leaf, operands, target);
	if (leaf == "add" || leaf == "subtract" || leaf == "multiply" || leaf == "divide" || leaf == "fused_multiply_add"
		|| leaf == "square_root" || leaf == "maximum" || leaf == "minimum")
		return emitVectorArithmeticOp(emitter, statement, leaf, operands, target);
	return emitVectorBitOrCompareOp(emitter, statement, leaf, operands, target);
}

private bool emitVectorShuffleOrMask(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	if (leaf == "shuffle_bytes" && operands.length == 2 && describeEntityVector(emitter, operands[0], descriptor)) {
		if (!loadOperand(emitter, operands[0], vScratchA) || !loadOperand(emitter, operands[1], vScratchB)) return false;
		if (descriptor.totalBytes == 16)
			return emitSetVectorWidth(emitter, 64)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, vScratchC, mizu.opcode.Registers.zero))
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.shuffleBytes, vScratchB, vScratchA, vScratchC))
				&& emitMove(emitter, target.register, vScratchB)
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.shuffleBytes), target);
	}
	if (leaf == "lane_bitmask" && operands.length == 1 && describeEntityVector(emitter, operands[0], descriptor)) {
		if (!loadOperand(emitter, operands[0], vScratchA)) return false;
		if (descriptor.totalBytes == 16 && descriptor.element.width == 8)
			return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.laneBitmask, target.register, vScratchA))
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.laneBitmask), target);
	}
	return failCompile(emitter, statement, "Mizu: malformed vector lane operation", "verify vector operand types and arity");
}

private bool emitVectorLaneOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	if (leaf == "splat" && operands.length == 1 && describeEntityVector(emitter, statement, descriptor)) {
		if (!loadOperand(emitter, operands[0], scratchA)) return false;
		if (descriptor.totalBytes == 16)
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, target.register, scratchA))
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.splat), target);
	}
	if (leaf == "extract_lane" && operands.length == 2 && describeEntityVector(emitter, operands[0], descriptor)) {
		if (!loadOperand(emitter, operands[0], vScratchA) || !loadOperand(emitter, operands[1], scratchB)) return false;
		if (descriptor.totalBytes == 16)
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.extractLane, target.register, vScratchA, scratchB))
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.extractLane), target);
	}
	if (leaf == "insert_lane" && operands.length == 3 && describeEntityVector(emitter, operands[0], descriptor)) {
		if (!loadOperand(emitter, operands[0], vScratchA) || !loadOperand(emitter, operands[1], scratchA) || !loadOperand(emitter, operands[2], scratchB)) return false;
		if (descriptor.totalBytes == 16)
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emitMove(emitter, target.register, vScratchA)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.insertLane, target.register, scratchA, scratchB))
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.insertLane), target);
	}
	return emitVectorShuffleOrMask(emitter, statement, leaf, operands, target);
}

private mizu.opcode.Instruction selectNativeVectorBinary(const(char)[] leaf, ref const doir.core.std.vector.VectorDescriptor descriptor, ref doir.core.std.vector.VectorBinaryOp binaryOp) {
	immutable bool isNativeFloat = descriptor.totalBytes == 16 && descriptor.element.float_ && !descriptor.element.bfloat && (descriptor.element.width == 32 || descriptor.element.width == 64);
	immutable bool isNativeInt = descriptor.totalBytes == 16 && !descriptor.element.float_;
	if (leaf == "add") {
		binaryOp = doir.core.std.vector.VectorBinaryOp.add;
		return isNativeFloat ? &mizu.instructions.vector.floating.addFloat : (isNativeInt ? &mizu.instructions.vector.integer.add : null);
	}
	if (leaf == "subtract") {
		binaryOp = doir.core.std.vector.VectorBinaryOp.subtract;
		return isNativeFloat ? &mizu.instructions.vector.floating.subtractFloat : (isNativeInt ? &mizu.instructions.vector.integer.subtract : null);
	}
	if (leaf == "multiply") {
		binaryOp = doir.core.std.vector.VectorBinaryOp.multiply;
		return isNativeFloat ? &mizu.instructions.vector.floating.multiplyFloat : (isNativeInt ? &mizu.instructions.vector.integer.multiply : null);
	}
	if (leaf == "divide") {
		binaryOp = doir.core.std.vector.VectorBinaryOp.divide;
		return isNativeFloat ? &mizu.instructions.vector.floating.divideFloat : null;
	}
	if (leaf == "maximum") {
		binaryOp = doir.core.std.vector.VectorBinaryOp.maximum;
		return isNativeFloat ? &mizu.instructions.vector.floating.maxFloat : null;
	}
	binaryOp = doir.core.std.vector.VectorBinaryOp.minimum;
	return isNativeFloat ? &mizu.instructions.vector.floating.minFloat : null;
}

private bool emitVectorArithmeticOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor;
	if (operands.length < 1 || !describeEntityVector(emitter, operands[0], descriptor))
		return failCompile(emitter, statement, "Mizu: vector arithmetic expects a vector operand", "pass a std.types.vector value");
	if (!loadOperand(emitter, operands[0], vScratchA)) return false;
	if (operands.length >= 2 && !loadOperand(emitter, operands[1], vScratchB)) return false;
	if (operands.length >= 3 && !loadOperand(emitter, operands[2], vScratchC)) return false;
	immutable bool isNativeFloat = descriptor.totalBytes == 16 && descriptor.element.float_ && !descriptor.element.bfloat && (descriptor.element.width == 32 || descriptor.element.width == 64);
	if (leaf == "fused_multiply_add" && operands.length == 3) {
		if (isNativeFloat)
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.floating.fusedMultiplyAddFloat, vScratchA, vScratchB, vScratchC))
				&& emitMove(emitter, target.register, vScratchA)
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.fusedMultiplyAdd), target);
	}
	if (leaf == "square_root" && operands.length == 1) {
		if (isNativeFloat)
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.floating.squareRootFloat, target.register, vScratchA))
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.squareRoot), target);
	}
	if (operands.length != 2) return failCompile(emitter, statement, "Mizu: binary vector op expects two operands", "pass two vectors of identical type");
	doir.core.std.vector.VectorBinaryOp binaryOp;
	binaryOp = doir.core.std.vector.VectorBinaryOp.add;
	if (auto nativeInst = selectNativeVectorBinary(leaf, descriptor, binaryOp))
		return emitSetVectorWidth(emitter, descriptor.element.width)
			&& emit(emitter, mizu.opcode.Opcode(nativeInst, target.register, vScratchA, vScratchB))
			&& commitDestination(emitter, target);
	return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.binary, cast(ubyte) binaryOp), target);
}

private bool emitVectorBitOrCompareOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor descriptor, maskDescriptor;
	if (operands.length < 2 || !describeEntityVector(emitter, operands[0], descriptor))
		return failCompile(emitter, statement, "Mizu: vector operation expects vector operands", "verify vector arguments");
	if (!describeEntityVector(emitter, statement, maskDescriptor)) maskDescriptor = descriptor;
	if (!loadOperand(emitter, operands[0], vScratchA)) return false;
	if (leaf == "select_bits" && operands.length == 3) {
		if (!loadOperand(emitter, operands[1], vScratchB) || !loadOperand(emitter, operands[2], vScratchC)) return false;
		if (descriptor.totalBytes == 16)
			return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.selectBits, vScratchA, vScratchB, vScratchC))
				&& emitMove(emitter, target.register, vScratchA)
				&& commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.selectBits), target);
	}
	if (leaf == "shift_left" || leaf == "shift_right" || leaf == "shift_left_would_overflow") {
		if (!loadOperand(emitter, operands[1], scratchA)) return false;
		if (descriptor.totalBytes == 16 && !descriptor.element.float_) {
			mizu.opcode.Instruction shiftInst = &mizu.instructions.vector.integer.shiftLeft;
			if (leaf == "shift_right")
				shiftInst = descriptor.element.signed ? &mizu.instructions.vector.integer.shiftRightArithmetic : &mizu.instructions.vector.integer.shiftRightLogical;
			else if (leaf == "shift_left_would_overflow")
				shiftInst = descriptor.element.signed ? &mizu.instructions.vector.integer.shiftLeftWouldOverflowSigned : &mizu.instructions.vector.integer.shiftLeftWouldOverflow;
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(shiftInst, target.register, vScratchA, scratchA))
				&& commitDestination(emitter, target);
		}
		if (leaf == "shift_left_would_overflow")
			return emitVectorSpecCall(emitter, VectorSpec(descriptor, maskDescriptor, VectorOpKind.overflow, cast(ubyte) doir.core.std.vector.VectorOverflowOp.shiftLeft), target);
		immutable dir = leaf == "shift_left" ? doir.core.std.vector.VectorShiftDirection.left : doir.core.std.vector.VectorShiftDirection.right;
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.shift, cast(ubyte) dir), target);
	}
	if (!loadOperand(emitter, operands[1], vScratchB)) return false;
	return emitVectorBinaryMaskOp(emitter, statement, leaf, descriptor, maskDescriptor, target);
}

private bool emitVectorBinaryMaskOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, ref const doir.core.std.vector.VectorDescriptor descriptor, ref const doir.core.std.vector.VectorDescriptor maskDescriptor, Destination target) {
	immutable bool is128 = descriptor.totalBytes == 16;
	immutable bool isNativeFloat = is128 && descriptor.element.float_ && !descriptor.element.bfloat && (descriptor.element.width == 32 || descriptor.element.width == 64);
	immutable bool isNativeInt = is128 && !descriptor.element.float_;
	if (leaf == "bitwise_and" || leaf == "bitwise_or" || leaf == "bitwise_xor") {
		immutable bitOp = leaf == "bitwise_and" ? doir.core.std.vector.VectorBitwiseOp.and_
			: (leaf == "bitwise_or" ? doir.core.std.vector.VectorBitwiseOp.or_ : doir.core.std.vector.VectorBitwiseOp.xor_);
		if (is128) {
			mizu.opcode.Instruction inst = leaf == "bitwise_and" ? &mizu.instructions.vector.integer.bitwiseAnd
				: (leaf == "bitwise_or" ? &mizu.instructions.vector.integer.bitwiseOr : &mizu.instructions.vector.integer.bitwiseXor);
			return emit(emitter, mizu.opcode.Opcode(inst, target.register, vScratchA, vScratchB)) && commitDestination(emitter, target);
		}
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, descriptor, VectorOpKind.bitwise, cast(ubyte) bitOp), target);
	}
	if (leaf == "is_equal" || leaf == "is_not_equal" || leaf == "is_less" || leaf == "is_greater" || leaf == "is_less_equal" || leaf == "is_greater_equal") {
		immutable cmpOp = leaf == "is_equal" ? doir.core.std.vector.VectorCompareOp.equal
			: (leaf == "is_not_equal" ? doir.core.std.vector.VectorCompareOp.notEqual
			: (leaf == "is_less" ? doir.core.std.vector.VectorCompareOp.less
			: (leaf == "is_greater" ? doir.core.std.vector.VectorCompareOp.greater
			: (leaf == "is_less_equal" ? doir.core.std.vector.VectorCompareOp.lessEqual : doir.core.std.vector.VectorCompareOp.greaterEqual))));
		return emitVectorCompare(emitter, descriptor, maskDescriptor, cmpOp, isNativeFloat, isNativeInt, target);
	}
	if (leaf == "add_would_overflow" || leaf == "subtract_would_overflow" || leaf == "multiply_would_overflow") {
		immutable ovOp = leaf == "add_would_overflow" ? doir.core.std.vector.VectorOverflowOp.add
			: (leaf == "subtract_would_overflow" ? doir.core.std.vector.VectorOverflowOp.subtract : doir.core.std.vector.VectorOverflowOp.multiply);
		if (isNativeInt) {
			mizu.opcode.Instruction inst = null;
			if (leaf == "add_would_overflow")
				inst = descriptor.element.signed ? &mizu.instructions.vector.integer.addWouldOverflowSigned : &mizu.instructions.vector.integer.addWouldOverflow;
			else if (leaf == "subtract_would_overflow")
				inst = descriptor.element.signed ? &mizu.instructions.vector.integer.subtractWouldOverflowSigned : &mizu.instructions.vector.integer.subtractWouldOverflow;
			else
				inst = descriptor.element.signed ? &mizu.instructions.vector.integer.multiplyWouldOverflowSigned : &mizu.instructions.vector.integer.multiplyWouldOverflow;
			return emitSetVectorWidth(emitter, descriptor.element.width)
				&& emit(emitter, mizu.opcode.Opcode(inst, target.register, vScratchA, vScratchB))
				&& commitDestination(emitter, target);
		}
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, maskDescriptor, VectorOpKind.overflow, cast(ubyte) ovOp), target);
	}
	return failCompile(emitter, statement, "Mizu: unknown std.vector operation", "use one of the standard std.vector primitives");
}

private bool emitVectorCompare(ref Emitter emitter, ref const doir.core.std.vector.VectorDescriptor descriptor, ref const doir.core.std.vector.VectorDescriptor maskDescriptor, doir.core.std.vector.VectorCompareOp cmpOp, bool isNativeFloat, bool isNativeInt, Destination target) {
	if (!isNativeFloat && !isNativeInt)
		return emitVectorSpecCall(emitter, VectorSpec(descriptor, maskDescriptor, VectorOpKind.compare, cast(ubyte) cmpOp), target);
	mizu.opcode.Instruction eqInst = isNativeFloat ? &mizu.instructions.vector.floating.setIfEqualFloat : &mizu.instructions.vector.integer.setIfEqual;
	mizu.opcode.Instruction ltInst = isNativeFloat ? &mizu.instructions.vector.floating.setIfLessFloat
		: (descriptor.element.signed ? &mizu.instructions.vector.integer.setIfLessSigned : &mizu.instructions.vector.integer.setIfLess);
	if (!emitSetVectorWidth(emitter, descriptor.element.width)) return false;
	final switch (cmpOp) with (doir.core.std.vector.VectorCompareOp) {
		case equal:
			return emit(emitter, mizu.opcode.Opcode(eqInst, target.register, vScratchA, vScratchB)) && commitDestination(emitter, target);
		case notEqual:
			return emit(emitter, mizu.opcode.Opcode(eqInst, target.register, vScratchA, vScratchB))
				&& emitLoadConst(emitter, scratchA, ulong.max)
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.splat, vScratchB, scratchA))
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.bitwiseXor, target.register, target.register, vScratchB))
				&& commitDestination(emitter, target);
		case less:
			return emit(emitter, mizu.opcode.Opcode(ltInst, target.register, vScratchA, vScratchB)) && commitDestination(emitter, target);
		case greater:
			return emit(emitter, mizu.opcode.Opcode(ltInst, target.register, vScratchB, vScratchA)) && commitDestination(emitter, target);
		case lessEqual:
			return emit(emitter, mizu.opcode.Opcode(ltInst, target.register, vScratchA, vScratchB))
				&& emit(emitter, mizu.opcode.Opcode(eqInst, vScratchA, vScratchA, vScratchB))
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.bitwiseOr, target.register, target.register, vScratchA))
				&& commitDestination(emitter, target);
		case greaterEqual:
			return emit(emitter, mizu.opcode.Opcode(ltInst, target.register, vScratchB, vScratchA))
				&& emit(emitter, mizu.opcode.Opcode(eqInst, vScratchA, vScratchA, vScratchB))
				&& emit(emitter, mizu.opcode.Opcode(&mizu.instructions.vector.integer.bitwiseOr, target.register, target.register, vScratchA))
				&& commitDestination(emitter, target);
	}
}

private mizu.opcode.Instruction selectNativePack(ref const doir.core.std.vector.VectorDescriptor sourceDesc, ref const doir.core.std.vector.VectorDescriptor targetDesc) {
	if (sourceDesc.totalBytes != 16 || targetDesc.totalBytes != 16 || !sourceDesc.element.float_ || !targetDesc.element.float_)
		return null;
	if (sourceDesc.element.width == 64 && targetDesc.element.width == 32) return &mizu.instructions.vector.floating.packF64ToF32;
	if (sourceDesc.element.width == 32 && targetDesc.element.width == 16 && !targetDesc.element.bfloat) return &mizu.instructions.vector.floating.packF32ToF16;
	if (sourceDesc.element.width == 32 && targetDesc.element.width == 16 && targetDesc.element.bfloat) return &mizu.instructions.vector.floating.packF32ToBF16;
	return null;
}

private mizu.opcode.Instruction selectNativePromote(ref const doir.core.std.vector.VectorDescriptor sourceDesc, ref const doir.core.std.vector.VectorDescriptor targetDesc) {
	if (sourceDesc.totalBytes != 16 || targetDesc.totalBytes != 16 || !sourceDesc.element.float_ || !targetDesc.element.float_)
		return null;
	if (sourceDesc.element.width == 32 && targetDesc.element.width == 64) return &mizu.instructions.vector.floating.promoteF32ToF64;
	if (sourceDesc.element.width == 16 && !sourceDesc.element.bfloat && targetDesc.element.width == 32) return &mizu.instructions.vector.floating.promoteF16ToF32;
	return null;
}

private bool emitVectorConvertOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] leaf, const(ecrs.registry.EntityId)[] operands, Destination target) {
	doir.core.std.vector.VectorDescriptor sourceDesc, targetDesc;
	if (!describeEntityVector(emitter, statement, targetDesc))
		return failCompile(emitter, statement, "Mizu: vector conversion expects a vector result type", "annotate the conversion with a std.types.vector type");
	if (leaf == "pack_lanes" && operands.length == 2 && describeEntityVector(emitter, operands[0], sourceDesc)) {
		if (!loadOperand(emitter, operands[0], vScratchA) || !loadOperand(emitter, operands[1], vScratchB)) return false;
		if (auto packInst = selectNativePack(sourceDesc, targetDesc))
			return emit(emitter, mizu.opcode.Opcode(packInst, target.register, vScratchA, vScratchB)) && commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(sourceDesc, targetDesc, VectorOpKind.packLanes), target);
	}
	if (operands.length != 1 || !describeEntityVector(emitter, operands[0], sourceDesc))
		return failCompile(emitter, statement, "Mizu: vector conversion expects one source vector operand", "pass one source std.types.vector value");
	if (!loadOperand(emitter, operands[0], vScratchA)) return false;
	if (leaf == "promote_lanes") {
		if (auto promoteInst = selectNativePromote(sourceDesc, targetDesc))
			return emit(emitter, mizu.opcode.Opcode(promoteInst, target.register, vScratchA)) && commitDestination(emitter, target);
		return emitVectorSpecCall(emitter, VectorSpec(sourceDesc, targetDesc, VectorOpKind.promoteLanes), target);
	}
	immutable bool canNativeConvert = sourceDesc.totalBytes == 16 && targetDesc.totalBytes == 16 && sourceDesc.element.width == targetDesc.element.width
		&& (sourceDesc.element.width == 32 || sourceDesc.element.width == 64) && sourceDesc.element.float_ != targetDesc.element.float_;
	if (canNativeConvert) {
		mizu.opcode.Instruction cvtInst = targetDesc.element.float_
			? (sourceDesc.element.signed ? &mizu.instructions.vector.floating.convertSignedToFloat : &mizu.instructions.vector.floating.convertToFloat)
			: (targetDesc.element.signed ? &mizu.instructions.vector.floating.convertSignedFromFloat : &mizu.instructions.vector.floating.convertFromFloat);
		return emitSetVectorWidth(emitter, sourceDesc.element.width)
			&& emit(emitter, mizu.opcode.Opcode(cvtInst, target.register, vScratchA))
			&& commitDestination(emitter, target);
	}
	return emitVectorSpecCall(emitter, VectorSpec(sourceDesc, targetDesc, VectorOpKind.convertLanes), target);
}


// --- branch patching and instruction selectors -------------------------------

private bool patchBranches(ref Emitter emitter) {
	auto code = fp.dynarray.slice(emitter.output.code);
	foreach (ref patch; fp.dynarray.slice(emitter.patches)) {
		size_t targetIndex = emitter.epilogueIndex;
		if (!patch.toEpilogue) {
			bool found = false;
			foreach (ref label; fp.dynarray.slice(emitter.labels))
				if (label.entity == patch.target) {
					targetIndex = label.opcodeIndex;
					found = true;
					break;
				}
			if (!found) return failCompile(emitter, patch.target, "Mizu: branch targets an unknown label", "verify every jump targets a placed label");
		}
		immutable delta = cast(ptrdiff_t) targetIndex - cast(ptrdiff_t) patch.opcodeIndex;
		if (patch.conditional) {
			if (delta < short.min || delta > short.max)
				return failCompile(emitter, patch.target, "Mizu: conditional branch offset exceeds 16-bit displacement", "split large functions into smaller helpers");
			code[patch.opcodeIndex] = mizu.opcode.setBranchImmediate(code[patch.opcodeIndex], cast(short) delta);
		} else {
			code[patch.opcodeIndex] = mizu.opcode.setImmediateSigned(code[patch.opcodeIndex], cast(int) delta);
		}
	}
	return true;
}

private mizu.opcode.Instruction fastUnsigned64Instruction(doir.core.primitives.Operation operation) {
	switch (operation) {
		case doir.core.primitives.Operation.add: return &mizu.instructions.core.add;
		case doir.core.primitives.Operation.subtract: return &mizu.instructions.core.subtract;
		case doir.core.primitives.Operation.multiply: return &mizu.instructions.core.multiply;
		case doir.core.primitives.Operation.bitwiseAnd: return &mizu.instructions.core.bitwiseAnd;
		case doir.core.primitives.Operation.bitwiseOr: return &mizu.instructions.core.bitwiseOr;
		case doir.core.primitives.Operation.bitwiseXor: return &mizu.instructions.core.bitwiseXor;
		case doir.core.primitives.Operation.isEqual: return &mizu.instructions.core.setIfEqual;
		case doir.core.primitives.Operation.isNotEqual: return &mizu.instructions.core.setIfNotEqual;
		case doir.core.primitives.Operation.isLess: return &mizu.instructions.core.setIfLess;
		default: return null;
	}
}

private mizu.opcode.Instruction pointerLoadInstruction(ulong width) {
	if (width <= 8) return &mizu.instructions.unsafe.pointerLoadU8;
	if (width <= 16) return &mizu.instructions.unsafe.pointerLoadU16;
	if (width <= 32) return &mizu.instructions.unsafe.pointerLoadU32;
	return &mizu.instructions.unsafe.pointerLoadU64;
}

private mizu.opcode.Instruction pointerStoreInstruction(ulong width) {
	if (width <= 8) return &mizu.instructions.unsafe.pointerStoreU8;
	if (width <= 16) return &mizu.instructions.unsafe.pointerStoreU16;
	if (width <= 32) return &mizu.instructions.unsafe.pointerStoreU32;
	return &mizu.instructions.unsafe.pointerStoreU64;
}

private mizu.opcode.Instruction stackLoadInstruction(ulong width) {
	if (width <= 8) return &mizu.instructions.core.stackLoadU8;
	if (width <= 16) return &mizu.instructions.core.stackLoadU16;
	if (width <= 32) return &mizu.instructions.core.stackLoadU32;
	return &mizu.instructions.core.stackLoadU64;
}

private mizu.opcode.Instruction stackStoreInstruction(ulong width) {
	if (width <= 8) return &mizu.instructions.core.stackStoreU8;
	if (width <= 16) return &mizu.instructions.core.stackStoreU16;
	if (width <= 32) return &mizu.instructions.core.stackStoreU32;
	return &mizu.instructions.core.stackStoreU64;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.semantics;

	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%8 : pointer_sized = 8\n\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tatomic_ordering : type = comptime_base_type(%8, %8)\n"
		~ "\tatomic_orderings : namespace = {\n\t\trelaxed : atomic_ordering = 0\n\t\tacquire : atomic_ordering = 1\n\t\trelease : atomic_ordering = 2\n\t\tacquire_release : atomic_ordering = 3\n\t\tsequentially_consistent : atomic_ordering = 4\n\t}\n"
		~ "\tpointer : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n\talways_comptime : (T: type) -> type\n\truntime_variadic : (T: type) -> type\n"
		~ "\tassembler : namespace = {\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu32 : alias = machine.u32\n\tu64 : alias = machine.u64\n\tu128 : alias = machine.u128\n\ti8 : alias = machine.i8\n\ti32 : alias = machine.i32\n\ti64 : alias = machine.i64\n\ti128 : alias = machine.i128\n\tf32 : alias = machine.f32\n\tf64 : alias = machine.f64\n\tf80 : alias = machine.f80\n"
		~ "\tpointer_sized : alias = machine.pointer_sized\n\tnull_terminated_string : type = compiler.pointer(u8)\n"
		~ "\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n"
		~ "\t\tentity : alias = compiler.entity\n"
		~ "\t\tentity_of_t : type = (T: deduced type, v: T) -> entity\n\t\t_ : type = compiler.always_comptime(entity_of_t)\n\t\tentity_of : entity_of_t\n"
		~ "\t\tfrom_entity_t : type = (e: entity) -> _\n\t\t_ : type = compiler.always_comptime(from_entity_t)\n\t\tfrom_entity : from_entity_t\n"
		~ "\t\ttypes : namespace = {\n\t\t\tfunction_pointer_t : type = (T: entity) -> entity\n\t\t\t_ : type = compiler.always_comptime(function_pointer_t)\n\t\t\tfunction_pointer : function_pointer_t\n"
		~ "\t\t\tset_alignment_bits_t : type = (T: entity, bits: pointer_sized) -> entity\n\t\t\t_ : type = compiler.always_comptime(set_alignment_bits_t)\n\t\t\tset_alignment_bits : set_alignment_bits_t\n\t\t}\n"
		~ "\t\tfunctions : namespace = {\n\t\t\tload_from_library_t : type = (lib: entity, sym: entity) -> entity\n\t\t\t_ : type = compiler.always_comptime(load_from_library_t)\n\t\t\tload_from_library : load_from_library_t\n\t\t}\n\t}\n"
		~ "\ttypes : namespace = {\n\t\tfunction_pointer_t : type = (T: type) -> type\n\t\t_ : type = compiler.always_comptime(function_pointer_t)\n\t\tfunction_pointer : function_pointer_t = {\n\t\t\tte : meta.entity = meta.entity_of(T)\n\t\t\te : meta.entity = meta.types.function_pointer(te)\n\t\t\tr : type = meta.from_entity(e)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n"
		~ "\t\tset_alignment_bits_t : type = (T: type, bits: pointer_sized) -> type\n\t\t_ : type = compiler.always_comptime(set_alignment_bits_t)\n\t\tset_alignment_bits : set_alignment_bits_t = {\n\t\t\tte : meta.entity = meta.entity_of(T)\n\t\t\te : meta.entity = meta.types.set_alignment_bits(te, bits)\n\t\t\tr : type = meta.from_entity(e)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n\t}\n"
		~ "\tlibrary : type = {}\n\t_ : type = compiler.always_comptime(library)\n"
		~ "\tload_library_t : type = (paths: pack) -> library\n\t_ : type = compiler.always_comptime(load_library_t)\n\tload_library : load_library_t\n"
		~ "\tfunctions : namespace = {\n"
		~ "\t\tload_from_library_t : type = (T: deduced type, lib: library, sym: T) -> T\n\t\t_ : type = compiler.always_comptime(load_from_library_t)\n\t\tload_from_library : load_from_library_t = {\n\t\t\tle : meta.entity = meta.entity_of(lib)\n\t\t\tse : meta.entity = meta.entity_of(sym)\n\t\t\toe : meta.entity = meta.functions.load_from_library(le, se)\n\t\t\tr : T = meta.from_entity(oe)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n"
		~ "\t\taddress_t : type = (T: deduced type, f: T) -> _\n\t\t_ : type = compiler.always_comptime(address_t)\n\t\taddress : address_t\n"
		~ "\t\tbind_arguments_t : type = (T: deduced type, f: T, args: pack) -> _\n\t\t_ : type = compiler.always_comptime(bind_arguments_t)\n\t\tbind_arguments : bind_arguments_t\n"
		~ "\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: deduced type, v: T) -> T\n\tsquare_root : (T: deduced type, v: T) -> T\n\treinterpret_bits : (T: deduced type, v: T) -> _\n"
		~ "\tbitwise_and : (T: deduced type, a: T, b: T) -> T\n\tbitwise_or : (T: deduced type, a: T, b: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n"
		~ "\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tsubtract : (T: deduced type, a: T, b: T) -> T\n\t\tmultiply : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tdivide : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tis_equal : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tmultiply : (T: deduced type, a: T, b: T) -> T\n\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t\tis_greater : (T: deduced type, a: T, b: T) -> u1\n\t}\n"
		~ "\tstatic : namespace = {\n\t\tallocate_t : type = (T: type, a: pointer_sized = 0) -> _\n\t\t_ : type = compiler.always_comptime(allocate_t)\n\t\tallocate : allocate_t\n\t\tfreeze_read_only_t : type = (T: deduced type, slot: T) -> T\n\t\t_ : type = compiler.always_comptime(freeze_read_only_t)\n\t\tfreeze_read_only : freeze_read_only_t\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type, a: pointer_sized = 0) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n"
		~ "\t\tload : (T: deduced type, p: T, alignment: pointer_sized = 0) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv, alignment: pointer_sized = 0) -> Tv\n"
		~ "\t\tload_volatile : (T: deduced type, p: T, alignment: pointer_sized = 0) -> _\n\t\tstore_volatile : (T: deduced type, Tv: deduced type, p: T, v: Tv, alignment: pointer_sized = 0) -> Tv\n"
		~ "\t}\n"
		~ "\tatomics : namespace = {\n"
		~ "\t\tordering : alias = compiler.atomic_ordering\n"
		~ "\t\trelaxed : alias = compiler.atomic_orderings.relaxed\n"
		~ "\t\tacquire : alias = compiler.atomic_orderings.acquire\n"
		~ "\t\trelease : alias = compiler.atomic_orderings.release\n"
		~ "\t\tacquire_release : alias = compiler.atomic_orderings.acquire_release\n"
		~ "\t\tsequentially_consistent : alias = compiler.atomic_orderings.sequentially_consistent\n"
		~ "\t\tfence : (order: ordering) -> void\n"
		~ "\t\tload : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, order: ordering) -> Tvalue\n"
		~ "\t\tstore : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\texchange : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\tcompare_exchange_strong : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, expected: Tptr, desired: Tvalue, s: ordering, f: ordering) -> u1\n"
		~ "\t\tcompare_exchange_128 : (Tptr: deduced type, Tword: deduced type, pointer: Tptr, expected: Tptr, dlo: Tword, dhi: Tword, s: ordering, f: ordering) -> u1\n"
		~ "\t\tfetch_add : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\tfetch_subtract : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\tfetch_and : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\tfetch_or : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t\tfetch_xor : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue, order: ordering) -> Tvalue\n"
		~ "\t}\n"
		~ "\tos : namespace = {\n"
		~ "\t\tmemory : namespace = {\n\t\t\tpage_size : () -> pointer_sized\n\t\t}\n"
		~ "\t\tprocess : namespace = {\n\t\t\texit : (code: u8) -> void\n\t\t}\n"
		~ "\t\theap : namespace = {\n"
		~ "\t\t\tallocate : (size: pointer_sized, alignment: pointer_sized) -> null_terminated_string\n"
		~ "\t\t\tfree : (p: null_terminated_string) -> void\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "\tnumbers : namespace = {\n\t\twiden : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t\ttruncate : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t\tfloat_convert : (Tout: deduced type, Tin: deduced type, v: Tin) -> Tout\n\t}\n"
		~ "\tvariadic : namespace = {\n"
		~ "\t\tlist : alias = machine.va_list\n"
		~ "\t\tavailable_t : type = () -> u1\n\t\t_ : type = compiler.always_comptime(available_t)\n\t\tavailable : available_t\n"
		~ "\t\tstart_t : type = (Tptr: deduced type, ap: Tptr) -> void\n\t\t_ : type = compiler.never_comptime(start_t)\n\t\tstart : start_t\n"
		~ "\t\targ_t : type = (T: deduced type, Tptr: deduced type, ap: Tptr) -> T\n\t\t_ : type = compiler.never_comptime(arg_t)\n\t\targ : arg_t\n"
		~ "\t\tcopy_t : type = (Tdst: deduced type, Tsrc: deduced type, dst: Tdst, src: Tsrc) -> void\n\t\t_ : type = compiler.never_comptime(copy_t)\n\t\tcopy : copy_t\n"
		~ "\t\tend_t : type = (Tptr: deduced type, ap: Tptr) -> void\n\t\t_ : type = compiler.never_comptime(end_t)\n\t\tend : end_t\n"
		~ "\t}\n"
		~ "\tdiagnostics : namespace = {\n\t\tassert : (c: u1, msg: null_terminated_string) -> void\n\t}\n}\n";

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

	private size_t zeroSlotResolver(void*, ecrs.registry.EntityId) { return 0; }
}

@system unittest { // recursive fibonacci, scalar if, floats, stack cells, and runtime diagnostics.assert execute cleanly in Mizu
	Fixture fixture;
	openFixture(fixture, "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "fib : (n: std.u64) -> std.u64 = {\n"
		~ "\tone_c : std.u64 = 1\n\ttwo_c : std.u64 = 2\n"
		~ "\tone : std.u64 = std.comptime_to_runtime(one_c)\n\ttwo : std.u64 = std.comptime_to_runtime(two_c)\n"
		~ "\tbase : std.u1 = std.integer.is_less_equal(n, one)\n"
		~ "\tbase_b : block = {\n\t\t_ : _ = std.block_result(n)\n\t}\n"
		~ "\trec_b : block = {\n"
		~ "\t\tn1 : std.u64 = std.integer.subtract(n, one)\n\t\tn2 : std.u64 = std.integer.subtract(n, two)\n"
		~ "\t\tf1 : std.u64 = fib(n1)\n\t\tf2 : std.u64 = fib(n2)\n"
		~ "\t\tsum : std.u64 = std.integer.add(f1, f2)\n\t\t_ : _ = std.block_result(sum)\n\t}\n"
		~ "\tout : std.u64 = std.if(base, base_b, rec_b)\n"
		~ "\t_ : _ = std.return(out)\n}\n"
		~ "check_sqrt : (x: std.f64, ok: std.u1) -> std.f64 = {\n"
		~ "\tmsg : std.null_terminated_string = \"expected positive\"\n"
		~ "\t_ : void = std.diagnostics.assert(ok, msg)\n"
		~ "\tr : std.f64 = std.square_root(x)\n"
		~ "\t_ : _ = std.return(r)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable fibEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];
	immutable sqrtEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[2];

	doir.core.lowering.LoweredFunction fibLowered, sqrtLowered;
	scope(exit) doir.core.lowering.free(fixture.store, fibLowered);
	scope(exit) doir.core.lowering.free(fixture.store, sqrtLowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, fibEntity, null, fibLowered) == doir.core.lowering.Lowered.done, "fib lowers");
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, sqrtEntity, null, sqrtLowered) == doir.core.lowering.Lowered.done, "check_sqrt lowers");

	const profile = doir.core.regalloc.mizuRegisterProfile();
	doir.core.regalloc.AllocationResult fibAlloc, sqrtAlloc;
	scope(exit) doir.core.regalloc.free(fibAlloc);
	scope(exit) doir.core.regalloc.free(sqrtAlloc);
	assert(doir.core.regalloc.allocate(fixture.evaluation, fibLowered, profile, fibAlloc), "fib allocates");
	assert(doir.core.regalloc.allocate(fixture.evaluation, sqrtLowered, profile, sqrtAlloc), "check_sqrt allocates");

	MizuRuntime runtime;
	scope(exit) free(runtime);
	MizuFunction fibCode, sqrtCode;
	scope(exit) free(fibCode);
	scope(exit) free(sqrtCode);
	assert(compileFunction(fixture.evaluation, fibLowered, fibAlloc, profile, runtime, &zeroSlotResolver, null, fibCode), "fib compiles to Mizu");
	assert(compileFunction(fixture.evaluation, sqrtLowered, sqrtAlloc, profile, runtime, null, null, sqrtCode), "check_sqrt compiles to Mizu");
	assert(fp.dynarray.pushBack(runtime.slots, entryOf(fibCode)), "registers fib slot 0");
	assert(fp.dynarray.pushBack(runtime.slots, entryOf(sqrtCode)), "registers check_sqrt slot 1");

	ulong fibResult;
	fibResult = 0;
	ulong[1] fibArg = [10];
	assert(executeSlot(runtime, 0, fibArg[], fibResult), "fib(10) executes cleanly in Mizu");
	assert(fibResult == 55, "fib(10) == 55");

	ulong[1] fib20Arg = [20];
	assert(executeSlot(runtime, 0, fib20Arg[], fibResult), "fib(20) executes cleanly without host stack overflow in Mizu");
	assert(fibResult == 6765, "fib(20) == 6765");

	double nine = 9.0;
	ulong nineBits = *(() @trusted => cast(ulong*) &nine)();
	ulong sqrtBits;
	sqrtBits = 0;
	ulong[2] okArgs = [nineBits, 1];
	assert(executeSlot(runtime, 1, okArgs[], sqrtBits), "check_sqrt(9.0, true) succeeds");
	assert(*(() @trusted => cast(double*) &sqrtBits)() == 3.0, "sqrt(9.0) == 3.0");

	ulong[2] badArgs = [nineBits, 0];
	assert(!executeSlot(runtime, 1, badArgs[], sqrtBits), "check_sqrt(9.0, false) traps cleanly on assertion");
	assert(runtime.failed, "runtime records failure");
	assert(runtime.failureMessage == "expected positive", "runtime preserves assertion message");
}

@system unittest { // baked-in Mizu engine drives doir.core.jit with lazy callee compilation on both native and WASI
	Fixture fixture;
	openFixture(fixture, "double_it : (x: std.u64) -> std.u64 = {\n\ts : std.u64 = std.integer.add(x, x)\n\t_ : _ = std.return(s)\n}\n"
		~ "quad : (x: std.u64) -> std.u64 = {\n\ta : std.u64 = double_it(x)\n\tb : std.u64 = double_it(a)\n\t_ : _ = std.return(b)\n}\n");
	scope(exit) closeFixture(fixture);

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	assert(doir.core.jit.compileNamed(jit, "quad"), "compiles quad with lazy callee slot on baked-in Mizu");
	immutable doubleEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	assert(ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, doubleEntity).lazyStub, "double_it starts lazy");

	ulong answer;
	answer = 0;
	ulong[1] callArgs = [11];
	assert(doir.core.jit.call(jit, "quad", callArgs[], answer), "calling quad triggers lazy compile of double_it in Mizu");
	assert(answer == 44, "quad(11) == 44");
	assert(!ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, doubleEntity).lazyStub, "double_it upgraded to compiled");
	doir.core.jit.validateInvariants(jit);
}

@system unittest { // mizu comptime mode enforces checked memory faults, std.os dispatch, and trapped process.exit identically to x64
	Fixture fixture;
	openFixture(fixture, "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "page : () -> std.pointer_sized = {\n\tp : std.pointer_sized = std.os.memory.page_size()\n\t_ : _ = std.return(p)\n}\n"
		~ "uaf : (sz: std.pointer_sized, al: std.pointer_sized) -> std.u8 = {\n"
		~ "\tp : std.null_terminated_string = std.os.heap.allocate(sz, al)\n\t_ : void = std.os.heap.free(p)\n"
		~ "\tv : std.u8 = std.pointers.load(p)\n\t_ : _ = std.return(v)\n}\n"
		~ "leak_slot : () -> u64_ptr = {\n\ts : u64_ptr = std.stack.allocate(std.u64)\n\t_ : _ = std.return(s)\n}\n"
		~ "dangling : () -> std.u64 = {\n\tp : u64_ptr = leak_slot()\n\tv : std.u64 = std.pointers.load(p)\n\t_ : _ = std.return(v)\n}\n"
		~ "trap_exit : (code: std.u8) -> std.u64 = {\n\t_ : void = std.os.process.exit(code)\n\tz : std.u64 = 99\n\t_ : _ = std.return(z)\n}\n");
	scope(exit) closeFixture(fixture);

	doir.core.std.memory.ComptimeMemory memory;
	scope(exit) doir.core.std.memory.free(memory);
	auto osCtx = doir.core.std.os.ComptimeOsContext(&memory);
	auto osTable = doir.core.std.os.comptimeOsTable(&osCtx);

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);

	doir.core.jit.JitComptimeConfig config;
	config.comptimeMode = true;
	config.comptimeMemory = &memory;
	config.osTable = &osTable;
	doir.core.jit.setComptimeConfig(jit, config);

	ulong answer;
	answer = 0;
	assert(doir.core.jit.call(jit, "page", null, answer), "std.os.memory.page_size succeeds on mizu");
	assert(answer > 0, "page_size is positive");

	ulong[2] heapArgs = [16, 8];
	assert(!doir.core.jit.call(jit, "uaf", heapArgs[], answer), "use-after-free traps cleanly on mizu");
	assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.memoryFault, "reports memoryFault on use-after-free");

	assert(!doir.core.jit.call(jit, "dangling", null, answer), "dangling stack pointer traps across return on mizu");
	assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.memoryFault, "reports memoryFault on dangling stack");

	ulong[1] exitArgs = [9];
	assert(!doir.core.jit.call(jit, "trap_exit", exitArgs[], answer), "std.os.process.exit traps cleanly on mizu");
	assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.exitCalled, "reports TrapCode.exitCalled");
	assert(osCtx.exitCalled, "ComptimeOsContext recorded exit");
	assert(osCtx.exitStatus == 9, "ComptimeOsContext captured status 9");
}

@system unittest { // Mizu libffi closures (addressOf), generic & native host callbacks, re-entrancy, and trap safety
	static struct CallbackState {
		doir.core.jit.Jit* jit = null;
		ulong bias = 0;
		bool forceTrap = false;
	}
	static extern(C) ulong nativeMulAdd(ulong left, ulong right, ulong extra) @nogc nothrow {
		return left * right + extra;
	}
	static extern(C) double nativeScale(double value, long factor) @nogc nothrow {
		return value * cast(double) factor;
	}
	static extern(C) bool hostBounce(
		void* raw,
		const(ulong)* argBits,
		const(doir.core.jit.ValueKind)* argKinds,
		size_t argCount,
		doir.core.jit.ValueKind returnKind,
		ulong* resultBits,
		doir.core.jit.TrapCode* outTrap,
		const(char)** outMsg,
		size_t* outMsgLen,
	) @nogc nothrow {
		auto state = cast(CallbackState*) raw;
		if (state.forceTrap) {
			static immutable char[12] reason = "custom fault";
			*outTrap = doir.core.jit.TrapCode.hookFailed;
			*outMsg = reason.ptr;
			*outMsgLen = reason.length;
			return false;
		}
		assert(argCount == 1, "host_bounce receives 1 argument");
		assert(argKinds[0] == doir.core.jit.ValueKind.u64, "host_bounce arg kind is u64");
		assert(returnKind == doir.core.jit.ValueKind.u64, "host_bounce return kind is u64");
		ulong[1] reArgs = [argBits[0]];
		ulong nested;
		nested = 0;
		assert(doir.core.jit.call(*state.jit, "double_it", reArgs[], nested), "re-entrant DOIR call inside host callback succeeds");
		*resultBits = nested + state.bias;
		return true;
	}

	Fixture fixture;
	openFixture(fixture,
		"host_mul_add : (a: std.u64, b: std.u64, c: std.u64) -> std.u64\n"
		~ "host_scale : (v: std.f64, k: std.i64) -> std.f64\n"
		~ "host_bounce : (x: std.u64) -> std.u64\n"
		~ "double_it : (x: std.u64) -> std.u64 = {\n\tret : std.u64 = std.integer.add(x, x)\n\t_ : _ = std.return(ret)\n}\n"
		~ "call_hosts : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tone : std.u64 = host_mul_add(a, b, a)\n"
		~ "\ttwo : std.u64 = host_bounce(one)\n"
		~ "\t_ : _ = std.return(two)\n}\n"
		~ "mix_float : (v: std.f64, k: std.i64) -> std.f64 = {\n"
		~ "\ts : std.f64 = host_scale(v, k)\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "bad_div : (a: std.u64, b: std.u64) -> std.u64 = {\n\tq : std.u64 = std.integer.divide(a, b)\n\t_ : _ = std.return(q)\n}\n");
	scope(exit) closeFixture(fixture);

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);

	CallbackState cbState = CallbackState(&jit, 5, false);
	assert(doir.core.jit.registerNativeFunction(jit, "host_mul_add", cast(void*) &nativeMulAdd), "registers native u64 callback");
	assert(doir.core.jit.registerNativeFunction(jit, "host_scale", cast(void*) &nativeScale), "registers native f64/i64 callback");
	assert(doir.core.jit.registerHostFunction(jit, "host_bounce", &hostBounce, &cbState), "registers generic re-entrant host callback");

	ulong answer;
	answer = 0;
	ulong[2] callArgs = [3, 4];
	// host_mul_add(3, 4, 3) == 15; host_bounce(15) -> double_it(15) + 5 == 35
	assert(doir.core.jit.call(jit, "call_hosts", callArgs[], answer), "calls DOIR invoking native + re-entrant generic callbacks");
	assert(answer == 35, "combined native + re-entrant callback result equals 35");

	double sample = 2.5;
	ulong[2] floatArgs = [*cast(ulong*) &sample, cast(ulong) 6L];
	assert(doir.core.jit.call(jit, "mix_float", floatArgs[], answer), "calls DOIR invoking native float callback");
	assert(*cast(double*) &answer == 15.0, "native float callback returned 15.0");

	cbState.forceTrap = true;
	assert(!doir.core.jit.call(jit, "call_hosts", callArgs[], answer), "generic callback failure traps cleanly");
	assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.hookFailed, "reports TrapCode.hookFailed from generic callback");
	assert(doir.core.jit.lastFailure(jit) == "custom fault", "preserves custom callback trap message");
	cbState.forceTrap = false;

	assert(doir.core.jit.compileNamed(jit, "bad_div"), "compiles bad_div for closure trap check");
	static if (!mizu.config.noLibFFI) {
		alias TwoU64Fn = extern(C) ulong function(ulong, ulong) @nogc nothrow;
		alias MixFloatFn = extern(C) double function(double, long) @nogc nothrow;
		const rawCallHosts = doir.core.jit.addressOf(jit, "call_hosts");
		assert(rawCallHosts !is null, "Mizu addressOf returns libffi closure on native hosts");
		auto directCallHosts = cast(TwoU64Fn) rawCallHosts;
		assert(directCallHosts(3, 4) == 35, "direct C-ABI call to Mizu closure returns 35");

		const rawMix = doir.core.jit.addressOf(jit, "mix_float");
		assert(rawMix !is null, "Mizu addressOf returns float libffi closure");
		auto directMix = cast(MixFloatFn) rawMix;
		assert(directMix(2.5, 6) == 15.0, "direct C-ABI float call to Mizu closure returns 15.0");

		const rawDiv = doir.core.jit.addressOf(jit, "bad_div");
		assert(rawDiv !is null, "Mizu addressOf returns bad_div closure");
		auto directDiv = cast(TwoU64Fn) rawDiv;
		assert(directDiv(10, 0) == 0, "trapping Mizu closure returns zero safely");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.undefinedOperation, "trapping Mizu closure records TrapCode.undefinedOperation");
	} else {
		assert(doir.core.jit.addressOf(jit, "call_hosts") is null, "Mizu addressOf returns null without libffi (WASI)");
	}
}

@system unittest { // MEM-Volatile & MEM-Atomic in baked-in Mizu JIT (8/64-bit atomics, 128-bit CAS, and EffectKind tagging)
	Fixture fixture;
	openFixture(fixture,
		"u8_ptr : type = compiler.pointer(std.u8)\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "probe_atomics : (p64: u64_ptr, p8: u8_ptr, p128: u64_ptr, exp128: u64_ptr) -> std.u64 = {\n"
		~ "\tc10 : std.u64 = 10\n\tc5 : std.u64 = 5\n\tc3 : std.u64 = 3\n\tc9 : std.u8 = 9\n\tc4 : std.u8 = 4\n"
		~ "\tr10 : std.u64 = std.comptime_to_runtime(c10)\n\tr5 : std.u64 = std.comptime_to_runtime(c5)\n\tr3 : std.u64 = std.comptime_to_runtime(c3)\n"
		~ "\tr9 : std.u8 = std.comptime_to_runtime(c9)\n\tr4 : std.u8 = std.comptime_to_runtime(c4)\n"
		~ "\t_ : std.u64 = std.pointers.store_volatile(p64, r10)\n"
		~ "\tv0 : std.u64 = std.pointers.load_volatile(p64)\n"
		~ "\t_ : void = std.atomics.fence(std.atomics.sequentially_consistent)\n"
		~ "\t_ : std.u64 = std.atomics.fetch_add(p64, r5, std.atomics.acquire_release)\n"
		~ "\t_ : std.u64 = std.atomics.fetch_subtract(p64, r3, std.atomics.relaxed)\n"
		~ "\t_ : std.u8 = std.atomics.store(p8, r9, std.atomics.release)\n"
		~ "\t_ : std.u8 = std.atomics.fetch_add(p8, r4, std.atomics.acquire_release)\n"
		~ "\tswapped : std.u1 = std.atomics.compare_exchange_128(p128, exp128, r10, r5, std.atomics.sequentially_consistent, std.atomics.acquire)\n"
		~ "\tv1 : std.u64 = std.atomics.load(p64, std.atomics.acquire)\n"
		~ "\tret : std.u64 = std.integer.add(v0, v1)\n"
		~ "\t_ : _ = std.return(ret)\n"
		~ "}\n");
	scope(exit) closeFixture(fixture);

	// Verify EffectKind.volatileIo and EffectKind.atomic on lowered IR statements.
	immutable probeFn = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[2];
	doir.core.lowering.LoweredFunction lowered;
	scope(exit) doir.core.lowering.free(fixture.store, lowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, probeFn, null, lowered) == doir.core.lowering.Lowered.done, "lowers probe_atomics");
	assert(doir.core.lowering.threadEffectOrder(fixture.evaluation, lowered), "threads effect edges");
	size_t volatileCount = 0;
	size_t atomicCount = 0;
	foreach (stmt; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related)) {
		if (const edge = ecrs.context.findComponent!(doir.core.components.lowering.EffectEdge)(fixture.store, stmt)) {
			if (edge.kind == doir.core.components.lowering.EffectKind.volatileIo) ++volatileCount;
			if (edge.kind == doir.core.components.lowering.EffectKind.atomic) ++atomicCount;
		}
	}
	assert(volatileCount == 2, "records EffectKind.volatileIo on volatile load and store");
	assert(atomicCount == 7, "records EffectKind.atomic on all atomic ops");

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong cell64;
	cell64 = 0;
	ubyte cell8;
	cell8 = 0;
	align(16) ulong[2] pair;
	pair[0] = 100;
	pair[1] = 200;
	align(16) ulong[2] expected;
	expected[0] = 100;
	expected[1] = 200;
	ulong[4] callArgs = [cast(ulong) cast(size_t) &cell64, cast(ulong) cast(size_t) &cell8, cast(ulong) cast(size_t) pair.ptr, cast(ulong) cast(size_t) expected.ptr];
	ulong answer;
	answer = 0;
	assert(doir.core.jit.call(jit, "probe_atomics", callArgs[], answer), "executes volatile and atomic ops in Mizu JIT");
	assert(answer == 22, "v0(10) + v1(10 + 5 - 3 = 12) == 22");
	assert(cell64 == 12, "64-bit atomic counter equals 12");
	assert(cell8 == 13, "8-bit atomic counter equals 13");
	assert(pair[0] == 10, "128-bit CAS updated low word to 10");
	assert(pair[1] == 5, "128-bit CAS updated high word to 5");
}

@system unittest { // FP-Bind, FP-Call, and O(1) direct & indirect B-Tail in baked-in Mizu JIT (also runs on WASI)
	Fixture fixture;
	openFixture(fixture,
		"affine : (k: std.u64, b: std.u64, x: std.u64) -> std.u64 = {\n"
		~ "\tp : std.u64 = std.integer.multiply(k, x)\n\ts : std.u64 = std.integer.add(p, b)\n\t_ : _ = std.return(s)\n}\n"
		~ "c3 : std.u64 = 3\nc7 : std.u64 = 7\n"
		~ "unary_t : type = (x: std.u64) -> std.u64\n"
		~ "unary_ptr : type = std.types.function_pointer(unary_t)\n"
		~ "affine_bound : _ = std.functions.bind_arguments(affine, c3, c7)\n"
		~ "even_sum : (n: std.u64, acc: std.u64) -> std.u64 = {\n"
		~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n"
		~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
		~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta1 : std.u64 = std.integer.add(acc, o)\n\t\t_ : _ = tail odd_sum(n1, a1)\n\t}\n"
		~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
		~ "odd_sum : (n: std.u64, acc: std.u64) -> std.u64 = {\n"
		~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc2 : std.u64 = 2\n"
		~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tt : std.u64 = std.comptime_to_runtime(c2)\n"
		~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
		~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta2 : std.u64 = std.integer.add(acc, t)\n\t\t_ : _ = tail even_sum(n1, a2)\n\t}\n"
		~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
		~ "hop_t : type = (n: std.u64, acc: std.u64, cur_raw: std.u64, next_raw: std.u64) -> std.u64\n"
		~ "hop_ptr : type = std.types.function_pointer(hop_t)\n"
		~ "hop_a : hop_t = {\n"
		~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc3v : std.u64 = 3\n"
		~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tthree : std.u64 = std.comptime_to_runtime(c3v)\n"
		~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
		~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta3 : std.u64 = std.integer.add(acc, three)\n"
		~ "\t\tcallee : hop_ptr = std.reinterpret_bits(next_raw)\n\t\t_ : _ = tail callee(n1, a3, next_raw, cur_raw)\n\t}\n"
		~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
		~ "hop_b : hop_t = {\n"
		~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc5v : std.u64 = 5\n"
		~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tfive : std.u64 = std.comptime_to_runtime(c5v)\n"
		~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
		~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta5 : std.u64 = std.integer.add(acc, five)\n"
		~ "\t\tcallee : hop_ptr = std.reinterpret_bits(next_raw)\n\t\t_ : _ = tail callee(n1, a5, next_raw, cur_raw)\n\t}\n"
		~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
		~ "probe_fp_tail : (x: std.u64, steps: std.u64) -> std.u64 = {\n"
		~ "\tc0 : std.u64 = 0\n\tz : std.u64 = std.comptime_to_runtime(c0)\n"
		~ "\tfp_ct : unary_ptr = std.functions.address(affine_bound)\n\tfp_rt : unary_ptr = std.comptime_to_runtime(fp_ct)\n"
		~ "\tb_val : std.u64 = fp_rt(x)\n"
		~ "\td_val : std.u64 = even_sum(steps, z)\n"
		~ "\tha_ct : hop_ptr = std.functions.address(hop_a)\n\thb_ct : hop_ptr = std.functions.address(hop_b)\n"
		~ "\tha_rt : hop_ptr = std.comptime_to_runtime(ha_ct)\n\thb_rt : hop_ptr = std.comptime_to_runtime(hb_ct)\n"
		~ "\tha_raw : std.u64 = std.reinterpret_bits(ha_rt)\n\thb_raw : std.u64 = std.reinterpret_bits(hb_rt)\n"
		~ "\ti_val : std.u64 = hop_a(steps, z, ha_raw, hb_raw)\n"
		~ "\ts1 : std.u64 = std.integer.add(b_val, d_val)\n\ttotal : std.u64 = std.integer.add(s1, i_val)\n\t_ : _ = std.return(total)\n}\n");
	scope(exit) closeFixture(fixture);

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong[2] callArgs = [10, 50_000];
	ulong answer;
	answer = 0;
	assert(doir.core.jit.call(jit, "probe_fp_tail", callArgs[], answer), "executes FP-Bind, FP-Call, and 50k direct+indirect tail calls in Mizu JIT");
	// 37 + (25000*1 + 25000*2 = 75000) + (25000*3 + 25000*5 = 200000) = 275037
	assert(answer == 275_037, "FP-Bind + direct/indirect O(1) tail recursion matches expected total");
}

@system unittest { // Explicit over-alignment on baked-in Mizu JIT aligns stack and static pointers at runtime
	Fixture fixture;
	openFixture(fixture,
		"S64 : type = {\n\ta : std.u8\n\tb : std.u32\n}\n"
		~ "c512 : std.pointer_sized = 512\n"
		~ "_ : type = std.types.set_alignment_bits(S64, c512)\n"
		~ "s64_ptr : type = compiler.pointer(S64)\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "c128 : std.pointer_sized = 128\n"
		~ "c256 : std.pointer_sized = 256\n"
		~ "g_al128 : u64_ptr = std.static.allocate(std.u64, c128)\n"
		~ "probe_align : (seed: std.u64) -> std.u64 = {\n"
		~ "\ts1 : s64_ptr = std.stack.allocate(S64)\n"
		~ "\ts2 : u64_ptr = std.stack.allocate(std.u64, c256)\n"
		~ "\t_ : std.u64 = std.pointers.store(s2, seed)\n"
		~ "\tv : std.u64 = std.pointers.load(s2)\n"
		~ "\tg : u64_ptr = std.comptime_to_runtime(g_al128)\n"
		~ "\ta1 : std.pointer_sized = std.reinterpret_bits(s1)\n"
		~ "\ta2 : std.pointer_sized = std.reinterpret_bits(s2)\n"
		~ "\ta3 : std.pointer_sized = std.reinterpret_bits(g)\n"
		~ "\tk63 : std.pointer_sized = 63\n\tk127 : std.pointer_sized = 127\n\tk255 : std.pointer_sized = 255\n"
		~ "\tm63 : std.pointer_sized = std.comptime_to_runtime(k63)\n"
		~ "\tm127 : std.pointer_sized = std.comptime_to_runtime(k127)\n"
		~ "\tm255 : std.pointer_sized = std.comptime_to_runtime(k255)\n"
		~ "\tr1 : std.pointer_sized = std.bitwise_and(a1, m63)\n"
		~ "\tr2 : std.pointer_sized = std.bitwise_and(a2, m255)\n"
		~ "\tr3 : std.pointer_sized = std.bitwise_and(a3, m127)\n"
		~ "\tbad0 : std.pointer_sized = std.bitwise_or(r1, r2)\n"
		~ "\tbad : std.pointer_sized = std.bitwise_or(bad0, r3)\n"
		~ "\tbad64 : std.u64 = std.reinterpret_bits(bad)\n"
		~ "\tout : std.u64 = std.integer.add(v, bad64)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n");
	scope(exit) closeFixture(fixture);
	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong result;
	result = 0;
	immutable ulong[1] arguments = [77];
	assert(doir.core.jit.call(jit, "probe_align", arguments[], result), "executes probe_align on baked-in Mizu JIT");
	assert(result == 77, "all stack (64B, 256B) and static (128B) pointers are aligned and load/store preserves 77");
}

version (linux)
@system unittest { // Extern global data bound with load_from_library resolves from libc at runtime in baked-in Mizu JIT
	Fixture fixture;
	openFixture(fixture,
		"void_ptr : type = compiler.pointer(std.u8)\n"
		~ "file_slot : type = compiler.pointer(void_ptr)\n"
		~ "libc_path : std.null_terminated_string = \"libc.so.6\"\n"
		~ "libc : std.library = std.load_library(libc_path)\n"
		~ "stdout : file_slot\n"
		~ "_ : file_slot = std.functions.load_from_library(libc, stdout)\n"
		~ "probe_stdout : () -> std.u64 = {\n"
		~ "\tslot : file_slot = std.comptime_to_runtime(stdout)\n"
		~ "\tfp_val : void_ptr = std.pointers.load(slot)\n"
		~ "\tbits : std.u64 = std.reinterpret_bits(fp_val)\n"
		~ "\t_ : _ = std.return(bits)\n"
		~ "}\n");
	scope(exit) closeFixture(fixture);
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "probe_stdout evaluates with zero diagnostics");
	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong result;
	result = 0;
	assert(doir.core.jit.call(jit, "probe_stdout", null, result), "executes probe_stdout on baked-in Mizu JIT");
	assert(result != 0, "resolved libc stdout FILE* is non-null");
}

@system unittest { // Baked-in Mizu JIT resolves frozen vtable function pointers and self-referential static pointers (`MEM-Static`, `O-Reloc`)
	Fixture fixture;
	openFixture(fixture,
		"bin_t : type = (a: std.u64, b: std.u64) -> std.u64\n"
		~ "bin_fp : type = std.types.function_pointer(bin_t)\n"
		~ "bin_fp_ptr : type = compiler.pointer(bin_fp)\n"
		~ "vt_add : bin_t = {\n"
		~ "\tsum : std.u64 = std.integer.add(a, b)\n"
		~ "\t_ : _ = std.return(sum)\n"
		~ "}\n"
		~ "vt_slot : bin_fp_ptr = std.static.allocate(bin_fp)\n"
		~ "fp_add : bin_fp = std.functions.address(vt_add)\n"
		~ "init_vt_t : type = (slot: bin_fp_ptr, fn_p: bin_fp) -> bin_fp_ptr\n"
		~ "_ : type = compiler.always_comptime(init_vt_t)\n"
		~ "init_vt : init_vt_t = {\n"
		~ "\t_ : bin_fp = std.pointers.store(slot, fn_p)\n"
		~ "\tfrozen : bin_fp_ptr = std.static.freeze_read_only(slot)\n"
		~ "\t_ : _ = std.return(frozen)\n"
		~ "}\n"
		~ "vt_ro : bin_fp_ptr = init_vt(vt_slot, fp_add)\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "u64_ptr_ptr : type = compiler.pointer(u64_ptr)\n"
		~ "self_slot : u64_ptr_ptr = std.static.allocate(u64_ptr)\n"
		~ "init_self_t : type = (s: u64_ptr_ptr) -> std.u64\n"
		~ "_ : type = compiler.always_comptime(init_self_t)\n"
		~ "init_self : init_self_t = {\n"
		~ "\traw : u64_ptr = std.reinterpret_bits(s)\n"
		~ "\t_ : u64_ptr = std.pointers.store(s, raw)\n"
		~ "\tok : std.u64 = 1\n"
		~ "\t_ : _ = std.return(ok)\n"
		~ "}\n"
		~ "_ : std.u64 = init_self(self_slot)\n"
		~ "probe_relocs : (x: std.u64, y: std.u64) -> std.u64 = {\n"
		~ "\tvt_rt : bin_fp_ptr = std.comptime_to_runtime(vt_ro)\n"
		~ "\tf : bin_fp = std.pointers.load(vt_rt)\n"
		~ "\tsum : std.u64 = f(x, y)\n"
		~ "\ts_rt : u64_ptr_ptr = std.comptime_to_runtime(self_slot)\n"
		~ "\tp_loaded : u64_ptr = std.pointers.load(s_rt)\n"
		~ "\ta0 : std.u64 = std.reinterpret_bits(s_rt)\n"
		~ "\ta1 : std.u64 = std.reinterpret_bits(p_loaded)\n"
		~ "\tdiff : std.u64 = std.integer.subtract(a0, a1)\n"
		~ "\tout : std.u64 = std.integer.add(sum, diff)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n");
	scope(exit) closeFixture(fixture);
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "probe_relocs evaluates cleanly");
	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong result;
	result = 0;
	immutable ulong[2] arguments = [17, 25];
	assert(doir.core.jit.call(jit, "probe_relocs", arguments[], result), "executes probe_relocs on Mizu JIT");
	assert(result == 42, "invokes frozen vtable fn pointer and resolves self-referential static pointer");
}

@system unittest { // Baked-in Mizu JIT executes runtime_variadic with >16 args, f32 promotion, va_copy, aggregate arg, and indirect variadic call (`F-Pack`)
	Fixture fixture;
	openFixture(fixture,
		"va_ptr : type = compiler.pointer(std.variadic.list)\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "Pair : type = {\n\ta : std.u64\n\tb : std.u64\n}\n"
		~ "Pair_ptr : type = compiler.pointer(Pair)\n"
		~ "f_pair_a : std.meta.entity = std.meta.entity_of(Pair.a)\n"
		~ "f_pair_b : std.meta.entity = std.meta.entity_of(Pair.b)\n"
		~ "avail : std.u1 = std.variadic.available()\n"
		~ "sum_t : type = (count: std.u64, rest: pack) -> std.u64\n"
		~ "_ : type = compiler.runtime_variadic(sum_t)\n"
		~ "sum_fp : type = std.types.function_pointer(sum_t)\n"
		~ "sum_var : sum_t = {\n"
		~ "\tap : va_ptr = std.stack.allocate(std.variadic.list)\n"
		~ "\tap2 : va_ptr = std.stack.allocate(std.variadic.list)\n"
		~ "\t_ : void = std.variadic.start(ap)\n"
		~ "\t_ : void = std.variadic.copy(ap2, ap)\n"
		~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n"
		~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n"
		~ "\ti_c : u64_ptr = std.stack.allocate(std.u64)\n\tacc_c : u64_ptr = std.stack.allocate(std.u64)\n"
		~ "\t_ : std.u64 = std.pointers.store(i_c, z)\n\t_ : std.u64 = std.pointers.store(acc_c, z)\n"
		~ "\tcond : block = {\n\t\ti : std.u64 = std.pointers.load(i_c)\n\t\tgo : std.u1 = std.integer.is_less(i, count)\n\t\t_ : _ = std.block_result(go)\n\t}\n"
		~ "\tbody : block = {\n"
		~ "\t\tv1 : std.u64 = std.variadic.arg(ap)\n\t\tv2 : std.u64 = std.variadic.arg(ap2)\n"
		~ "\t\tacc : std.u64 = std.pointers.load(acc_c)\n\t\ta1 : std.u64 = std.integer.add(acc, v1)\n\t\ta2 : std.u64 = std.integer.add(a1, v2)\n"
		~ "\t\t_ : std.u64 = std.pointers.store(acc_c, a2)\n"
		~ "\t\ti : std.u64 = std.pointers.load(i_c)\n\t\tni : std.u64 = std.integer.add(i, o)\n\t\t_ : std.u64 = std.pointers.store(i_c, ni)\n"
		~ "\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t}\n"
		~ "\t_ : void = std.while(cond, body)\n"
		~ "\t_ : void = std.variadic.end(ap2)\n\t_ : void = std.variadic.end(ap)\n"
		~ "\tout : std.u64 = std.pointers.load(acc_c)\n\t_ : _ = std.return(out)\n}\n"
		~ "mix_t : type = (tag: std.u64, rest: pack) -> std.u64\n"
		~ "_ : type = compiler.runtime_variadic(mix_t)\n"
		~ "mix_var : mix_t = {\n"
		~ "\tap : va_ptr = std.stack.allocate(std.variadic.list)\n"
		~ "\t_ : void = std.variadic.start(ap)\n"
		~ "\tfv : std.f32 = std.variadic.arg(ap)\n"
		~ "\tfv64 : std.f64 = std.numbers.float_convert(fv)\n"
		~ "\tf_int : std.u64 = std.numbers.float_convert(fv64)\n"
		~ "\tbv : std.i8 = std.variadic.arg(ap)\n"
		~ "\tb64 : std.i64 = std.numbers.widen(bv)\n"
		~ "\tbu : std.u64 = std.reinterpret_bits(b64)\n"
		~ "\tpv : Pair = std.variadic.arg(ap)\n"
		~ "\tps : Pair_ptr = std.stack.allocate(Pair)\n"
		~ "\t_ : Pair = std.pointers.store(ps, pv)\n"
		~ "\tps_raw : u64_ptr = std.reinterpret_bits(ps)\n"
		~ "\tpa : std.u64 = std.pointers.load(ps_raw)\n"
		~ "\t_ : void = std.variadic.end(ap)\n"
		~ "\ts0 : std.u64 = std.integer.add(tag, f_int)\n"
		~ "\ts1 : std.u64 = std.integer.add(s0, bu)\n"
		~ "\ts2 : std.u64 = std.integer.add(s1, pa)\n"
		~ "\t_ : _ = std.return(s2)\n}\n"
		~ "probe_variadic : () -> std.u64 = {\n"
		~ "\tc20 : std.u64 = 20\n\tn : std.u64 = std.comptime_to_runtime(c20)\n"
		~ "\tv1 : std.u64 = 1\n\tv2 : std.u64 = 2\n\tv3 : std.u64 = 3\n\tv4 : std.u64 = 4\n\tv5 : std.u64 = 5\n"
		~ "\tv6 : std.u64 = 6\n\tv7 : std.u64 = 7\n\tv8 : std.u64 = 8\n\tv9 : std.u64 = 9\n\tv10 : std.u64 = 10\n"
		~ "\tv11 : std.u64 = 11\n\tv12 : std.u64 = 12\n\tv13 : std.u64 = 13\n\tv14 : std.u64 = 14\n\tv15 : std.u64 = 15\n"
		~ "\tv16 : std.u64 = 16\n\tv17 : std.u64 = 17\n\tv18 : std.u64 = 18\n\tv19 : std.u64 = 19\n\tv20 : std.u64 = 20\n"
		~ "\tr1 : std.u64 = std.comptime_to_runtime(v1)\n\tr2 : std.u64 = std.comptime_to_runtime(v2)\n\tr3 : std.u64 = std.comptime_to_runtime(v3)\n\tr4 : std.u64 = std.comptime_to_runtime(v4)\n\tr5 : std.u64 = std.comptime_to_runtime(v5)\n"
		~ "\tr6 : std.u64 = std.comptime_to_runtime(v6)\n\tr7 : std.u64 = std.comptime_to_runtime(v7)\n\tr8 : std.u64 = std.comptime_to_runtime(v8)\n\tr9 : std.u64 = std.comptime_to_runtime(v9)\n\tr10 : std.u64 = std.comptime_to_runtime(v10)\n"
		~ "\tr11 : std.u64 = std.comptime_to_runtime(v11)\n\tr12 : std.u64 = std.comptime_to_runtime(v12)\n\tr13 : std.u64 = std.comptime_to_runtime(v13)\n\tr14 : std.u64 = std.comptime_to_runtime(v14)\n\tr15 : std.u64 = std.comptime_to_runtime(v15)\n"
		~ "\tr16 : std.u64 = std.comptime_to_runtime(v16)\n\tr17 : std.u64 = std.comptime_to_runtime(v17)\n\tr18 : std.u64 = std.comptime_to_runtime(v18)\n\tr19 : std.u64 = std.comptime_to_runtime(v19)\n\tr20 : std.u64 = std.comptime_to_runtime(v20)\n"
		~ "\td_sum : std.u64 = sum_var(n, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20)\n"
		~ "\tfp_ct : sum_fp = std.functions.address(sum_var)\n\tfp_rt : sum_fp = std.comptime_to_runtime(fp_ct)\n"
		~ "\tc3 : std.u64 = 3\n\tn3 : std.u64 = std.comptime_to_runtime(c3)\n"
		~ "\ti_sum : std.u64 = fp_rt(n3, r10, r20, r5)\n"
		~ "\tf3 : std.f32 = 7.0\n\trf : std.f32 = std.comptime_to_runtime(f3)\n"
		~ "\tb5 : std.i8 = 5\n\trb : std.i8 = std.comptime_to_runtime(b5)\n"
		~ "\tp_slot : Pair_ptr = std.stack.allocate(Pair)\n"
		~ "\tp_raw : u64_ptr = std.reinterpret_bits(p_slot)\n"
		~ "\tc100 : std.u64 = 100\n\tr100 : std.u64 = std.comptime_to_runtime(c100)\n"
		~ "\t_ : std.u64 = std.pointers.store(p_raw, r100)\n"
		~ "\tp_val : Pair = std.pointers.load(p_slot)\n"
		~ "\tm_sum : std.u64 = mix_var(n3, rf, rb, p_val)\n"
		~ "\tt0 : std.u64 = std.integer.add(d_sum, i_sum)\n"
		~ "\tt1 : std.u64 = std.integer.add(t0, m_sum)\n"
		~ "\t_ : _ = std.return(t1)\n}\n");
	scope(exit) closeFixture(fixture);
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "probe_variadic evaluates cleanly");
	immutable availEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[6];
	const availConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(fixture.store, availEntity);
	assert(availConst !is null, "std.variadic.available() folds at comptime");
	assert(availConst.bits == 1, "std.variadic.available() returns 1 on Mizu core machine");
	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong result;
	result = 0;
	assert(doir.core.jit.call(jit, "probe_variadic", null, result), "executes probe_variadic on baked-in Mizu JIT");
	// Expected total: 420 + 70 + 115 == 605.
	assert(result == 605, "20-arg variadic + va_copy + indirect call + f32 promotion + aggregate arg equals 605");
}

@system unittest { // Wide scalars (u128, i128, f80): arithmetic, precision beyond f64, conversions, calls, and variadics on Mizu JIT
	Fixture fixture;
	openFixture(fixture,
		"va_ptr : type = compiler.pointer(std.variadic.list)\n"
		~ "u128_ptr : type = compiler.pointer(std.u128)\n"
		~ "f80_ptr : type = compiler.pointer(std.f80)\n"
		~ "wide_add_fn : (a: std.u128, b: std.u128) -> std.u128 = {\n"
		~ "\ts : std.u128 = std.integer.add(a, b)\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "f80_fma_fn : (a: std.f80, b: std.f80, c: std.f80) -> std.f80 = {\n"
		~ "\tp : std.f80 = std.float.multiply(a, b)\n"
		~ "\ts : std.f80 = std.float.add(p, c)\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "wide_var_t : type = (tag: std.u64, rest: pack) -> std.u64\n"
		~ "_ : type = compiler.runtime_variadic(wide_var_t)\n"
		~ "wide_var : wide_var_t = {\n"
		~ "\tap : va_ptr = std.stack.allocate(std.variadic.list)\n"
		~ "\t_ : void = std.variadic.start(ap)\n"
		~ "\tu : std.u128 = std.variadic.arg(ap)\n"
		~ "\tf : std.f80 = std.variadic.arg(ap)\n"
		~ "\t_ : void = std.variadic.end(ap)\n"
		~ "\tlo : std.u64 = std.numbers.truncate(u)\n"
		~ "\tfi : std.u64 = std.numbers.float_convert(f)\n"
		~ "\ts0 : std.u64 = std.integer.add(tag, lo)\n"
		~ "\ts1 : std.u64 = std.integer.add(s0, fi)\n"
		~ "\t_ : _ = std.return(s1)\n}\n"
		~ "probe_wide : () -> std.u64 = {\n"
		~ "\tbig_a : std.u128 = 0x10000000000000005\n"
		~ "\tbig_b : std.u128 = 0x20000000000000007\n"
		~ "\tra : std.u128 = std.comptime_to_runtime(big_a)\n"
		~ "\trb : std.u128 = std.comptime_to_runtime(big_b)\n"
		~ "\tsum : std.u128 = wide_add_fn(ra, rb)\n"
		~ "\tdiv_c : std.u128 = 0x10000000000000000\n"
		~ "\trdiv : std.u128 = std.comptime_to_runtime(div_c)\n"
		~ "\thi : std.u128 = std.integer.divide(sum, rdiv)\n"
		~ "\thi64 : std.u64 = std.numbers.truncate(hi)\n"
		~ "\tlo64 : std.u64 = std.numbers.truncate(sum)\n"
		~ "\tone_c : std.f80 = 1.0\n"
		~ "\teps_c : std.f80 = 1.0e-18\n"
		~ "\tone_r : std.f80 = std.comptime_to_runtime(one_c)\n"
		~ "\teps_r : std.f80 = std.comptime_to_runtime(eps_c)\n"
		~ "\tf80_sum : std.f80 = f80_fma_fn(one_r, one_r, eps_r)\n"
		~ "\tprec_ok : std.u1 = std.float.is_greater(f80_sum, one_r)\n"
		~ "\tprec_u64 : std.u64 = std.numbers.widen(prec_ok)\n"
		~ "\tnine_c : std.f80 = 9.0\n"
		~ "\tnine_r : std.f80 = std.comptime_to_runtime(nine_c)\n"
		~ "\tsq : std.f80 = std.square_root(nine_r)\n"
		~ "\tctag : std.u64 = 100\n"
		~ "\trtag : std.u64 = std.comptime_to_runtime(ctag)\n"
		~ "\tvsum : std.u64 = wide_var(rtag, sum, sq)\n"
		~ "\ta0 : std.u64 = std.integer.add(hi64, lo64)\n"
		~ "\ta1 : std.u64 = std.integer.add(a0, prec_u64)\n"
		~ "\ta2 : std.u64 = std.integer.add(a1, vsum)\n"
		~ "\t_ : _ = std.return(a2)\n}\n");
	scope(exit) closeFixture(fixture);
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "probe_wide evaluates cleanly");
	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	ulong result;
	result = 0;
	assert(doir.core.jit.call(jit, "probe_wide", null, result), "executes probe_wide on baked-in Mizu JIT");
	// Expected: hi64(3) + lo64(12) + prec_ok(1) + wide_var(100 + 12 + 3) == 131.
	assert(result == 131, "u128 arithmetic/calls + f80 64-bit precision/sqrt + wide variadics equal 131");
}
