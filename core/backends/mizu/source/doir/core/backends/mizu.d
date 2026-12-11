/// Portable in-process Mizu bytecode fallback backend (`T-Intrinsic`, `H-Det`, `roadmap.md` Phase 8).
/// Lowers a flat standard-DOIR `LoweredFunction` and its `AllocationResult` directly into Mizu `Opcode` streams executed inside the host process, serving non-x86-64 hosts, `wasm32-wasi`, and differential verification against native x86-64.
/// Custom DOIRcore instructions are registered via `mizu.lookup.Lookup!(doir.core.mizu)` without touching `mizu.lookup.defaultLookup`.
///
/// Examples:
/// ---
/// static import mizu.lookup;
/// assert(CoreLookup.entryCount > mizu.lookup.defaultLookup.entryCount);
/// ---
module doir.core.backends.mizu;

static import diagnose;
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
static import ecrs.relation;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import mizu.instructions.core;
static import mizu.instructions.unsafe;
static import mizu.lookup;
static import mizu.opcode;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types and custom Mizu lookup -------------------------------------

/// Extended Mizu instruction lookup table adding DOIRcore's runtime instructions on top of `mizu.lookup.defaultLookup`.
alias CoreLookup = mizu.lookup.Lookup!(doir.core.backends.mizu);

/// Callback invoked by `doirIndirectCall` when a lazy callee slot has not been compiled yet (`L-Embed`).
alias LazyCompileCallback = bool function(void* context, size_t slot) @nogc nothrow;

/// Callback invoked by `doirHostHook` for runtime host hooks other than `std.diagnostics.assert` (`H-Hook`).
alias HostHookCallback = ulong function(void* context, const(char)[] path, ulong firstArg, ulong secondArg, ref bool failed) @nogc nothrow;

/// Callback invoked by `doirHostHook` for general multi-argument `compiler.*` and `HostServices` statements during comptime Mizu execution (`C-Interpret`, `H-Hook`).
alias StatementHookCallback = bool function(void* context, ecrs.registry.EntityId statement, const(ulong)* argBits, size_t argCount, ref ulong resultBits, ref bool isPending) @nogc nothrow;

/// Maximum arguments captured inline in one `HookSpec` for `StatementHookCallback`.
enum size_t maxHookArguments = 8;

/// Operand source category stored in `HookSpec.argKinds`.
enum HookArgKind : ubyte {
	constant, /// Compile-time 64-bit value stored in `argConsts`.
	register, /// Mizu physical register index stored in `argLocs`.
	spill, /// Byte offset from Mizu `stackPointer` stored in `argLocs`.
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
}

/// Immutable side-table descriptor executed by `doirPrimitive`.
struct PrimitiveSpec {
	ulong bitOffset = 0; /// Field bit offset for `loadFieldBits` and `storeFieldBits`.
	doir.core.primitives.Number leftNumber; /// Primary (or source) numeric descriptor.
	doir.core.primitives.Number rightNumber; /// Destination numeric descriptor for conversions.
	doir.core.primitives.Operation operation = doir.core.primitives.Operation.add; /// Operation for `evaluate` or `wouldOverflow`.
	PrimitiveKind kind = PrimitiveKind.evaluate; /// Kind of primitive action.
}

/// Category of one runtime host hook stored in `MizuRuntime.hooks`.
enum HookKind : ubyte {
	assertHook, /// Runtime `std.diagnostics.assert(cond, message)` check.
	customHook, /// Delegated to `MizuRuntime.hostCallback`.
	statementHook, /// Delegated to `MizuRuntime.statementCallback` with up to `maxHookArguments` live operands.
}

/// Immutable side-table descriptor executed by `doirHostHook`.
struct HookSpec {
	mixin ecrs.relation.Relates!"statement";
	const(char)[] path; /// Hook path below `std` or `compiler`.
	const(char)[] message; /// Comptime message string (e.g. for `diagnostics.assert`).
	HookKind kind = HookKind.customHook; /// Hook dispatch category.
	ubyte argCount = 0; /// Active argument slots in `argKinds`/`argLocs`/`argConsts` for `statementHook`.
	HookArgKind[maxHookArguments] argKinds; /// Source location kind for each argument.
	uint[maxHookArguments] argLocs; /// Register index or stack spill offset for each argument.
	ulong[maxHookArguments] argConsts; /// Constant bit pattern for `HookArgKind.constant` arguments.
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
	fp.dynarray.DynamicArray!HookSpec hooks; /// Host hook descriptors referenced by `doirHostHook`.
	LazyCompileCallback compileCallback = null; /// Invoked on first call to a null slot.
	void* compileContext = null; /// Opaque pointer forwarded to `compileCallback`.
	HostHookCallback hostCallback = null; /// Invoked for non-assert runtime host hooks.
	void* hostContext = null; /// Opaque pointer forwarded to `hostCallback`.
	StatementHookCallback statementCallback = null; /// Invoked for `statementHook` descriptors during comptime runs.
	void* statementContext = null; /// Opaque pointer forwarded to `statementCallback`.
	const(char)[] failureMessage; /// Trap or assertion failure message from the most recent execution.
	ulong deadline = 0; /// Optional Mizu deadline counter (`0` disables deadline checks).
	mizu.opcode.TrapCode lastTrapCode = mizu.opcode.TrapCode.none; /// VM trap code from the most recent execution.
	bool failed = false; /// True if the most recent execution trapped or failed an assertion.
	bool hookPending = false; /// True if `statementCallback` stopped execution with a pending result.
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
void free(ref MizuRuntime runtime) {
	fp.dynarray.free(runtime.slots);
	fp.dynarray.free(runtime.primitives);
	fp.dynarray.free(runtime.hooks);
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

private pragma(LDC_intrinsic, "llvm.sqrt.f32") float llvmSqrtF32(float value) @nogc nothrow;
private pragma(LDC_intrinsic, "llvm.sqrt.f64") double llvmSqrtF64(double value) @nogc nothrow;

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

	immutable offset = mizu.opcode.immediate(*programCounter);
	registers[programCounter.out_] = cast(ulong) cast(size_t)(stackPointer + offset);
	mixin(mizu.opcode.nextInstruction);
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
	immutable slot = mizu.opcode.immediate(*programCounter);
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) {
		if (runtime !is null) {
			runtime.failed = true;
			runtime.failureMessage = "Mizu indirect call slot out of range";
		}
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu indirect call slot out of range");
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	if (runtime.slots[slot] is null && runtime.compileCallback !is null)
		cast(void) runtime.compileCallback(runtime.compileContext, slot);
	const target = runtime.slots[slot];
	if (target is null) {
		runtime.failed = true;
		runtime.failureMessage = "Mizu lazy callee failed to compile";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu lazy callee failed to compile");
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	registers[mizu.opcode.Registers.ra] = cast(ulong) cast(size_t)(programCounter + 1);
	programCounter = cast(mizu.opcode.Opcode*) target - 1;
	mixin(mizu.opcode.nextInstruction);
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
	immutable index = mizu.opcode.immediate(*programCounter);
	if (runtime is null || index >= fp.dynarray.size(runtime.primitives)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu primitive descriptor out of range");
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	immutable spec = runtime.primitives[index];
	immutable answer = runPrimitiveSpec(spec, registers[scratchA], registers[scratchB]);
	if (answer.status != doir.core.primitives.Status.defined) {
		runtime.failed = true;
		runtime.failureMessage = answer.status == doir.core.primitives.Status.undefined ? "undefined primitive operation at runtime" : "unsupported primitive operation at runtime";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.divisionByZero, runtime.failureMessage);
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	if (programCounter.out_ != mizu.opcode.Registers.zero)
		registers[programCounter.out_] = answer.bits;
	mixin(mizu.opcode.nextInstruction);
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
	immutable index = mizu.opcode.immediate(*programCounter);
	if (runtime is null || index >= fp.dynarray.size(runtime.hooks)) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "Mizu host hook out of range");
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	const hook = runtime.hooks[index];
	if (hook.kind == HookKind.statementHook) {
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
					argBits[i] = *cast(const(ulong)*)(stackPointer + hook.argLocs[i]);
					break;
			}
		}
		ulong resultBits;
		resultBits = 0;
		bool isPending;
		isPending = false;
		if (runtime.statementCallback is null
			|| !runtime.statementCallback(runtime.statementContext, hook.statement, argBits.ptr, hook.argCount, resultBits, isPending)) {
			runtime.hookPending = isPending;
			runtime.failed = !isPending;
			return null;
		}
		if (programCounter.out_ != mizu.opcode.Registers.zero) registers[programCounter.out_] = resultBits;
		mixin(mizu.opcode.nextInstruction);
	}
	if (hook.kind == HookKind.assertHook) {
		if ((registers[scratchA] & 1) == 0) {
			runtime.failed = true;
			runtime.failureMessage = hook.message.length != 0 ? hook.message : "runtime assertion failed";
			mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
			return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
		}
		mixin(mizu.opcode.nextInstruction);
	}
	bool hookFailed;
	hookFailed = false;
	ulong resultBits = 0;
	if (runtime.hostCallback !is null)
		resultBits = runtime.hostCallback(runtime.hostContext, hook.path, registers[scratchA], registers[scratchB], hookFailed);
	if (hookFailed) {
		runtime.failed = true;
		runtime.failureMessage = "runtime host hook failed";
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, runtime.failureMessage);
		return mizu.opcode.trapHalt(programCounter, registers, environment, stackPointer);
	}
	if (programCounter.out_ != mizu.opcode.Registers.zero) registers[programCounter.out_] = resultBits;
	mixin(mizu.opcode.nextInstruction);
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
	runtime.failureMessage = null;
	if (arguments.length > 16 || slot >= fp.dynarray.size(runtime.slots)) {
		runtime.failed = true;
		runtime.failureMessage = "Mizu call arguments or slot out of range";
		return false;
	}
	mizu.opcode.Opcode[2] trampoline = [
		mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirIndirectCall), cast(uint) slot),
		mizu.opcode.Opcode(&mizu.instructions.core.halt),
	];
	mizu.opcode.RegistersAndStack environment;
	mizu.opcode.setupEnvironment(environment, trampoline[]);
	environment.errorHandler = &catchTrapHandler;
	environment.deadline = runtime.deadline;
	environment.memory[runtimeReg] = cast(ulong) cast(size_t) &runtime;
	foreach (i, value; arguments)
		environment.memory[mizu.opcode.Registers.a(i)] = value;
	cast(void) mizu.opcode.startFromEnvironment(trampoline[], environment);
	runtime.lastTrapCode = environment.trap.code;
	if (runtime.hookPending || runtime.failed || environment.trap.code != mizu.opcode.TrapCode.none) {
		if (!runtime.hookPending) runtime.failed = true;
		if (runtime.failureMessage.length == 0) runtime.failureMessage = environment.trap.message;
		return false;
	}
	result = environment.memory[mizu.opcode.Registers.a(0)];
	return true;
}


// --- JitBackendPlugin entry points -------------------------------------------

/// Returns the `JitBackendPlugin` descriptor for the portable in-process Mizu backend (suitable for static `doir.core.jit.registerBackend` natively and on `wasm32-wasi`).
///
/// Returns: Pointer to the immutable `mizu` `JitBackendPlugin` vtable.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// const plugin = mizuBackendPlugin();
/// assert(doir.core.jit.isValidPlugin(plugin));
/// assert(doir.core.jit.pluginName(plugin) == "mizu");
/// ---
const(doir.core.jit.JitBackendPlugin)* mizuBackendPlugin() {
	return &mizuPluginVtable;
}

version(DoirJitDynamicPlugin) {
	/// C-ABI dynamic plugin entry point exported by `libdoir-jit-mizu` for `doir.core.jit.loadBackendPlugin`.
	///
	/// Returns: Pointer to the immutable `mizu` `JitBackendPlugin` vtable.
	///
	/// Examples:
	/// ---
	/// version(DoirJitDynamicPlugin) assert(doir_jit_backend_v1() is mizuBackendPlugin());
	/// ---
	export extern(C) const(doir.core.jit.JitBackendPlugin)* doir_jit_backend_v1() {
		return &mizuPluginVtable;
	}
}

private struct MizuPluginState {
	MizuRuntime runtime;
	fp.dynarray.DynamicArray!MizuFunction functions;
	doir.core.jit.JitHostApi host;
}

// wrapper: C-ABI callback required by `JitBackendPlugin.supported`
private extern(C) bool mizuPluginSupported() { return true; }

private extern(C) bool mizuPluginRegisterProfile(size_t targetIndex, doir.core.regalloc.RegisterProfile* output) {
	if (output is null) return false;
	*output = doir.core.regalloc.mizuRegisterProfile(targetIndex);
	return true;
}

private bool mizuLazyForward(void* rawState, size_t slot) @trusted {
	auto state = cast(MizuPluginState*) rawState;
	if (state is null || state.host.compileLazy is null) return false;
	return state.host.compileLazy(state.host.hostContext, slot);
}

private extern(C) void* mizuPluginCreateRuntime(doir.core.jit.JitHostApi* hostApi) @trusted {
	if (hostApi is null) return null;
	if (hostApi.ecrsRegistry !is null) ecrs.registry.attachRegistry(hostApi.ecrsRegistry);
	auto state = cast(MizuPluginState*) fp.pointer.allocator(null, MizuPluginState.sizeof);
	if (state is null) return null;
	*state = MizuPluginState.init;
	state.host = *hostApi;
	state.runtime.compileCallback = &mizuLazyForward;
	state.runtime.compileContext = state;
	return state;
}

private extern(C) void mizuPluginDestroyRuntime(void* raw) @trusted {
	if (raw is null) return;
	auto state = cast(MizuPluginState*) raw;
	foreach (ref compiled; fp.dynarray.slice(state.functions))
		free(compiled);
	fp.dynarray.free(state.functions);
	free(state.runtime);
	cast(void) fp.pointer.allocator(state, 0);
}

private extern(C) size_t mizuPluginAllocateSlot(void* raw) @trusted {
	auto state = cast(MizuPluginState*) raw;
	if (state is null) return fp.pointer.notFound;
	immutable slot = fp.dynarray.size(state.runtime.slots);
	if (!fp.dynarray.pushBack(state.runtime.slots, cast(mizu.opcode.Opcode*) null)) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(state.functions, MizuFunction.init)) return fp.pointer.notFound;
	return slot;
}

private size_t mizuResolveHostSlot(void* rawHost, ecrs.registry.EntityId callSite) @trusted {
	auto host = cast(doir.core.jit.JitHostApi*) rawHost;
	if (host is null || host.resolveSlot is null) return fp.pointer.notFound;
	return host.resolveSlot(host.hostContext, callSite);
}

private extern(C) bool mizuPluginCompileSlot(
	void* raw,
	size_t slot,
	doir.core.evaluation.Evaluation* evaluation,
	const(doir.core.lowering.LoweredFunction)* lowered,
	const(doir.core.regalloc.AllocationResult)* allocation,
	const(doir.core.regalloc.RegisterProfile)* profile,
	doir.core.jit.JitCompiledSlot* output,
) @trusted {
	auto state = cast(MizuPluginState*) raw;
	if (state is null || evaluation is null || lowered is null || allocation is null || profile is null || output is null)
		return false;
	if (slot >= fp.dynarray.size(state.functions)) return false;
	MizuFunction compiled;
	if (!compileFunction(*evaluation, *lowered, *allocation, *profile, state.runtime, &mizuResolveHostSlot, &state.host, compiled))
		return false;
	free(state.functions[slot]);
	state.functions[slot] = compiled;
	state.runtime.slots[slot] = entryOf(state.functions[slot]);
	output.entry = null;
	output.codeSize = cast(uint) fp.dynarray.size(state.functions[slot].code);
	output.isNativeEntry = false;
	return true;
}

private extern(C) bool mizuPluginCallSlot(
	void* raw,
	size_t slot,
	const(ulong)* arguments,
	const(doir.core.regalloc.RegisterClass)*,
	size_t argumentCount,
	doir.core.regalloc.RegisterClass,
	ulong* result,
) @trusted {
	auto state = cast(MizuPluginState*) raw;
	if (state is null || result is null) return false;
	const argSlice = argumentCount == 0 ? null : arguments[0 .. argumentCount];
	return executeSlot(state.runtime, slot, argSlice, *result);
}

private extern(C) const(char)* mizuPluginLastFailure(const(void)* raw, size_t* length) @trusted {
	const state = cast(const(MizuPluginState)*) raw;
	if (state is null || state.runtime.failureMessage.length == 0) {
		if (length !is null) *length = 0;
		return null;
	}
	if (length !is null) *length = state.runtime.failureMessage.length;
	return state.runtime.failureMessage.ptr;
}

private static immutable doir.core.jit.JitBackendPlugin mizuPluginVtable = doir.core.jit.JitBackendPlugin(
	doir.core.jit.jitBackendAbiVersion,
	"mizu",
	&mizuPluginSupported,
	&mizuPluginRegisterProfile,
	&mizuPluginCreateRuntime,
	&mizuPluginDestroyRuntime,
	&mizuPluginAllocateSlot,
	null,
	&mizuPluginCompileSlot,
	&mizuPluginCallSlot,
	null,
	&mizuPluginLastFailure,
);


// --- primitive execution helpers ---------------------------------------------

private void catchTrapHandler(ref mizu.opcode.RegistersAndStack, mizu.opcode.Trap) {
	// Keeps traps non-fatal so `executeSlot` can return `false` cleanly.
}

private doir.core.primitives.Answer runPrimitiveSpec(ref const PrimitiveSpec spec, ulong leftBits, ulong rightBits) @trusted {
	final switch (spec.kind) {
		case PrimitiveKind.evaluate:
			return doir.core.primitives.evaluate(spec.operation, spec.leftNumber, leftBits, rightBits);
		case PrimitiveKind.convert:
			return doir.core.primitives.convert(spec.leftNumber, spec.rightNumber, leftBits);
		case PrimitiveKind.wouldOverflow:
			return doir.core.primitives.wouldOverflow(spec.operation, spec.leftNumber, leftBits, rightBits);
		case PrimitiveKind.wouldOverflowTruncate:
			immutable narrowed = doir.core.primitives.convert(spec.leftNumber, spec.rightNumber, leftBits);
			if (narrowed.status != doir.core.primitives.Status.defined) return narrowed;
			immutable widened = doir.core.primitives.convert(spec.rightNumber, spec.leftNumber, narrowed.bits);
			if (widened.status != doir.core.primitives.Status.defined) return widened;
			immutable masked = leftBits & doir.core.primitives.maskOf(spec.leftNumber.width);
			return doir.core.primitives.Answer(widened.bits != masked ? 1 : 0);
		case PrimitiveKind.squareRoot:
			return runSquareRoot(spec.leftNumber, leftBits);
		case PrimitiveKind.isInfinite:
			return runIsInfinite(spec.leftNumber, leftBits);
		case PrimitiveKind.isNotANumber:
			return runIsNaN(spec.leftNumber, leftBits);
		case PrimitiveKind.loadFieldBits:
			return doir.core.primitives.Answer(readFieldBits(cast(const(ubyte)*) cast(size_t) leftBits, spec.bitOffset, spec.leftNumber.width));
		case PrimitiveKind.storeFieldBits:
			writeFieldBits(cast(ubyte*) cast(size_t) leftBits, spec.bitOffset, spec.leftNumber.width, rightBits);
			return doir.core.primitives.Answer(rightBits & doir.core.primitives.maskOf(spec.leftNumber.width));
	}
}

private doir.core.primitives.Answer runSquareRoot(doir.core.primitives.Number number, ulong bits) @trusted {
	if (!number.float_) return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
	if (number.width == 32) {
		uint raw = cast(uint) bits;
		float result = llvmSqrtF32(*cast(float*) &raw);
		return doir.core.primitives.Answer(*cast(uint*) &result);
	}
	if (number.width == 64) {
		double result = llvmSqrtF64(*cast(double*) &bits);
		return doir.core.primitives.Answer(*cast(ulong*) &result);
	}
	return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
}

private doir.core.primitives.Answer runIsInfinite(doir.core.primitives.Number number, ulong bits) {
	if (!number.float_) return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
	if (number.width == 32) return doir.core.primitives.Answer((cast(uint) bits & 0x7FFF_FFFFu) == 0x7F80_0000u ? 1 : 0);
	if (number.width == 64) return doir.core.primitives.Answer((bits & 0x7FFF_FFFF_FFFF_FFFFUL) == 0x7FF0_0000_0000_0000UL ? 1 : 0);
	return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
}

private doir.core.primitives.Answer runIsNaN(doir.core.primitives.Number number, ulong bits) @trusted {
	if (!number.float_) return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
	if (number.width == 32) {
		uint raw = cast(uint) bits;
		float value = *cast(float*) &raw;
		return doir.core.primitives.Answer(value != value ? 1 : 0);
	}
	if (number.width == 64) {
		double value = *cast(double*) &bits;
		return doir.core.primitives.Answer(value != value ? 1 : 0);
	}
	return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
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
	mizu.opcode.Register[64] savedRegs;
	size_t savedCount = 0;
	uint totalFrameBytes = 0;
	size_t epilogueIndex = 0;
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
	if (target == source) return true;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.convertToU64, target, source));
}

private bool emitSpillLoad(ref Emitter emitter, mizu.opcode.Register target, uint offset) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackLoadU64, target, scratchC));
}

private bool emitSpillStore(ref Emitter emitter, mizu.opcode.Register valueReg, uint offset) {
	if (!emitLoadConst(emitter, scratchC, offset)) return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackStoreU64, mizu.opcode.Registers.zero, valueReg, scratchC));
}

private bool loadOperand(ref Emitter emitter, ecrs.registry.EntityId operand, mizu.opcode.Register targetReg) {
	auto store = emitter.evaluation.store;
	if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
			return emitMove(emitter, targetReg, cast(mizu.opcode.Register) phys.value);
		return emitSpillLoad(emitter, targetReg, phys.value);
	}
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) {
		immutable bits = constant.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) constant.entity : constant.bits;
		return emitLoadConst(emitter, targetReg, bits);
	}
	return emitLoadConst(emitter, targetReg, 0);
}

private Destination destinationOf(ref Emitter emitter, ecrs.registry.EntityId statement) {
	const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*emitter.evaluation.store, statement, emitter.profile.targetIndex);
	if (phys is null) return Destination.init;
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
		return Destination(0, cast(mizu.opcode.Register) phys.value, false);
	return Destination(phys.value, scratchA, true);
}

private bool commitDestination(ref Emitter emitter, Destination destination) {
	if (!destination.isSpilled) return true;
	return emitSpillStore(emitter, destination.register, destination.spillOffset);
}


// --- prologue, epilogue, and parallel register moves -------------------------

private void collectSavedRegs(ref Emitter emitter) {
	emitter.savedCount = 0;
	foreach (uint reg; 0 .. doir.core.regalloc.maxPhysicalRegs) {
		if (doir.core.regalloc.hasMaskBit(emitter.allocation.usedCalleeSavedMask, reg))
			emitter.savedRegs[emitter.savedCount++] = cast(mizu.opcode.Register) reg;
	}
	// Reserve space for local frame + saved callee-saved regs + saved return address `ra`.
	immutable saveBytes = cast(uint) ((emitter.savedCount + 1) * 8);
	emitter.totalFrameBytes = emitter.allocation.stackFrameBytes + saveBytes;
}

private bool emitParallelRegMoves(ref Emitter emitter, mizu.opcode.Register[] sources, mizu.opcode.Register[] destinations) {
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
			if (!emitMove(emitter, scratchC, sources[i])) return false;
			immutable broken = sources[i];
			foreach (j; 0 .. count)
				if (!done[j] && sources[j] == broken) sources[j] = scratchC;
			break;
		}
	}
	return true;
}

private bool emitPrologue(ref Emitter emitter) {
	if (emitter.totalFrameBytes > 0)
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.stackPushImmediate), emitter.totalFrameBytes)))
			return false;
	uint cursor = emitter.allocation.stackFrameBytes;
	if (!emitSpillStore(emitter, mizu.opcode.Registers.ra, cursor)) return false;
	cursor += 8;
	foreach (i; 0 .. emitter.savedCount) {
		if (!emitSpillStore(emitter, emitter.savedRegs[i], cursor)) return false;
		cursor += 8;
	}
	// Move incoming parameters from `a0..a(K-1)` into their allocated physical homes.
	auto store = emitter.evaluation.store;
	mizu.opcode.Register[16] regSources, regDests;
	size_t regMoveCount = 0;
	foreach (i, parameter; fp.dynarray.slice(emitter.lowered.parameters)) {
		if (i >= 16) break;
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, parameter, emitter.profile.targetIndex);
		if (phys is null) continue;
		immutable incoming = mizu.opcode.Registers.a(i);
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			if (!emitSpillStore(emitter, incoming, phys.value)) return false;
		} else {
			regSources[regMoveCount] = incoming;
			regDests[regMoveCount] = cast(mizu.opcode.Register) phys.value;
			++regMoveCount;
		}
	}
	return emitParallelRegMoves(emitter, regSources[0 .. regMoveCount], regDests[0 .. regMoveCount]);
}

private bool emitEpilogue(ref Emitter emitter) {
	emitter.epilogueIndex = fp.dynarray.size(emitter.output.code);
	uint cursor = emitter.allocation.stackFrameBytes;
	if (!emitSpillLoad(emitter, mizu.opcode.Registers.ra, cursor)) return false;
	cursor += 8;
	foreach (i; 0 .. emitter.savedCount) {
		if (!emitSpillLoad(emitter, emitter.savedRegs[i], cursor)) return false;
		cursor += 8;
	}
	if (emitter.totalFrameBytes > 0)
		if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.stackPopImmediate), emitter.totalFrameBytes)))
			return false;
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpTo, mizu.opcode.Registers.zero, mizu.opcode.Registers.ra));
}


// --- statement emission ------------------------------------------------------

private bool emitStatement(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
	char[256] buffer;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(*emitter.evaluation, callee, buffer);
	const builtin = doir.core.profile.builtinPath(*emitter.evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register") return true;
	if (builtin.length != 0 && emitter.runtime.statementCallback !is null)
		return emitStatementHookCall(emitter, statement, builtin);
	if (path == "place_label") return emitPlaceLabel(emitter, statement);
	if (path == "jump_to" || path == "jump_to_if") return emitJump(emitter, statement, path == "jump_to_if");
	if (path == "return") return emitReturn(emitter, statement);
	if (path == "halt") return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.halt));
	if (path == "comptime_to_runtime") return emitComptimeToRuntime(emitter, statement);
	if (path == "copy" || path == "reinterpret_bits") return emitCopyOrReinterpret(emitter, statement, path == "copy");
	if (fp.string.startsWith(path, "stack.")) return emitStackOp(emitter, statement, path);
	if (fp.string.startsWith(path, "pointers.") || path == "types.field_pointer") return emitPointerOp(emitter, statement, path);
	if (path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert" || path == "would_overflow.truncate")
		return emitConversionOp(emitter, statement, path);
	if (path == "square_root" || path == "is_infinite" || path == "is_not_a_number")
		return emitFloatQueryOp(emitter, statement, path);
	if (fp.string.startsWith(path, "would_overflow.")) return emitOverflowOp(emitter, statement, path);
	if (!doir.core.regalloc.operationOf(path).isNull) return emitNumericOp(emitter, statement, path);
	if (path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null) {
		if (emitter.runtime.statementCallback !is null)
			return emitStatementHookCall(emitter, statement, path);
		return emitHostHookCall(emitter, statement, path);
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

private bool emitReturn(ref Emitter emitter, ecrs.registry.EntityId statement) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadOperand(emitter, inputs.related[0], mizu.opcode.Registers.a(0))) return false;
	} else {
		if (!emitLoadConst(emitter, mizu.opcode.Registers.a(0), 0)) return false;
	}
	immutable patchIndex = fp.dynarray.size(emitter.output.code);
	if (!fp.dynarray.pushBack(emitter.patches, BranchPatch(ecrs.registry.invalidEntity, patchIndex, false, true))) return refuse(emitter);
	return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.jumpRelativeImmediate, mizu.opcode.Registers.zero));
}

private bool emitComptimeToRuntime(ref Emitter emitter, ecrs.registry.EntityId statement) {
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	ulong bits = 0;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*emitter.evaluation.store, inputs.related[0]);
		if (constant !is null)
			bits = constant.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) constant.entity : constant.bits;
	}
	return emitLoadConst(emitter, target.register, bits) && commitDestination(emitter, target);
}

private bool emitCopyOrReinterpret(ref Emitter emitter, ecrs.registry.EntityId statement, bool isCopy) {
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	immutable valueIndex = isCopy ? 1 : 0;
	if (inputs is null || fp.dynarray.size(inputs.related) <= valueIndex) return false;
	return loadOperand(emitter, inputs.related[valueIndex], target.register) && commitDestination(emitter, target);
}


// --- stack and pointer emission ----------------------------------------------

private bool emitStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	if (path == "stack.allocate") {
		immutable offset = doir.core.regalloc.stackOffsetOf(*emitter.allocation, statement);
		if (offset == uint.max) return failCompile(emitter, statement, "Mizu: missing stack slot for stack.allocate", "run register allocation before Mizu emission");
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, target.register), offset))
			&& commitDestination(emitter, target);
	}
	if (path == "stack.top")
		return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, target.register), 0))
			&& commitDestination(emitter, target);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (path == "stack.load" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		immutable loadInst = stackLoadInstruction(width);
		return emit(emitter, mizu.opcode.Opcode(loadInst, target.register, scratchA)) && commitDestination(emitter, target);
	}
	if (path == "stack.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[1], scratchB)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, inputs.related[0]);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		immutable storeInst = stackStoreInstruction(width);
		return emit(emitter, mizu.opcode.Opcode(storeInst, target.register, scratchA, scratchB)) && commitDestination(emitter, target);
	}
	if (path == "stack.push" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (emitter.runtime.statementCallback !is null)
			return failCompile(emitter, statement, "MEM-Stack: dynamic stack.push is not yet checked on the Mizu comptime host", "use stack.allocate for comptime stack storage");
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackPush, mizu.opcode.Registers.zero, scratchA))
			&& emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, target.register), 0))
			&& commitDestination(emitter, target);
	}
	if (path == "stack.pop" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (emitter.runtime.statementCallback !is null)
			return failCompile(emitter, statement, "MEM-Stack: dynamic stack.pop is not yet checked on the Mizu comptime host", "use stack.allocate for comptime stack storage");
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.stackPop, mizu.opcode.Registers.zero, scratchA))
			&& emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirStackAddress, target.register), 0))
			&& commitDestination(emitter, target);
	}
	return failCompile(emitter, statement, "Mizu: unsupported stack operation", "use stack.allocate, top, load, store, push, or pop");
}

private bool emitPointerOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (path == "pointers.null")
		return emitLoadConst(emitter, target.register, 0) && commitDestination(emitter, target);
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const ptrConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
		if (ptrConst !is null && (ptrConst.kind == doir.core.components.semantics.ComptimeKind.bytes || ptrConst.kind == doir.core.components.semantics.ComptimeKind.staticPointer))
			return failCompile(emitter, statement, "MEM-String: comptime byte string or static slot handle cannot be dereferenced as a raw pointer", "pass a runtime pointer or inspect comptime bytes through compiler builtins");
	}
	if (path == "pointers.is_null" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		return emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.setIfEqual, target.register, scratchA, mizu.opcode.Registers.zero))
			&& commitDestination(emitter, target);
	}
	if (path == "pointers.load" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		if (!emit(emitter, mizu.opcode.Opcode(pointerLoadInstruction(width), target.register, scratchA))) return false;
		if (width == 1) {
			if (!emitLoadConst(emitter, scratchB, 1) || !emit(emitter, mizu.opcode.Opcode(&mizu.instructions.core.bitwiseAnd, target.register, target.register, scratchB)))
				return false;
		}
		return commitDestination(emitter, target);
	}
	if (path == "pointers.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[1], scratchB)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[1]);
		immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
		return emit(emitter, mizu.opcode.Opcode(pointerStoreInstruction(width), target.register, scratchB, scratchA))
			&& commitDestination(emitter, target);
	}
	return emitPointerArithmeticOrField(emitter, statement, path, target);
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
	if (path == "pointers.load_field") {
		if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.loadFieldBits;
		spec.bitOffset = layout.bitOffset;
		spec.leftNumber = layout.number;
		return emitPrimitiveCall(emitter, spec, target);
	}
	if (path == "pointers.store_field" && fp.dynarray.size(inputs.related) >= 3) {
		if (!loadOperand(emitter, inputs.related[0], scratchA) || !loadOperand(emitter, inputs.related[2], scratchB)) return false;
		PrimitiveSpec spec;
		spec.kind = PrimitiveKind.storeFieldBits;
		spec.bitOffset = layout.bitOffset;
		spec.leftNumber = layout.number;
		return emitPrimitiveCall(emitter, spec, target);
	}
	return failCompile(emitter, statement, "Mizu: unsupported pointer field operation", "use field_pointer, load_field, or store_field");
}


// --- arithmetic, conversions, overflow, hooks, and calls ---------------------

private bool emitPrimitiveCall(ref Emitter emitter, PrimitiveSpec spec, Destination target) {
	immutable specIndex = cast(uint) fp.dynarray.size(emitter.runtime.primitives);
	if (!fp.dynarray.pushBack(emitter.runtime.primitives, spec)) return refuse(emitter);
	return emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirPrimitive, target.register), specIndex))
		&& commitDestination(emitter, target);
}

private bool emitNumericOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable number = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	immutable operation = doir.core.regalloc.operationOf(path).get;
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	// Fast path native 64-bit unsigned/bitwise ops directly on Mizu instructions.
	if (!number.float_ && number.width == 64 && !number.signed && fp.dynarray.size(inputs.related) >= 2) {
		if (auto fast = fastUnsigned64Instruction(operation))
			return emit(emitter, mizu.opcode.Opcode(fast, target.register, scratchA, scratchB)) && commitDestination(emitter, target);
	}
	PrimitiveSpec spec;
	spec.kind = PrimitiveKind.evaluate;
	spec.operation = operation;
	spec.leftNumber = number;
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitConversionOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	const toType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	PrimitiveSpec spec;
	spec.kind = path == "would_overflow.truncate" ? PrimitiveKind.wouldOverflowTruncate : PrimitiveKind.convert;
	spec.leftNumber = fromType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type);
	spec.rightNumber = toType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, toType.type);
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitFloatQueryOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	PrimitiveSpec spec;
	if (path == "square_root") spec.kind = PrimitiveKind.squareRoot;
	else if (path == "is_infinite") spec.kind = PrimitiveKind.isInfinite;
	else spec.kind = PrimitiveKind.isNotANumber;
	spec.leftNumber = fromType is null ? doir.core.primitives.Number(64, false, true) : doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type);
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
	if (!loadOperand(emitter, inputs.related[0], scratchA)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadOperand(emitter, inputs.related[1], scratchB)) return false;
	PrimitiveSpec spec;
	spec.kind = PrimitiveKind.wouldOverflow;
	spec.operation = operation.get;
	spec.leftNumber = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	return emitPrimitiveCall(emitter, spec, target);
}

private bool emitStatementHookCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length > maxHookArguments)
		return failCompile(emitter, statement, "Mizu: host or compiler call exceeds maximum hook arguments", "pass at most eight arguments");
	HookSpec spec;
	spec.statement = statement;
	spec.path = path;
	spec.kind = HookKind.statementHook;
	spec.argCount = cast(ubyte) operands.length;
	foreach (i, operand; operands) {
		if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
			spec.argKinds[i] = phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register ? HookArgKind.register : HookArgKind.spill;
			spec.argLocs[i] = phys.value;
		} else if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = constant.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) constant.entity : constant.bits;
		} else {
			spec.argKinds[i] = HookArgKind.constant;
			spec.argConsts[i] = 0;
		}
	}
	immutable hookIndex = cast(uint) fp.dynarray.size(emitter.runtime.hooks);
	if (!fp.dynarray.pushBack(emitter.runtime.hooks, spec)) return refuse(emitter);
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

private bool emitDirectCall(ref Emitter emitter, ecrs.registry.EntityId statement) {
	if (emitter.resolveSlot is null)
		return failCompile(emitter, statement, "Mizu: direct call has no slot resolver", "provide a SlotResolver when compiling functions with callees");
	immutable slot = emitter.resolveSlot(emitter.slotContext, statement);
	if (slot == fp.pointer.notFound)
		return failCompile(emitter, statement, "Mizu: direct callee slot could not be resolved", "register every direct callee in the JIT slot table");
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs !is null) {
		const arguments = fp.dynarray.slice(inputs.related);
		mizu.opcode.Register[16] regSources, regDests;
		size_t regMoveCount = 0;
		foreach (i, argument; arguments) {
			const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, argument, emitter.profile.targetIndex);
			if (phys !is null && phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
				regSources[regMoveCount] = cast(mizu.opcode.Register) phys.value;
				regDests[regMoveCount] = mizu.opcode.Registers.a(i);
				++regMoveCount;
			}
		}
		if (!emitParallelRegMoves(emitter, regSources[0 .. regMoveCount], regDests[0 .. regMoveCount])) return false;
		foreach (i, argument; arguments) {
			const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, argument, emitter.profile.targetIndex);
			if (phys is null || phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
				if (!loadOperand(emitter, argument, mizu.opcode.Registers.a(i))) return false;
		}
	}
	if (!emit(emitter, mizu.opcode.setImmediate(mizu.opcode.Opcode(&doirIndirectCall), cast(uint) slot))) return false;
	immutable target = destinationOf(emitter, statement);
	if (target.register == mizu.opcode.Registers.zero) return true;
	return emitMove(emitter, target.register, mizu.opcode.Registers.a(0)) && commitDestination(emitter, target);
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
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tpointer : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n"
		~ "\tassembler : namespace = {\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu64 : alias = machine.u64\n\ti64 : alias = machine.i64\n\tf64 : alias = machine.f64\n"
		~ "\tpointer_sized : alias = machine.pointer_sized\n\tc_string : type = compiler.pointer(u8)\n"
		~ "\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: type, v: T) -> T\n\tsquare_root : (T: deduced type, v: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n"
		~ "\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tsubtract : (T: deduced type, a: T, b: T) -> T\n\t\tmultiply : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (T: deduced type, p: T) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv) -> Tv\n\t}\n"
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
		~ "\tmsg : std.c_string = \"expected positive\"\n"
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

@system unittest { // mizuBackendPlugin drives doir.core.jit with lazy callee compilation on both native and WASI
	Fixture fixture;
	openFixture(fixture, "double_it : (x: std.u64) -> std.u64 = {\n\ts : std.u64 = std.integer.add(x, x)\n\t_ : _ = std.return(s)\n}\n"
		~ "quad : (x: std.u64) -> std.u64 = {\n\ta : std.u64 = double_it(x)\n\tb : std.u64 = double_it(a)\n\t_ : _ = std.return(b)\n}\n");
	scope(exit) closeFixture(fixture);

	auto jit = doir.core.jit.create(fixture.evaluation);
	scope(exit) doir.core.jit.free(jit);
	assert(doir.core.jit.registerBackend(jit, mizuBackendPlugin()), "registers mizu plugin");
	assert(doir.core.jit.compileNamed(jit, "quad"), "compiles quad with lazy callee slot");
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
