/// Native x86-64 machine-code backend and strictly W^X GOT lazy compilation stubs (`T-Intrinsic`, `H-Target`, `L-Embed`, `roadmap.md` Phase 8).
/// Emits x86-64 instructions directly from a flat standard-DOIR `LoweredFunction` and its `AllocationResult` into page-backed `fp.dynarray.createExecutable!ubyte` buffers, transitioning every code page from RW to RX once and never patching executable memory in place.
/// Uses the host platform's native C ABI (System V AMD64 on POSIX, Win64 x64 on Windows) so compiled entry points are directly `extern(C)`-callable without trampolines.
///
/// Examples:
/// ---
/// version(X86_64) assert(supported);
/// ---
module doir.core.backends.x64;

static import bc.thread;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_names;
static import doir.core.jit;
static import doir.core.lowering;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.std.memory;
static import doir.core.std.numbers;
static import doir.core.std.os;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types, platform support, and runtime state -----------------------

/// True when this host can allocate and execute native x86-64 machine code directly.
enum bool supported = () {
	version(X86_64) return fp.pointer.executableMemorySupported;
	else return false;
}();

/// Callback invoked by a W^X lazy compilation stub on first call to an uncompiled slot (`L-Embed`).
/// Must compile the slot, update its GOT entry, and return the compiled native entry point (or null on failure).
alias LazyNativeCallback = extern(C) void* function(void* context, size_t slot) @nogc nothrow;

/// Callback invoked for runtime `HostServices` hooks other than `std.diagnostics.assert` (`H-Hook`).
alias NativeHostCallback = ulong function(void* context, const(char)[] path, ulong firstArg, ulong secondArg, ref bool failed) @nogc nothrow;

/// Compiled x86-64 machine code buffer owned by one function, sealed read-execute (W^X).
struct NativeFunction {
	fp.dynarray.DynamicArray!ubyte code; /// Page-backed executable dynarray holding final RX machine code.
}

/// Fixed-capacity chunk of permanently stable RW GOT function-pointer slots (`256` slots per chunk).
private struct GotChunk {
	void*[256] entries;
	GotChunk* next = null;
}

/// Invoker-saved native trap unwind frame restored by `unwindStubCode` without `setjmp` or OS signals.
private struct TrapUnwindFrame {
	ulong rbx = 0; // offset 0
	ulong rbp = 0; // offset 8
	ulong rsp = 0; // offset 16
	ulong r12 = 0; // offset 24
	ulong r13 = 0; // offset 32
	ulong r14 = 0; // offset 40
	ulong r15 = 0; // offset 48
	ulong rip = 0; // offset 56
	ulong rdi = 0; // offset 64
	ulong rsi = 0; // offset 72
	ulong[20] xmm = 0; // offset 80..239 (Win64 xmm6..xmm15)
	bool active = false; // offset 240
}

private struct InvokerArgs {
	void* target = null; // offset 0
	const(ulong)* gprSlots = null; // offset 8
	const(ulong)* xmmSlots = null; // offset 16
	const(ulong)* stackSlots = null; // offset 24
	size_t stackCount = 0; // offset 32
	ulong returnsFloat = 0; // offset 40
	TrapUnwindFrame* unwind = null; // offset 48
}

version(X86_64) {
	static assert(TrapUnwindFrame.rbx.offsetof == 0, "TrapUnwindFrame.rbx offset");
	static assert(TrapUnwindFrame.rbp.offsetof == 8, "TrapUnwindFrame.rbp offset");
	static assert(TrapUnwindFrame.rsp.offsetof == 16, "TrapUnwindFrame.rsp offset");
	static assert(TrapUnwindFrame.r12.offsetof == 24, "TrapUnwindFrame.r12 offset");
	static assert(TrapUnwindFrame.r13.offsetof == 32, "TrapUnwindFrame.r13 offset");
	static assert(TrapUnwindFrame.r14.offsetof == 40, "TrapUnwindFrame.r14 offset");
	static assert(TrapUnwindFrame.r15.offsetof == 48, "TrapUnwindFrame.r15 offset");
	static assert(TrapUnwindFrame.rip.offsetof == 56, "TrapUnwindFrame.rip offset");
	static assert(TrapUnwindFrame.rdi.offsetof == 64, "TrapUnwindFrame.rdi offset");
	static assert(TrapUnwindFrame.rsi.offsetof == 72, "TrapUnwindFrame.rsi offset");
	static assert(TrapUnwindFrame.xmm.offsetof == 80, "TrapUnwindFrame.xmm offset");
	static assert(TrapUnwindFrame.active.offsetof == 240, "TrapUnwindFrame.active offset");
	static assert(InvokerArgs.target.offsetof == 0, "InvokerArgs.target offset");
	static assert(InvokerArgs.gprSlots.offsetof == 8, "InvokerArgs.gprSlots offset");
	static assert(InvokerArgs.xmmSlots.offsetof == 16, "InvokerArgs.xmmSlots offset");
	static assert(InvokerArgs.stackSlots.offsetof == 24, "InvokerArgs.stackSlots offset");
	static assert(InvokerArgs.stackCount.offsetof == 32, "InvokerArgs.stackCount offset");
	static assert(InvokerArgs.returnsFloat.offsetof == 40, "InvokerArgs.returnsFloat offset");
	static assert(InvokerArgs.unwind.offsetof == 48, "InvokerArgs.unwind offset");
}

private struct StaticBacking {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	ubyte* data = null;
	size_t sizeBytes = 0;
}

private enum uint deadlinePollInterval = 1024;

/// Shared native runtime holding the mutable RW GOT table, lazy-stub code pages, generic C-ABI invoker, trap unwind frame, and comptime settings.
struct NativeRuntime {
	GotChunk* gotHead = null; /// Linked chunks of permanently stable RW GOT function-pointer entries.
	size_t slotCount = 0; /// Total number of allocated GOT slots.
	fp.dynarray.DynamicArray!(fp.dynarray.DynamicArray!ubyte) stubPages; /// Sealed RX pages holding W^X lazy stubs.
	fp.dynarray.DynamicArray!ubyte invokerCode; /// Sealed RX generic C-ABI invoker supporting up to 16 mixed int/float arguments and trap unwinding.
	fp.dynarray.DynamicArray!ubyte unwindStubCode; /// Sealed RX trap unwind stub restoring callee-saved registers back into `invokerCode`.
	fp.dynarray.DynamicArray!ubyte pollStubCode; /// Sealed RX cooperative deadline poll stub preserving all caller-saved registers.
	fp.dynarray.DynamicArray!StaticBacking staticBackings; /// Runtime-mode backing buffers for `std.static` slots.
	TrapUnwindFrame unwindFrame; /// Active trap unwind frame installed by `callEntry`.
	const(char)[] failureMessage; /// Assertion or trap message from the most recent execution.
	NativeHostCallback hostCallback = null; /// Optional callback for custom runtime host hooks.
	void* hostContext = null; /// Opaque context forwarded to `hostCallback`.
	doir.core.jit.StatementHookCallback statementCallback = null; /// Optional callback for comptime `HostServices` and `compiler.*` statements.
	void* statementContext = null; /// Opaque context forwarded to `statementCallback`.
	doir.core.std.memory.ComptimeMemory* comptimeMemory = null; /// Optional checked comptime memory active when `comptimeMode` is true.
	doir.core.std.os.OsTable* osTable = null; /// Optional `std.os` dispatch table pushed around `callEntry`.
	ulong deadlineNs = 0; /// Monotonic nanosecond comptime deadline (`0` disables polling traps).
	uint pollCounter = deadlinePollInterval; /// Countdown decremented at labels and function entries in comptime mode.
	doir.core.regalloc.X64Abi abi = hostAbi(); /// Active x86-64 calling convention.
	doir.core.jit.TrapCode lastTrap = doir.core.jit.TrapCode.none; /// Structured trap reason from the most recent `callEntry`.
	bool failed = false; /// True if the most recent native execution trapped or failed an assertion.
	bool comptimeMode = false; /// True to emit checked comptime memory, `N-Undefined` traps, and deadline polls.
	bool hookPending = false; /// True if `statementCallback` stopped execution with a pending result.
}

/// Returns the host platform's native x86-64 calling convention (`H-Target`).
///
/// Returns: `X64Abi.win64` on Windows, `X64Abi.systemV` otherwise.
///
/// Examples:
/// ---
/// static import doir.core.regalloc;
/// const active = hostAbi();
/// assert(active == doir.core.regalloc.X64Abi.systemV || active == doir.core.regalloc.X64Abi.win64);
/// ---
doir.core.regalloc.X64Abi hostAbi() {
	version(Windows) return doir.core.regalloc.X64Abi.win64;
	else return doir.core.regalloc.X64Abi.systemV;
}

/// Frees the executable page buffer owned by `compiled` and resets it to empty.
///
/// Params:
///   compiled = Compiled native function to release.
///
/// Examples:
/// ---
/// NativeFunction fn;
/// free(fn);
/// assert(entryOf(fn) is null);
/// ---
void free(ref NativeFunction compiled) {
	fp.dynarray.free(compiled.code);
	compiled = NativeFunction.init;
}

/// Frees all GOT chunks, sealed lazy-stub pages, and the invoker owned by `runtime`.
///
/// Params:
///   runtime = Native runtime state to release.
///
/// Examples:
/// ---
/// NativeRuntime runtime;
/// free(runtime);
/// assert(runtime.slotCount == 0);
/// ---
void free(ref NativeRuntime runtime) @trusted {
	GotChunk* cursor = runtime.gotHead;
	while (cursor !is null) {
		auto current = cursor;
		cursor = cursor.next;
		cast(void) fp.pointer.allocator(current, 0);
	}
	foreach (ref page; fp.dynarray.slice(runtime.stubPages))
		fp.dynarray.free(page);
	fp.dynarray.free(runtime.stubPages);
	fp.dynarray.free(runtime.invokerCode);
	fp.dynarray.free(runtime.unwindStubCode);
	fp.dynarray.free(runtime.pollStubCode);
	foreach (ref backing; fp.dynarray.slice(runtime.staticBackings))
		if (backing.data !is null) doir.core.std.memory.runtimeFree(backing.data);
	fp.dynarray.free(runtime.staticBackings);
	runtime = NativeRuntime.init;
}

/// Returns the directly `extern(C)`-callable entry point of `compiled`, or null if empty.
///
/// Params:
///   compiled = Compiled native function.
///
/// Returns: Callable entry address, or null if empty.
///
/// Examples:
/// ---
/// NativeFunction empty;
/// assert(entryOf(empty) is null);
/// ---
void* entryOf(ref NativeFunction compiled) {
	return fp.dynarray.size(compiled.code) == 0 ? null : cast(void*) fp.dynarray.slice(compiled.code).ptr;
}

/// Allocates a new permanently stable RW GOT slot initialized to `initialTarget`, returning its slot index or `fp.pointer.notFound` on refusal.
///
/// Params:
///   runtime = Native runtime owning the GOT.
///   initialTarget = Initial function pointer (real entry or lazy stub).
///
/// Returns: Zero-based slot index, or `fp.pointer.notFound` on allocation refusal.
///
/// Examples:
/// ---
/// NativeRuntime runtime;
/// scope(exit) free(runtime);
/// immutable slot = allocateSlot(runtime, null);
/// assert(slot == 0);
/// assert(slotAddress(runtime, slot) !is null);
/// ---
size_t allocateSlot(ref NativeRuntime runtime, void* initialTarget = null) @trusted {
	immutable slot = runtime.slotCount;
	immutable chunkIndex = slot / 256;
	immutable innerIndex = slot % 256;
	GotChunk** link = &runtime.gotHead;
	foreach (step; 0 .. chunkIndex) {
		assert(*link !is null, "GOT chunk chain must be dense");
		link = &(*link).next;
	}
	if (*link is null) {
		auto fresh = cast(GotChunk*) fp.pointer.allocator(null, GotChunk.sizeof);
		if (fresh is null) return fp.pointer.notFound;
		*fresh = GotChunk.init;
		*link = fresh;
	}
	(*link).entries[innerIndex] = initialTarget;
	++runtime.slotCount;
	return slot;
}

/// Returns the permanently stable RW address `&got[slot]`, or null if `slot` is out of range.
///
/// Params:
///   runtime = Native runtime owning the GOT.
///   slot = Zero-based slot index.
///
/// Returns: Pointer to the mutable `void*` GOT entry, or null if out of range.
///
/// Examples:
/// ---
/// NativeRuntime runtime;
/// assert(slotAddress(runtime, 0) is null);
/// ---
void** slotAddress(ref NativeRuntime runtime, size_t slot) @trusted {
	if (slot >= runtime.slotCount) return null;
	GotChunk* cursor = runtime.gotHead;
	foreach (step; 0 .. slot / 256) {
		if (cursor is null) return null;
		cursor = cursor.next;
	}
	return cursor is null ? null : &cursor.entries[slot % 256];
}

/// Emits one strictly W^X lazy compilation stub for `slot` into a sealed RX page owned by `runtime` and installs it into `got[slot]`.
/// When called, the stub preserves all incoming ABI registers, invokes `callback(context, slot)`, restores registers, and tail-jumps to the returned entry point.
///
/// Params:
///   runtime = Native runtime owning the GOT and stub pages.
///   slot = GOT slot index to populate with the lazy stub.
///   callback = Lazy compilation callback returning the compiled entry point.
///   context = Opaque pointer passed as the first argument to `callback`.
///
/// Returns: Executable entry address of the lazy stub, or null on unsupported host or allocation refusal.
///
/// Examples:
/// ---
/// NativeRuntime runtime;
/// scope(exit) free(runtime);
/// assert(createLazyStub(runtime, 99, null, null) is null);
/// ---
void* createLazyStub(ref NativeRuntime runtime, size_t slot, LazyNativeCallback callback, void* context) @trusted {
	static if (!supported) {
		return null;
	} else {
		auto address = slotAddress(runtime, slot);
		if (address is null || callback is null) return null;
		fp.dynarray.DynamicArray!ubyte scratch;
		scope(exit) fp.dynarray.free(scratch);
		if (!encodeLazyStubBytes(scratch, runtime.abi, slot, cast(ulong) cast(size_t) callback, cast(ulong) cast(size_t) context))
			return null;
		fp.dynarray.DynamicArray!ubyte page;
		if (!sealExecutableBuffer(scratch, page)) return null;
		void* stubEntry = cast(void*) fp.dynarray.slice(page).ptr;
		if (!fp.dynarray.pushBack(runtime.stubPages, page)) {
			fp.dynarray.free(page);
			return null;
		}
		*address = stubEntry;
		return stubEntry;
	}
}


// --- public compilation and C-ABI invocation API -----------------------------

/// Compiles `lowered` (allocated under `profile`) into native x86-64 machine code sealed read-execute inside `output`.
/// Returns `false` on unsupported host, unsupported construct (reported in `evaluation.diagnostics`), or allocation refusal (`evaluation.refused`).
///
/// Params:
///   evaluation = Core evaluation owning the store and strings.
///   lowered = Flat standard-DOIR function produced by `doir.core.lowering`.
///   allocation = Register and frame allocation computed by `doir.core.regalloc`.
///   profile = Native x86-64 `RegisterProfile` used during allocation.
///   runtime = Shared native runtime owning GOT slots and assertion state.
///   resolveSlot = Callback mapping direct call statement entities to GOT slot indices.
///   slotContext = Opaque context forwarded to `resolveSlot`.
///   output = Output `NativeFunction` receiving the sealed RX code page.
///
/// Returns: `true` on success, `false` on error, unsupported host, or refusal.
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
/// const profile = doir.core.regalloc.hostX64RegisterProfile();
/// NativeRuntime runtime;
/// NativeFunction output;
/// assert(!compileFunction(evaluation, empty, alloc, profile, runtime, null, null, output));
/// ---
bool compileFunction(
	ref doir.core.evaluation.Evaluation evaluation,
	ref const doir.core.lowering.LoweredFunction lowered,
	ref const doir.core.regalloc.AllocationResult allocation,
	ref const doir.core.regalloc.RegisterProfile profile,
	ref NativeRuntime runtime,
	doir.core.regalloc.SlotResolver resolveSlot,
	void* slotContext,
	ref NativeFunction output,
) {
	assert(evaluation.store !is null, "evaluation must have a store");

	free(output);
	static if (!supported) {
		return false;
	} else {
		if (lowered.root == ecrs.registry.invalidEntity) return false;
		const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
		if (rootBlock is null) return false;
		if (runtime.comptimeMode && !ensureRuntimeStubs(runtime)) {
			evaluation.refused = true;
			return false;
		}

		Emitter emitter;
		emitter.evaluation = &evaluation;
		emitter.lowered = &lowered;
		emitter.allocation = &allocation;
		emitter.profile = &profile;
		emitter.runtime = &runtime;
		emitter.resolveSlot = resolveSlot;
		emitter.slotContext = slotContext;
		scope(exit) freeEmitter(emitter);

		prepareFrame(emitter);
		if (!emitPrologue(emitter)) return false;
		foreach (statement; fp.dynarray.slice(rootBlock.related))
			if (!emitStatement(emitter, statement)) return false;
		if (!emitEpilogue(emitter)) return false;
		if (!patchBranches(emitter)) return false;
		if (!sealExecutableBuffer(emitter.bytes, output.code)) {
			evaluation.refused = true;
			return false;
		}
		return true;
	}
}

/// Calls a compiled native x86-64 `entry` point using the host C ABI with arbitrary general/float arguments (up to 16) and captures the 64-bit return bit pattern into `result`.
/// Returns `true` on clean return, or `false` if native execution is unsupported or a runtime assertion failed (`runtime.failed`).
///
/// Params:
///   runtime = Native runtime hosting the generic invoker and assertion status.
///   entry = Directly callable `extern(C)` entry point (or lazy stub).
///   arguments = Argument 64-bit bit patterns in declaration order.
///   argumentClasses = Register class (`general` or `floating`) for each argument.
///   returnClass = Register class of the return value (`general` for integers, pointers, or void).
///   result = Output 64-bit return bit pattern (`0` for void functions).
///
/// Returns: `true` if the call succeeded without failing an assertion.
///
/// Examples:
/// ---
/// static import doir.core.regalloc;
/// NativeRuntime runtime;
/// ulong result = 1;
/// assert(!callEntry(runtime, null, null, null, doir.core.regalloc.RegisterClass.general, result));
/// ---
bool callEntry(
	ref NativeRuntime runtime,
	void* entry,
	const(ulong)[] arguments,
	const(doir.core.regalloc.RegisterClass)[] argumentClasses,
	doir.core.regalloc.RegisterClass returnClass,
	ref ulong result,
) @trusted {
	result = 0;
	runtime.failed = false;
	runtime.hookPending = false;
	runtime.lastTrap = doir.core.jit.TrapCode.none;
	runtime.failureMessage = null;
	runtime.pollCounter = deadlinePollInterval;
	static if (!supported) {
		return false;
	} else {
		if (entry is null || arguments.length > 16 || arguments.length != argumentClasses.length) {
			runtime.failed = true;
			runtime.lastTrap = doir.core.jit.TrapCode.invalidCall;
			return false;
		}
		if (!ensureRuntimeStubs(runtime)) return false;
		ulong[8] gprSlots = 0;
		ulong[8] xmmSlots = 0;
		ulong[16] stackSlots = 0;
		size_t gprCount = 0, xmmCount = 0, stackCount = 0;
		if (runtime.abi == doir.core.regalloc.X64Abi.win64) {
			foreach (i, value; arguments) {
				if (i < 4) {
					if (argumentClasses[i] == doir.core.regalloc.RegisterClass.floating) xmmSlots[i] = value;
					else gprSlots[i] = value;
				} else stackSlots[stackCount++] = value;
			}
		} else {
			foreach (i, value; arguments) {
				if (argumentClasses[i] == doir.core.regalloc.RegisterClass.floating) {
					if (xmmCount < 8) xmmSlots[xmmCount++] = value;
					else stackSlots[stackCount++] = value;
				} else {
					if (gprCount < 6) gprSlots[gprCount++] = value;
					else stackSlots[stackCount++] = value;
				}
			}
		}
		immutable savedFrame = runtime.unwindFrame;
		immutable savedDepth = runtime.comptimeMemory !is null ? runtime.comptimeMemory.currentFrame : 0;
		auto previousOs = doir.core.std.os.pushOsTable(runtime.osTable);
		scope(exit) {
			doir.core.std.os.popOsTable(previousOs);
			if (runtime.comptimeMemory !is null) {
				while (runtime.comptimeMemory.currentFrame > savedDepth)
					doir.core.std.memory.exitFrame(*runtime.comptimeMemory);
			}
			runtime.unwindFrame = savedFrame;
		}
		InvokerArgs invokeArgs = InvokerArgs(entry, gprSlots.ptr, xmmSlots.ptr, stackSlots.ptr, stackCount, returnClass == doir.core.regalloc.RegisterClass.floating ? 1UL : 0UL, &runtime.unwindFrame);
		alias InvokerFn = extern(C) ulong function(InvokerArgs*) @nogc nothrow;
		auto invoker = cast(InvokerFn) fp.dynarray.slice(runtime.invokerCode).ptr;
		result = invoker(&invokeArgs);
		return !runtime.failed && !runtime.hookPending && runtime.lastTrap == doir.core.jit.TrapCode.none;
	}
}


// --- JitBackendPlugin entry points -------------------------------------------

/// Returns the `JitBackendPlugin` descriptor for the native x86-64 backend (suitable for static `doir.core.jit.registerBackend`).
///
/// Returns: Pointer to the immutable `x64` `JitBackendPlugin` vtable.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// const plugin = x64BackendPlugin();
/// assert(doir.core.jit.isValidPlugin(plugin));
/// assert(doir.core.jit.pluginName(plugin) == "x64");
/// ---
const(doir.core.jit.JitBackendPlugin)* x64BackendPlugin() {
	return &x64PluginVtable;
}

version(DoirJitDynamicPlugin) {
	/// C-ABI dynamic plugin entry point exported by `libdoir-jit-x64` for `doir.core.jit.loadBackendPlugin`.
	///
	/// Returns: Pointer to the immutable `x64` `JitBackendPlugin` vtable.
	///
	/// Examples:
	/// ---
	/// version(DoirJitDynamicPlugin) assert(doir_jit_backend_v2() is x64BackendPlugin());
	/// ---
	export extern(C) const(doir.core.jit.JitBackendPlugin)* doir_jit_backend_v2() {
		return &x64PluginVtable;
	}
}

private struct X64PluginState {
	NativeRuntime runtime;
	fp.dynarray.DynamicArray!NativeFunction functions;
	doir.core.jit.JitHostApi host;
}

// wrapper: C-ABI callback required by `JitBackendPlugin.supported`
private extern(C) bool x64PluginSupported() { return supported; }

private extern(C) bool x64PluginRegisterProfile(size_t targetIndex, doir.core.regalloc.RegisterProfile* output) {
	if (output is null) return false;
	*output = doir.core.regalloc.hostX64RegisterProfile(targetIndex);
	return true;
}

private extern(C) void* x64PluginCreateRuntime(doir.core.jit.JitHostApi* hostApi) @trusted {
	if (hostApi is null) return null;
	if (hostApi.ecrsRegistry !is null) ecrs.registry.attachRegistry(hostApi.ecrsRegistry);
	auto state = cast(X64PluginState*) fp.pointer.allocator(null, X64PluginState.sizeof);
	if (state is null) return null;
	*state = X64PluginState.init;
	state.host = *hostApi;
	return state;
}

private extern(C) void x64PluginDestroyRuntime(void* raw) @trusted {
	if (raw is null) return;
	auto state = cast(X64PluginState*) raw;
	foreach (ref compiled; fp.dynarray.slice(state.functions))
		free(compiled);
	fp.dynarray.free(state.functions);
	free(state.runtime);
	cast(void) fp.pointer.allocator(state, 0);
}

private extern(C) size_t x64PluginAllocateSlot(void* raw) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null) return fp.pointer.notFound;
	immutable slot = allocateSlot(state.runtime, null);
	if (slot == fp.pointer.notFound) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(state.functions, NativeFunction.init)) return fp.pointer.notFound;
	return slot;
}

private extern(C) void* x64PluginCreateLazyStub(void* raw, size_t slot) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null || state.host.compileLazyNative is null) return null;
	return createLazyStub(state.runtime, slot, state.host.compileLazyNative, state.host.hostContext);
}

private size_t x64ResolveHostSlot(void* rawHost, ecrs.registry.EntityId callSite) @trusted {
	auto host = cast(doir.core.jit.JitHostApi*) rawHost;
	if (host is null || host.resolveSlot is null) return fp.pointer.notFound;
	return host.resolveSlot(host.hostContext, callSite);
}

private extern(C) bool x64PluginCompileSlot(
	void* raw,
	size_t slot,
	doir.core.evaluation.Evaluation* evaluation,
	const(doir.core.lowering.LoweredFunction)* lowered,
	const(doir.core.regalloc.AllocationResult)* allocation,
	const(doir.core.regalloc.RegisterProfile)* profile,
	doir.core.jit.JitCompiledSlot* output,
) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null || evaluation is null || lowered is null || allocation is null || profile is null || output is null)
		return false;
	if (slot >= fp.dynarray.size(state.functions)) return false;
	NativeFunction compiled;
	if (!compileFunction(*evaluation, *lowered, *allocation, *profile, state.runtime, &x64ResolveHostSlot, &state.host, compiled))
		return false;
	free(state.functions[slot]);
	state.functions[slot] = compiled;
	void* entry = entryOf(state.functions[slot]);
	auto gotCell = slotAddress(state.runtime, slot);
	if (gotCell !is null) *gotCell = entry;
	output.entry = entry;
	output.codeSize = cast(uint) fp.dynarray.size(state.functions[slot].code);
	output.isNativeEntry = true;
	return true;
}

private extern(C) bool x64PluginCallSlot(
	void* raw,
	size_t slot,
	const(ulong)* arguments,
	const(doir.core.regalloc.RegisterClass)* argumentClasses,
	size_t argumentCount,
	doir.core.regalloc.RegisterClass returnClass,
	ulong* result,
) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null || result is null) return false;
	auto gotCell = slotAddress(state.runtime, slot);
	if (gotCell is null || *gotCell is null) return false;
	const argSlice = argumentCount == 0 ? null : arguments[0 .. argumentCount];
	const classSlice = argumentCount == 0 ? null : argumentClasses[0 .. argumentCount];
	return callEntry(state.runtime, *gotCell, argSlice, classSlice, returnClass, *result);
}

private extern(C) void* x64PluginAddressOfSlot(void* raw, size_t slot) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null) return null;
	auto gotCell = slotAddress(state.runtime, slot);
	return gotCell is null ? null : *gotCell;
}

private extern(C) const(char)* x64PluginLastFailure(const(void)* raw, size_t* length) @trusted {
	const state = cast(const(X64PluginState)*) raw;
	if (state is null || state.runtime.failureMessage.length == 0) {
		if (length !is null) *length = 0;
		return null;
	}
	if (length !is null) *length = state.runtime.failureMessage.length;
	return state.runtime.failureMessage.ptr;
}

private extern(C) void x64PluginConfigureComptime(void* raw, doir.core.jit.JitComptimeConfig* config) @trusted {
	auto state = cast(X64PluginState*) raw;
	if (state is null || config is null) return;
	state.runtime.deadlineNs = config.deadlineNs;
	state.runtime.comptimeMemory = config.comptimeMemory;
	state.runtime.osTable = config.osTable;
	state.runtime.statementCallback = config.statementCallback;
	state.runtime.statementContext = config.statementContext;
	state.runtime.comptimeMode = config.comptimeMode;
}

private extern(C) doir.core.jit.TrapCode x64PluginLastTrapCode(const(void)* raw) @trusted {
	const state = cast(const(X64PluginState)*) raw;
	return state is null ? doir.core.jit.TrapCode.none : state.runtime.lastTrap;
}

private static immutable doir.core.jit.JitBackendPlugin x64PluginVtable = doir.core.jit.JitBackendPlugin(
	doir.core.jit.jitBackendAbiVersion,
	"x64",
	&x64PluginSupported,
	&x64PluginRegisterProfile,
	&x64PluginCreateRuntime,
	&x64PluginDestroyRuntime,
	&x64PluginAllocateSlot,
	&x64PluginCreateLazyStub,
	&x64PluginCompileSlot,
	&x64PluginCallSlot,
	&x64PluginAddressOfSlot,
	&x64PluginLastFailure,
	&x64PluginConfigureComptime,
	&x64PluginLastTrapCode,
);


// --- runtime C helpers for floats, comptime memory, traps, and HostServices --

// wrapper: C-ABI helper called by emitted x86-64 code for exact `f32` remainder
private extern(C) ulong helperFloatRemF32(ulong leftBits, ulong rightBits) @trusted {
	return doir.core.std.numbers.doirCoreFloatRem32(cast(uint) leftBits, cast(uint) rightBits);
}

// wrapper: C-ABI helper called by emitted x86-64 code for exact `f64` remainder
private extern(C) ulong helperFloatRemF64(ulong leftBits, ulong rightBits) @trusted {
	return doir.core.std.numbers.doirCoreFloatRem64(leftBits, rightBits);
}

private doir.core.jit.TrapCode trapForMemoryFault(doir.core.std.memory.MemoryFault fault) {
	return fault == doir.core.std.memory.MemoryFault.outOfMemory ? doir.core.jit.TrapCode.outOfMemory : doir.core.jit.TrapCode.memoryFault;
}

private void triggerTrapUnwind(NativeRuntime* runtime, doir.core.jit.TrapCode code, const(char)[] message) @trusted {
	if (runtime is null) return;
	runtime.lastTrap = code;
	runtime.hookPending = code == doir.core.jit.TrapCode.hookPending;
	runtime.failed = !runtime.hookPending;
	runtime.failureMessage = message;
	if (runtime.unwindFrame.active && fp.dynarray.size(runtime.unwindStubCode) != 0) {
		alias UnwindFn = extern(C) void function(TrapUnwindFrame*) @nogc nothrow;
		(cast(UnwindFn) fp.dynarray.slice(runtime.unwindStubCode).ptr)(&runtime.unwindFrame);
	}
}

private void trapFromMemory(NativeRuntime* runtime, const(char)[] fallback) @trusted {
	if (runtime is null) return;
	const memory = runtime.comptimeMemory;
	immutable fault = memory !is null ? memory.lastFault : doir.core.std.memory.MemoryFault.outOfBounds;
	const detail = (memory !is null && memory.faultDetail.length != 0) ? memory.faultDetail : fallback;
	triggerTrapUnwind(runtime, trapForMemoryFault(fault), detail);
}

private extern(C) void helperCheckDeadline(NativeRuntime* runtime) @trusted {
	if (runtime is null) return;
	runtime.pollCounter = deadlinePollInterval;
	if (runtime.deadlineNs != 0 && bc.thread.monotonicNanoseconds() >= runtime.deadlineNs)
		triggerTrapUnwind(runtime, doir.core.jit.TrapCode.timeout, "IL-Steps: comptime evaluation exceeded its time limit");
}

private extern(C) void helperTrapUndefined(NativeRuntime* runtime, const(char)* messagePtr, size_t messageLen) @trusted {
	const text = (messagePtr !is null && messageLen > 0) ? messagePtr[0 .. messageLen] : "UB: undefined integer operation at comptime";
	triggerTrapUnwind(runtime, doir.core.jit.TrapCode.undefinedOperation, text);
}

private extern(C) void helperRecordAssertFail(NativeRuntime* runtime, const(char)* messagePtr, size_t messageLen) @trusted {
	const text = (messagePtr !is null && messageLen > 0) ? messagePtr[0 .. messageLen] : "runtime assertion failed";
	triggerTrapUnwind(runtime, doir.core.jit.TrapCode.assertion, text);
}

private extern(C) ulong helperRunHostHook(NativeRuntime* runtime, const(char)* pathPtr, size_t pathLen, ulong firstArg, ulong secondArg) @trusted {
	if (runtime is null || runtime.hostCallback is null) return 0;
	bool hookFailed;
	hookFailed = false;
	const path = (pathPtr !is null && pathLen > 0) ? pathPtr[0 .. pathLen] : null;
	immutable answer = runtime.hostCallback(runtime.hostContext, path, firstArg, secondArg, hookFailed);
	if (hookFailed) triggerTrapUnwind(runtime, doir.core.jit.TrapCode.hookFailed, "runtime host hook failed");
	return answer;
}

private extern(C) ulong helperRunStatementHook(NativeRuntime* runtime, ecrs.registry.EntityId statement, const(ulong)* argBits, size_t argCount) @trusted {
	if (runtime is null || runtime.statementCallback is null) {
		triggerTrapUnwind(runtime, doir.core.jit.TrapCode.hookPending, "comptime statement hook unavailable");
		return 0;
	}
	ulong resultBits = 0;
	bool isPending = false;
	if (!runtime.statementCallback(runtime.statementContext, statement, argBits, argCount, &resultBits, &isPending)) {
		triggerTrapUnwind(runtime, isPending ? doir.core.jit.TrapCode.hookPending : doir.core.jit.TrapCode.hookFailed,
			isPending ? "comptime host hook is pending" : "comptime host hook failed");
		return 0;
	}
	return resultBits;
}

private extern(C) void helperComptimeExit(NativeRuntime* runtime, ulong status) @trusted {
	if (runtime !is null && runtime.osTable !is null && runtime.osTable.processExit !is null)
		runtime.osTable.processExit(runtime.osTable.context, cast(ubyte) status);
	triggerTrapUnwind(runtime, doir.core.jit.TrapCode.exitCalled, "std.os.process.exit called during comptime evaluation");
}

private extern(C) ulong helperComptimeHeapAlloc(NativeRuntime* runtime, size_t byteCount, size_t alignment) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* block = doir.core.std.memory.heapAllocate(*runtime.comptimeMemory, byteCount, alignment);
	if (block is null) trapFromMemory(runtime, "IL-Memory: comptime heap allocation failed");
	return cast(ulong) cast(size_t) block;
}

private extern(C) ulong helperComptimeHeapRealloc(NativeRuntime* runtime, ulong rawPointer, size_t newSize, size_t alignment) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* block = doir.core.std.memory.heapReallocate(*runtime.comptimeMemory, cast(ubyte*) cast(size_t) rawPointer, newSize, alignment);
	if (block is null) trapFromMemory(runtime, "MEM-Heap: comptime heap reallocation failed");
	return cast(ulong) cast(size_t) block;
}

private extern(C) void helperComptimeHeapFree(NativeRuntime* runtime, ulong rawPointer) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	if (!doir.core.std.memory.heapFree(*runtime.comptimeMemory, cast(ubyte*) cast(size_t) rawPointer))
		trapFromMemory(runtime, "MEM-Heap: comptime heap free failed");
}

private extern(C) ulong helperComptimeStackAlloc(NativeRuntime* runtime, size_t byteCount, size_t alignment) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* slot = doir.core.std.memory.stackAllocate(*runtime.comptimeMemory, byteCount, alignment);
	if (slot is null) trapFromMemory(runtime, "IL-Memory: comptime stack allocation failed");
	return cast(ulong) cast(size_t) slot;
}

private extern(C) ulong helperComptimeStackPush(NativeRuntime* runtime, size_t byteCount, size_t alignment) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* slot = doir.core.std.memory.stackPush(*runtime.comptimeMemory, byteCount, alignment);
	if (slot is null) trapFromMemory(runtime, "IL-Memory: comptime stack push failed");
	return cast(ulong) cast(size_t) slot;
}

private extern(C) ulong helperComptimeStackPop(NativeRuntime* runtime, size_t amount) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* top = doir.core.std.memory.stackPop(*runtime.comptimeMemory, amount);
	if (runtime.comptimeMemory.lastFault != doir.core.std.memory.MemoryFault.none)
		trapFromMemory(runtime, "MEM-Stack: comptime stack pop failed");
	return cast(ulong) cast(size_t) top;
}

private extern(C) ulong helperComptimeStackTop(NativeRuntime* runtime) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	return cast(ulong) cast(size_t) doir.core.std.memory.stackTop(*runtime.comptimeMemory);
}

private extern(C) ulong helperComptimeStackLoad(NativeRuntime* runtime, size_t offset, size_t byteWidth) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	const top = doir.core.std.memory.stackTop(*runtime.comptimeMemory);
	const target = top is null ? null : top + offset;
	ulong loaded;
	loaded = 0;
	if (!doir.core.std.memory.checkedLoadScalar(*runtime.comptimeMemory, target, byteWidth, loaded))
		trapFromMemory(runtime, "MEM-Stack: comptime stack load failed");
	return loaded;
}

private extern(C) ulong helperComptimeStackStore(NativeRuntime* runtime, ulong valueBits, size_t offset, size_t byteWidth) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ubyte* target = doir.core.std.memory.stackTop(*runtime.comptimeMemory);
	if (target !is null) target += offset;
	if (!doir.core.std.memory.checkedStoreScalar(*runtime.comptimeMemory, target, byteWidth, valueBits))
		trapFromMemory(runtime, "MEM-Stack: comptime stack store failed");
	return valueBits;
}

private extern(C) ulong helperComptimePtrLoad(NativeRuntime* runtime, ulong rawPointer, size_t byteWidth) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ulong loaded;
	loaded = 0;
	if (!doir.core.std.memory.checkedLoadScalar(*runtime.comptimeMemory, cast(const(ubyte)*) cast(size_t) rawPointer, byteWidth, loaded))
		trapFromMemory(runtime, "MEM-Access: comptime pointer load failed");
	return loaded;
}

private extern(C) ulong helperComptimePtrStore(NativeRuntime* runtime, ulong rawPointer, ulong valueBits, size_t byteWidth) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	if (!doir.core.std.memory.checkedStoreScalar(*runtime.comptimeMemory, cast(ubyte*) cast(size_t) rawPointer, byteWidth, valueBits))
		trapFromMemory(runtime, "MEM-Access: comptime pointer store failed");
	return valueBits;
}

private extern(C) ulong helperComptimePtrDiff(NativeRuntime* runtime, ulong leftPointer, ulong rightPointer) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ptrdiff_t diff;
	diff = 0;
	if (!doir.core.std.memory.checkedDifference(*runtime.comptimeMemory, cast(const(ubyte)*) cast(size_t) leftPointer, cast(const(ubyte)*) cast(size_t) rightPointer, diff))
		trapFromMemory(runtime, "MEM-Access: comptime pointer difference across distinct regions");
	return cast(ulong) diff;
}

private extern(C) ulong helperComptimeLoadField(NativeRuntime* runtime, ulong rawPointer, ulong bitOffset, ulong bitWidth) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ulong raw;
	raw = 0;
	if (!doir.core.std.memory.checkedLoadScalar(*runtime.comptimeMemory, cast(const(ubyte)*) cast(size_t) rawPointer + byteStart, spanBytes, raw))
		trapFromMemory(runtime, "MEM-Access: comptime field load failed");
	immutable mask = bitWidth >= 64 ? ulong.max : (1UL << bitWidth) - 1;
	return (raw >> bitShift) & mask;
}

private extern(C) ulong helperComptimeStoreField(NativeRuntime* runtime, ulong rawPointer, ulong packedSpec, ulong valueBits) @trusted {
	if (runtime is null || runtime.comptimeMemory is null) return 0;
	immutable bitOffset = packedSpec >> 8;
	immutable bitWidth = packedSpec & 0xFF;
	immutable byteStart = cast(size_t) (bitOffset / 8);
	immutable bitShift = cast(size_t) (bitOffset % 8);
	immutable spanBytes = cast(size_t) ((bitShift + bitWidth + 7) / 8);
	ubyte* target = cast(ubyte*) cast(size_t) rawPointer + byteStart;
	doir.core.std.memory.resetFault(*runtime.comptimeMemory);
	ulong current;
	current = 0;
	if (bitShift != 0 || bitWidth % 8 != 0) {
		if (!doir.core.std.memory.checkedLoadScalar(*runtime.comptimeMemory, target, spanBytes, current))
			trapFromMemory(runtime, "MEM-Access: comptime bit-field read failed");
	}
	immutable mask = bitWidth >= 64 ? ulong.max : (1UL << bitWidth) - 1;
	immutable updated = (current & ~(mask << bitShift)) | ((valueBits & mask) << bitShift);
	if (!doir.core.std.memory.checkedStoreScalar(*runtime.comptimeMemory, target, spanBytes, updated))
		trapFromMemory(runtime, "MEM-Access: comptime field store failed");
	return valueBits & mask;
}


// --- x86-64 register constants and byte-level encoder ------------------------

private enum ubyte regRax = 0;
private enum ubyte regRcx = 1;
private enum ubyte regRdx = 2;
private enum ubyte regRbx = 3;
private enum ubyte regRsp = 4;
private enum ubyte regRbp = 5;
private enum ubyte regRsi = 6;
private enum ubyte regRdi = 7;
private enum ubyte regR8 = 8;
private enum ubyte regR9 = 9;
private enum ubyte regR10 = 10;
private enum ubyte regR11 = 11;
private enum ubyte regR12 = 12;
private enum ubyte regR13 = 13;
private enum ubyte regR14 = 14;
private enum ubyte regR15 = 15;

private enum ubyte xmmBase = 16;
private enum ubyte xmmScratchA = 14;
private enum ubyte xmmScratchB = 15;

private enum ubyte condO = 0x0;
private enum ubyte condB = 0x2;
private enum ubyte condE = 0x4;
private enum ubyte condNE = 0x5;
private enum ubyte condBE = 0x6;
private enum ubyte condA = 0x7;
private enum ubyte condS = 0x8;
private enum ubyte condP = 0xA;
private enum ubyte condNP = 0xB;
private enum ubyte condL = 0xC;
private enum ubyte condGE = 0xD;
private enum ubyte condLE = 0xE;
private enum ubyte condG = 0xF;

private bool sealExecutableBuffer(ref const fp.dynarray.DynamicArray!ubyte scratch, ref fp.dynarray.DynamicArray!ubyte sealed) {
	immutable length = fp.dynarray.size(scratch);
	if (length == 0) return false;
	sealed = fp.dynarray.createExecutable!ubyte(length);
	if (sealed.isNull) return false;
	if (!fp.dynarray.concatenate(sealed, fp.dynarray.slice(scratch))) {
		fp.dynarray.free(sealed);
		return false;
	}
	if (!fp.dynarray.makeExecutable(sealed)) {
		fp.dynarray.free(sealed);
		return false;
	}
	return true;
}

private bool putByte(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte value) {
	if (!fp.dynarray.pushBack(bytes, value)) return false;
	return true;
}

private bool putU32(ref fp.dynarray.DynamicArray!ubyte bytes, uint value) {
	ubyte[4] raw = [
		cast(ubyte) (value & 0xFF),
		cast(ubyte) ((value >> 8) & 0xFF),
		cast(ubyte) ((value >> 16) & 0xFF),
		cast(ubyte) ((value >> 24) & 0xFF),
	];
	return fp.dynarray.concatenate(bytes, raw[]);
}

private bool putU64(ref fp.dynarray.DynamicArray!ubyte bytes, ulong value) {
	return putU32(bytes, cast(uint) value) && putU32(bytes, cast(uint) (value >> 32));
}

private void patchU32(ref fp.dynarray.DynamicArray!ubyte bytes, size_t offset, uint value) {
	auto slice = fp.dynarray.slice(bytes);
	slice[offset + 0] = cast(ubyte) (value & 0xFF);
	slice[offset + 1] = cast(ubyte) ((value >> 8) & 0xFF);
	slice[offset + 2] = cast(ubyte) ((value >> 16) & 0xFF);
	slice[offset + 3] = cast(ubyte) ((value >> 24) & 0xFF);
}

private ubyte rexByte(bool wide, ubyte reg, ubyte rm) {
	return cast(ubyte) (0x40 | (wide ? 8 : 0) | ((reg >> 3) << 2) | (rm >> 3));
}

private ubyte modRm(ubyte mod, ubyte reg, ubyte rm) {
	return cast(ubyte) ((mod << 6) | ((reg & 7) << 3) | (rm & 7));
}

private bool emitRexIfNeeded(ref fp.dynarray.DynamicArray!ubyte bytes, bool wide, ubyte reg, ubyte rm, bool forceByteRex = false) {
	immutable rex = rexByte(wide, reg, rm);
	if (rex != 0x40 || forceByteRex) return putByte(bytes, rex);
	return true;
}

private bool emitMemDisp(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte regField, ubyte baseReg, int disp) {
	immutable lowBase = cast(ubyte) (baseReg & 7);
	if (disp == 0 && lowBase != 5) {
		if (!putByte(bytes, modRm(0, regField, lowBase))) return false;
		if (lowBase == 4) return putByte(bytes, 0x24);
		return true;
	}
	if (disp >= byte.min && disp <= byte.max) {
		if (!putByte(bytes, modRm(1, regField, lowBase))) return false;
		if (lowBase == 4 && !putByte(bytes, 0x24)) return false;
		return putByte(bytes, cast(ubyte) cast(byte) disp);
	}
	if (!putByte(bytes, modRm(2, regField, lowBase))) return false;
	if (lowBase == 4 && !putByte(bytes, 0x24)) return false;
	return putU32(bytes, cast(uint) disp);
}

private bool emitPushReg(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg) {
	return emitRexIfNeeded(bytes, false, 0, reg) && putByte(bytes, cast(ubyte) (0x50 + (reg & 7)));
}

private bool emitPopReg(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg) {
	return emitRexIfNeeded(bytes, false, 0, reg) && putByte(bytes, cast(ubyte) (0x58 + (reg & 7)));
}

private bool emitMovRR(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ubyte source) {
	if (target == source) return true;
	return putByte(bytes, rexByte(true, source, target)) && putByte(bytes, 0x89) && putByte(bytes, modRm(3, source, target));
}

private bool emitMovImm64(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ulong value) {
	if (value == 0)
		return emitRexIfNeeded(bytes, false, target, target) && putByte(bytes, 0x31) && putByte(bytes, modRm(3, target, target));
	if (value <= uint.max)
		return emitRexIfNeeded(bytes, false, 0, target) && putByte(bytes, cast(ubyte) (0xB8 + (target & 7))) && putU32(bytes, cast(uint) value);
	return putByte(bytes, rexByte(true, 0, target)) && putByte(bytes, cast(ubyte) (0xB8 + (target & 7))) && putU64(bytes, value);
}

private bool emitLeaMem(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ubyte baseReg, int disp) {
	return putByte(bytes, rexByte(true, target, baseReg)) && putByte(bytes, 0x8D) && emitMemDisp(bytes, target, baseReg, disp);
}

private bool emitLoad64(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ubyte baseReg, int disp) {
	return putByte(bytes, rexByte(true, target, baseReg)) && putByte(bytes, 0x8B) && emitMemDisp(bytes, target, baseReg, disp);
}

private bool emitStore64(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte source) {
	return putByte(bytes, rexByte(true, source, baseReg)) && putByte(bytes, 0x89) && emitMemDisp(bytes, source, baseReg, disp);
}

private bool emitLoadSized(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ubyte baseReg, int disp, ulong width) {
	if (width <= 8)
		return putByte(bytes, rexByte(true, target, baseReg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xB6) && emitMemDisp(bytes, target, baseReg, disp);
	if (width <= 16)
		return putByte(bytes, rexByte(true, target, baseReg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xB7) && emitMemDisp(bytes, target, baseReg, disp);
	if (width <= 32)
		return emitRexIfNeeded(bytes, false, target, baseReg) && putByte(bytes, 0x8B) && emitMemDisp(bytes, target, baseReg, disp);
	return emitLoad64(bytes, target, baseReg, disp);
}

private bool emitStoreSized(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte source, ulong width) {
	if (width <= 8)
		return emitRexIfNeeded(bytes, false, source, baseReg, source >= 4) && putByte(bytes, 0x88) && emitMemDisp(bytes, source, baseReg, disp);
	if (width <= 16)
		return putByte(bytes, 0x66) && emitRexIfNeeded(bytes, false, source, baseReg) && putByte(bytes, 0x89) && emitMemDisp(bytes, source, baseReg, disp);
	if (width <= 32)
		return emitRexIfNeeded(bytes, false, source, baseReg) && putByte(bytes, 0x89) && emitMemDisp(bytes, source, baseReg, disp);
	return emitStore64(bytes, baseReg, disp, source);
}

private bool emitAluRR(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte opcode, ubyte target, ubyte source) {
	return putByte(bytes, rexByte(true, source, target)) && putByte(bytes, opcode) && putByte(bytes, modRm(3, source, target));
}

private bool emitAluImm32(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte subOp, ubyte target, int imm) {
	if (imm >= byte.min && imm <= byte.max)
		return putByte(bytes, rexByte(true, 0, target)) && putByte(bytes, 0x83) && putByte(bytes, modRm(3, subOp, target)) && putByte(bytes, cast(ubyte) cast(byte) imm);
	return putByte(bytes, rexByte(true, 0, target)) && putByte(bytes, 0x81) && putByte(bytes, modRm(3, subOp, target)) && putU32(bytes, cast(uint) imm);
}

private bool emitShiftImm(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte subOp, ubyte target, ubyte count) {
	return putByte(bytes, rexByte(true, 0, target)) && putByte(bytes, 0xC1) && putByte(bytes, modRm(3, subOp, target)) && putByte(bytes, count);
}

private bool emitShiftCl(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte subOp, ubyte target) {
	return putByte(bytes, rexByte(true, 0, target)) && putByte(bytes, 0xD3) && putByte(bytes, modRm(3, subOp, target));
}

private bool emitUnaryF7(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte subOp, ubyte reg) {
	return putByte(bytes, rexByte(true, 0, reg)) && putByte(bytes, 0xF7) && putByte(bytes, modRm(3, subOp, reg));
}

private bool emitSetCC(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte cc, ubyte target) {
	return emitRexIfNeeded(bytes, false, 0, target, target >= 4)
		&& putByte(bytes, 0x0F) && putByte(bytes, cast(ubyte) (0x90 + cc)) && putByte(bytes, modRm(3, 0, target))
		&& putByte(bytes, rexByte(true, target, target)) && putByte(bytes, 0x0F) && putByte(bytes, 0xB6) && putByte(bytes, modRm(3, target, target));
}

private bool emitJccRel8(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte cc, byte disp) {
	return putByte(bytes, cast(ubyte) (0x70 + cc)) && putByte(bytes, cast(ubyte) disp);
}

private bool emitJmpRel8(ref fp.dynarray.DynamicArray!ubyte bytes, byte disp) {
	return putByte(bytes, 0xEB) && putByte(bytes, cast(ubyte) disp);
}

private bool emitJccRel32(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte cc, int disp) {
	return putByte(bytes, 0x0F) && putByte(bytes, cast(ubyte) (0x80 + cc)) && putU32(bytes, cast(uint) disp);
}

private bool emitJmpRel32(ref fp.dynarray.DynamicArray!ubyte bytes, int disp) {
	return putByte(bytes, 0xE9) && putU32(bytes, cast(uint) disp);
}

private bool emitCallReg(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg) {
	return emitRexIfNeeded(bytes, false, 0, reg) && putByte(bytes, 0xFF) && putByte(bytes, modRm(3, 2, reg));
}

private bool emitJmpReg(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg) {
	return emitRexIfNeeded(bytes, false, 0, reg) && putByte(bytes, 0xFF) && putByte(bytes, modRm(3, 4, reg));
}

private bool emitXmmMove(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte target, ubyte source) {
	if (target == source) return true;
	return putByte(bytes, 0x66) && emitRexIfNeeded(bytes, false, target, source) && putByte(bytes, 0x0F) && putByte(bytes, 0x28) && putByte(bytes, modRm(3, target, source));
}

private bool emitXmmLoad64(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte targetXmm, ubyte baseReg, int disp) {
	return putByte(bytes, 0xF2) && emitRexIfNeeded(bytes, false, targetXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x10) && emitMemDisp(bytes, targetXmm, baseReg, disp);
}

private bool emitXmmStore64(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte sourceXmm) {
	return putByte(bytes, 0xF2) && emitRexIfNeeded(bytes, false, sourceXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x11) && emitMemDisp(bytes, sourceXmm, baseReg, disp);
}

private bool emitXmmLoad32(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte targetXmm, ubyte baseReg, int disp) {
	return putByte(bytes, 0xF3) && emitRexIfNeeded(bytes, false, targetXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x10) && emitMemDisp(bytes, targetXmm, baseReg, disp);
}

private bool emitXmmStore32(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte sourceXmm) {
	return putByte(bytes, 0xF3) && emitRexIfNeeded(bytes, false, sourceXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x11) && emitMemDisp(bytes, sourceXmm, baseReg, disp);
}

private bool emitXmmLoad128(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte targetXmm, ubyte baseReg, int disp) {
	return putByte(bytes, 0xF3) && emitRexIfNeeded(bytes, false, targetXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x6F) && emitMemDisp(bytes, targetXmm, baseReg, disp);
}

private bool emitXmmStore128(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte sourceXmm) {
	return putByte(bytes, 0xF3) && emitRexIfNeeded(bytes, false, sourceXmm, baseReg) && putByte(bytes, 0x0F) && putByte(bytes, 0x7F) && emitMemDisp(bytes, sourceXmm, baseReg, disp);
}

private bool emitMovGprToXmm(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte targetXmm, ubyte sourceGpr, bool is64) {
	return putByte(bytes, 0x66) && emitRexIfNeeded(bytes, is64, targetXmm, sourceGpr) && putByte(bytes, 0x0F) && putByte(bytes, 0x6E) && putByte(bytes, modRm(3, targetXmm, sourceGpr));
}

private bool emitMovXmmToGpr(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte targetGpr, ubyte sourceXmm, bool is64) {
	return putByte(bytes, 0x66) && emitRexIfNeeded(bytes, is64, sourceXmm, targetGpr) && putByte(bytes, 0x0F) && putByte(bytes, 0x7E) && putByte(bytes, modRm(3, sourceXmm, targetGpr));
}

private bool emitSseScalar(ref fp.dynarray.DynamicArray!ubyte bytes, bool isDouble, ubyte opcode, ubyte targetXmm, ubyte sourceXmm) {
	return putByte(bytes, isDouble ? 0xF2 : 0xF3) && emitRexIfNeeded(bytes, false, targetXmm, sourceXmm) && putByte(bytes, 0x0F) && putByte(bytes, opcode) && putByte(bytes, modRm(3, targetXmm, sourceXmm));
}

private bool emitUcomis(ref fp.dynarray.DynamicArray!ubyte bytes, bool isDouble, ubyte firstXmm, ubyte secondXmm) {
	if (isDouble && !putByte(bytes, 0x66)) return false;
	return emitRexIfNeeded(bytes, false, firstXmm, secondXmm) && putByte(bytes, 0x0F) && putByte(bytes, 0x2E) && putByte(bytes, modRm(3, firstXmm, secondXmm));
}

private bool emitZeroExtendWidth(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg, ulong width) {
	if (width >= 64) return true;
	if (width == 8) return putByte(bytes, rexByte(true, reg, reg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xB6) && putByte(bytes, modRm(3, reg, reg));
	if (width == 16) return putByte(bytes, rexByte(true, reg, reg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xB7) && putByte(bytes, modRm(3, reg, reg));
	if (width == 32) return emitRexIfNeeded(bytes, false, reg, reg) && putByte(bytes, 0x89) && putByte(bytes, modRm(3, reg, reg));
	immutable mask = doir.core.primitives.maskOf(width);
	if (mask <= int.max) return emitAluImm32(bytes, 4, reg, cast(int) mask);
	return emitShiftImm(bytes, 4, reg, cast(ubyte) (64 - width)) && emitShiftImm(bytes, 5, reg, cast(ubyte) (64 - width));
}

private bool emitSignExtendWidth(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte reg, ulong width) {
	if (width >= 64) return true;
	if (width == 8) return putByte(bytes, rexByte(true, reg, reg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xBE) && putByte(bytes, modRm(3, reg, reg));
	if (width == 16) return putByte(bytes, rexByte(true, reg, reg)) && putByte(bytes, 0x0F) && putByte(bytes, 0xBF) && putByte(bytes, modRm(3, reg, reg));
	if (width == 32) return putByte(bytes, rexByte(true, reg, reg)) && putByte(bytes, 0x63) && putByte(bytes, modRm(3, reg, reg));
	return emitShiftImm(bytes, 4, reg, cast(ubyte) (64 - width)) && emitShiftImm(bytes, 7, reg, cast(ubyte) (64 - width));
}


// --- W^X lazy stub and generic C-ABI invoker encoders ------------------------

private bool encodeLazyStubBytes(ref fp.dynarray.DynamicArray!ubyte bytes, doir.core.regalloc.X64Abi abi, size_t slot, ulong callbackAddress, ulong contextAddress) {
	if (abi == doir.core.regalloc.X64Abi.win64) {
		static immutable ubyte[4] winRegs = [regRcx, regRdx, regR8, regR9];
		foreach (reg; winRegs)
			if (!emitPushReg(bytes, reg)) return false;
		// 4 pushes (32) + return addr (8) = 40; sub 104 -> 16-byte aligned with 32 shadow + 64 xmm0..3.
		if (!emitAluImm32(bytes, 5, regRsp, 104)) return false;
		foreach (ubyte index; 0 .. 4)
			if (!emitXmmStore128(bytes, regRsp, 32 + index * 16, index)) return false;
		if (!emitMovImm64(bytes, regRcx, contextAddress) || !emitMovImm64(bytes, regRdx, slot) || !emitMovImm64(bytes, regRax, callbackAddress) || !emitCallReg(bytes, regRax))
			return false;
		foreach (ubyte index; 0 .. 4)
			if (!emitXmmLoad128(bytes, index, regRsp, 32 + index * 16)) return false;
		if (!emitAluImm32(bytes, 0, regRsp, 104)) return false;
		foreach_reverse (reg; winRegs)
			if (!emitPopReg(bytes, reg)) return false;
	} else {
		static immutable ubyte[6] sysvRegs = [regRdi, regRsi, regRdx, regRcx, regR8, regR9];
		foreach (reg; sysvRegs)
			if (!emitPushReg(bytes, reg)) return false;
		// 6 pushes (48) + return addr (8) = 56; sub 136 -> 16-byte aligned with 128 bytes for xmm0..7.
		if (!emitAluImm32(bytes, 5, regRsp, 136)) return false;
		foreach (ubyte index; 0 .. 8)
			if (!emitXmmStore128(bytes, regRsp, index * 16, index)) return false;
		if (!emitMovImm64(bytes, regRdi, contextAddress) || !emitMovImm64(bytes, regRsi, slot) || !emitMovImm64(bytes, regRax, callbackAddress) || !emitCallReg(bytes, regRax))
			return false;
		foreach (ubyte index; 0 .. 8)
			if (!emitXmmLoad128(bytes, index, regRsp, index * 16)) return false;
		if (!emitAluImm32(bytes, 0, regRsp, 136)) return false;
		foreach_reverse (reg; sysvRegs)
			if (!emitPopReg(bytes, reg)) return false;
	}
	// If compilation returned null, return 0 safely; otherwise tail-jump into the compiled function.
	return emitAluRR(bytes, 0x85, regRax, regRax) && emitJccRel8(bytes, condE, 2) && emitJmpReg(bytes, regRax) && putByte(bytes, 0xC3);
}

private bool emitStoreByteImm(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte baseReg, int disp, ubyte value) {
	return emitRexIfNeeded(bytes, false, 0, baseReg) && putByte(bytes, 0xC6) && emitMemDisp(bytes, 0, baseReg, disp) && putByte(bytes, value);
}

private bool ensureRuntimeStubs(ref NativeRuntime runtime) {
	if (fp.dynarray.size(runtime.invokerCode) == 0) {
		fp.dynarray.DynamicArray!ubyte scratch;
		scope(exit) fp.dynarray.free(scratch);
		immutable encoded = runtime.abi == doir.core.regalloc.X64Abi.win64 ? encodeWin64Invoker(scratch) : encodeSysVInvoker(scratch);
		if (!encoded || !sealExecutableBuffer(scratch, runtime.invokerCode)) return false;
	}
	if (fp.dynarray.size(runtime.unwindStubCode) == 0) {
		fp.dynarray.DynamicArray!ubyte scratch;
		scope(exit) fp.dynarray.free(scratch);
		if (!encodeUnwindStub(scratch, runtime.abi) || !sealExecutableBuffer(scratch, runtime.unwindStubCode)) return false;
	}
	if (fp.dynarray.size(runtime.pollStubCode) == 0) {
		fp.dynarray.DynamicArray!ubyte scratch;
		scope(exit) fp.dynarray.free(scratch);
		if (!encodePollStub(scratch, runtime.abi) || !sealExecutableBuffer(scratch, runtime.pollStubCode)) return false;
	}
	return true;
}

private bool encodeUnwindStub(ref fp.dynarray.DynamicArray!ubyte bytes, doir.core.regalloc.X64Abi abi) {
	immutable frameReg = abi == doir.core.regalloc.X64Abi.win64 ? regRcx : regRdi;
	if (abi == doir.core.regalloc.X64Abi.win64) {
		foreach (ubyte i; 0 .. 10)
			if (!emitXmmLoad128(bytes, cast(ubyte) (6 + i), frameReg, cast(int) (TrapUnwindFrame.xmm.offsetof + i * 16))) return false;
		if (!emitLoad64(bytes, regRdi, frameReg, cast(int) TrapUnwindFrame.rdi.offsetof)
			|| !emitLoad64(bytes, regRsi, frameReg, cast(int) TrapUnwindFrame.rsi.offsetof))
			return false;
	}
	return emitLoad64(bytes, regRbx, frameReg, cast(int) TrapUnwindFrame.rbx.offsetof)
		&& emitLoad64(bytes, regRbp, frameReg, cast(int) TrapUnwindFrame.rbp.offsetof)
		&& emitLoad64(bytes, regRsp, frameReg, cast(int) TrapUnwindFrame.rsp.offsetof)
		&& emitLoad64(bytes, regR12, frameReg, cast(int) TrapUnwindFrame.r12.offsetof)
		&& emitLoad64(bytes, regR13, frameReg, cast(int) TrapUnwindFrame.r13.offsetof)
		&& emitLoad64(bytes, regR14, frameReg, cast(int) TrapUnwindFrame.r14.offsetof)
		&& emitLoad64(bytes, regR15, frameReg, cast(int) TrapUnwindFrame.r15.offsetof)
		&& emitLoad64(bytes, regRax, frameReg, cast(int) TrapUnwindFrame.rip.offsetof)
		&& emitJmpReg(bytes, regRax);
}

private bool encodePollStub(ref fp.dynarray.DynamicArray!ubyte bytes, doir.core.regalloc.X64Abi abi) {
	immutable checkAddr = cast(ulong) cast(size_t) &helperCheckDeadline;
	if (abi == doir.core.regalloc.X64Abi.win64) {
		static immutable ubyte[7] saved = [regRax, regRcx, regRdx, regR8, regR9, regR10, regR11];
		foreach (reg; saved)
			if (!emitPushReg(bytes, reg)) return false;
		if (!emitAluImm32(bytes, 5, regRsp, 128)) return false;
		foreach (ubyte i; 0 .. 6)
			if (!emitXmmStore128(bytes, regRsp, 32 + i * 16, i)) return false;
		if (!emitMovRR(bytes, regRcx, regR11) || !emitMovImm64(bytes, regRax, checkAddr) || !emitCallReg(bytes, regRax)) return false;
		foreach (ubyte i; 0 .. 6)
			if (!emitXmmLoad128(bytes, i, regRsp, 32 + i * 16)) return false;
		if (!emitAluImm32(bytes, 0, regRsp, 128)) return false;
		foreach_reverse (reg; saved)
			if (!emitPopReg(bytes, reg)) return false;
		return putByte(bytes, 0xC3);
	}
	static immutable ubyte[9] saved = [regRax, regRcx, regRdx, regRsi, regRdi, regR8, regR9, regR10, regR11];
	foreach (reg; saved)
		if (!emitPushReg(bytes, reg)) return false;
	if (!emitAluImm32(bytes, 5, regRsp, 224)) return false;
	foreach (ubyte i; 0 .. 14)
		if (!emitXmmStore128(bytes, regRsp, i * 16, i)) return false;
	if (!emitMovRR(bytes, regRdi, regR11) || !emitMovImm64(bytes, regRax, checkAddr) || !emitCallReg(bytes, regRax)) return false;
	foreach (ubyte i; 0 .. 14)
		if (!emitXmmLoad128(bytes, i, regRsp, i * 16)) return false;
	if (!emitAluImm32(bytes, 0, regRsp, 224)) return false;
	foreach_reverse (reg; saved)
		if (!emitPopReg(bytes, reg)) return false;
	return putByte(bytes, 0xC3);
}

private bool encodeInvokerStackLoop(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte countReg, ubyte basePtrReg, ubyte tempReg) {
	if (!emitAluRR(bytes, 0x85, countReg, countReg)) return false;
	immutable skipStackJump = fp.dynarray.size(bytes);
	if (!emitJccRel32(bytes, condE, 0)) return false;
	if (!emitMovRR(bytes, regRax, countReg) || !emitAluImm32(bytes, 4, regRax, 1) || !emitAluRR(bytes, 0x85, regRax, regRax)) return false;
	immutable evenJump = fp.dynarray.size(bytes);
	if (!emitJccRel32(bytes, condE, 0)) return false;
	if (!emitAluImm32(bytes, 5, regRsp, 8)) return false;
	patchU32(bytes, evenJump + 2, cast(uint) (fp.dynarray.size(bytes) - (evenJump + 6)));
	immutable loopStart = fp.dynarray.size(bytes);
	if (!emitAluImm32(bytes, 5, countReg, 1)) return false;
	if (!emitMovRR(bytes, regRax, countReg) || !emitShiftImm(bytes, 4, regRax, 3) || !emitAluRR(bytes, 0x01, regRax, basePtrReg)) return false;
	if (!emitLoad64(bytes, tempReg, regRax, 0) || !emitPushReg(bytes, tempReg)) return false;
	if (!emitAluRR(bytes, 0x85, countReg, countReg)) return false;
	if (!emitJccRel32(bytes, condNE, cast(int) (cast(ptrdiff_t) loopStart - cast(ptrdiff_t) (fp.dynarray.size(bytes) + 6)))) return false;
	patchU32(bytes, skipStackJump + 2, cast(uint) (fp.dynarray.size(bytes) - (skipStackJump + 6)));
	return true;
}

private bool encodeSaveUnwindFrame(ref fp.dynarray.DynamicArray!ubyte bytes, bool isWin, ref size_t leaDispOffset) {
	if (!emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rbx.offsetof, regRbx)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rbp.offsetof, regRbp)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rsp.offsetof, regRsp)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.r12.offsetof, regR12)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.r13.offsetof, regR13)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.r14.offsetof, regR14)
		|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.r15.offsetof, regR15))
		return false;
	if (isWin) {
		if (!emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rdi.offsetof, regRdi)
			|| !emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rsi.offsetof, regRsi))
			return false;
		foreach (ubyte i; 0 .. 10)
			if (!emitXmmStore128(bytes, regR14, cast(int) (TrapUnwindFrame.xmm.offsetof + i * 16), cast(ubyte) (6 + i))) return false;
	}
	// lea rax, [rip + trapLanding]
	if (!putByte(bytes, 0x48) || !putByte(bytes, 0x8D) || !putByte(bytes, 0x05)) return false;
	leaDispOffset = fp.dynarray.size(bytes);
	return putU32(bytes, 0)
		&& emitStore64(bytes, regR14, cast(int) TrapUnwindFrame.rip.offsetof, regRax)
		&& emitStoreByteImm(bytes, regR14, cast(int) TrapUnwindFrame.active.offsetof, 1);
}

private bool encodeInvokerCallAndTrap(ref fp.dynarray.DynamicArray!ubyte bytes, size_t leaDispOffset) {
	if (!emitCallReg(bytes, regR12) || !emitAluRR(bytes, 0x85, regR13, regR13)) return false;
	immutable skipFloatRet = fp.dynarray.size(bytes);
	if (!emitJccRel32(bytes, condE, 0) || !emitMovXmmToGpr(bytes, regRax, 0, true)) return false;
	patchU32(bytes, skipFloatRet + 2, cast(uint) (fp.dynarray.size(bytes) - (skipFloatRet + 6)));
	immutable normalExitJump = fp.dynarray.size(bytes);
	if (!emitJmpRel32(bytes, 0)) return false;
	immutable trapLanding = fp.dynarray.size(bytes);
	patchU32(bytes, leaDispOffset, cast(uint) cast(int) (cast(ptrdiff_t) trapLanding - cast(ptrdiff_t) (leaDispOffset + 4)));
	if (!emitMovImm64(bytes, regRax, 0)) return false;
	patchU32(bytes, normalExitJump + 1, cast(uint) (fp.dynarray.size(bytes) - (normalExitJump + 5)));
	return emitStoreByteImm(bytes, regR14, cast(int) TrapUnwindFrame.active.offsetof, 0);
}

private bool encodeInvokerLoadHeader(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte argReg) {
	return emitLoad64(bytes, regR12, argReg, cast(int) InvokerArgs.target.offsetof)
		&& emitLoad64(bytes, regR13, argReg, cast(int) InvokerArgs.returnsFloat.offsetof)
		&& emitLoad64(bytes, regR14, argReg, cast(int) InvokerArgs.unwind.offsetof)
		&& emitMovRR(bytes, regR15, argReg);
}

private bool encodeSysVInvoker(ref fp.dynarray.DynamicArray!ubyte bytes) {
	// Signature: ulong invoke(rdi = InvokerArgs*)
	static immutable ubyte[6] saved = [regRbp, regRbx, regR12, regR13, regR14, regR15];
	if (!emitPushReg(bytes, regRbp) || !emitMovRR(bytes, regRbp, regRsp)) return false;
	foreach (reg; saved[1 .. $])
		if (!emitPushReg(bytes, reg)) return false;
	if (!emitAluImm32(bytes, 5, regRsp, 8) || !encodeInvokerLoadHeader(bytes, regRdi)) return false;
	size_t leaDispOffset = 0;
	if (!encodeSaveUnwindFrame(bytes, false, leaDispOffset)) return false;
	if (!emitLoad64(bytes, regR8, regR15, cast(int) InvokerArgs.stackCount.offsetof)
		|| !emitLoad64(bytes, regRcx, regR15, cast(int) InvokerArgs.stackSlots.offsetof)
		|| !encodeInvokerStackLoop(bytes, regR8, regRcx, regR10))
		return false;
	if (!emitLoad64(bytes, regRdx, regR15, cast(int) InvokerArgs.xmmSlots.offsetof)) return false;
	foreach (ubyte index; 0 .. 8)
		if (!emitXmmLoad64(bytes, index, regRdx, index * 8)) return false;
	if (!emitLoad64(bytes, regRsi, regR15, cast(int) InvokerArgs.gprSlots.offsetof)
		|| !emitLoad64(bytes, regRdi, regRsi, 0) || !emitLoad64(bytes, regRdx, regRsi, 16)
		|| !emitLoad64(bytes, regRcx, regRsi, 24) || !emitLoad64(bytes, regR8, regRsi, 32)
		|| !emitLoad64(bytes, regR9, regRsi, 40) || !emitLoad64(bytes, regRsi, regRsi, 8))
		return false;
	if (!encodeInvokerCallAndTrap(bytes, leaDispOffset) || !emitLeaMem(bytes, regRsp, regRbp, -40)) return false;
	foreach_reverse (reg; saved)
		if (!emitPopReg(bytes, reg)) return false;
	return putByte(bytes, 0xC3);
}

private bool encodeWin64Invoker(ref fp.dynarray.DynamicArray!ubyte bytes) {
	// Signature: ulong invoke(rcx = InvokerArgs*)
	static immutable ubyte[8] saved = [regRbp, regRbx, regRdi, regRsi, regR12, regR13, regR14, regR15];
	if (!emitPushReg(bytes, regRbp) || !emitMovRR(bytes, regRbp, regRsp)) return false;
	foreach (reg; saved[1 .. $])
		if (!emitPushReg(bytes, reg)) return false;
	if (!emitAluImm32(bytes, 5, regRsp, 168)) return false;
	foreach (ubyte i; 0 .. 10)
		if (!emitXmmStore128(bytes, regRbp, -72 - i * 16, cast(ubyte) (6 + i))) return false;
	if (!encodeInvokerLoadHeader(bytes, regRcx)) return false;
	size_t leaDispOffset = 0;
	if (!encodeSaveUnwindFrame(bytes, true, leaDispOffset)) return false;
	if (!emitLoad64(bytes, regR10, regR15, cast(int) InvokerArgs.stackCount.offsetof)
		|| !emitLoad64(bytes, regR9, regR15, cast(int) InvokerArgs.stackSlots.offsetof)
		|| !encodeInvokerStackLoop(bytes, regR10, regR9, regR11) || !emitAluImm32(bytes, 5, regRsp, 32))
		return false;
	if (!emitLoad64(bytes, regR8, regR15, cast(int) InvokerArgs.xmmSlots.offsetof)) return false;
	foreach (ubyte index; 0 .. 4)
		if (!emitXmmLoad64(bytes, index, regR8, index * 8)) return false;
	if (!emitLoad64(bytes, regRdx, regR15, cast(int) InvokerArgs.gprSlots.offsetof)
		|| !emitLoad64(bytes, regRcx, regRdx, 0) || !emitLoad64(bytes, regR8, regRdx, 16)
		|| !emitLoad64(bytes, regR9, regRdx, 24) || !emitLoad64(bytes, regRdx, regRdx, 8))
		return false;
	if (!encodeInvokerCallAndTrap(bytes, leaDispOffset)) return false;
	foreach (ubyte i; 0 .. 10)
		if (!emitXmmLoad128(bytes, cast(ubyte) (6 + i), regRbp, -72 - i * 16)) return false;
	if (!emitLeaMem(bytes, regRsp, regRbp, -56)) return false;
	foreach_reverse (reg; saved)
		if (!emitPopReg(bytes, reg)) return false;
	return putByte(bytes, 0xC3);
}


// --- emitter state, frame setup, and operand helpers -------------------------

private struct LabelTarget {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	size_t byteOffset = 0;
}

private struct BranchPatch {
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	size_t dispOffset = 0;
	bool toEpilogue = false;
}

private struct Destination {
	uint spillOffset = 0;
	ubyte register = 0;
	bool isFloat = false;
	bool isSpilled = false;
	bool valid = false;
}

private struct Emitter {
	doir.core.evaluation.Evaluation* evaluation = null;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	const(doir.core.regalloc.AllocationResult)* allocation = null;
	const(doir.core.regalloc.RegisterProfile)* profile = null;
	NativeRuntime* runtime = null;
	doir.core.regalloc.SlotResolver resolveSlot = null;
	void* slotContext = null;
	fp.dynarray.DynamicArray!ubyte bytes;
	fp.dynarray.DynamicArray!LabelTarget labels;
	fp.dynarray.DynamicArray!BranchPatch patches;
	ubyte[16] savedGprs;
	ubyte[16] savedXmms;
	size_t savedGprCount = 0;
	size_t savedXmmCount = 0;
	int frameBaseDisp = 0;
	uint subRspBytes = 0;
	size_t epilogueOffset = 0;
}

private void freeEmitter(ref Emitter emitter) {
	fp.dynarray.free(emitter.bytes);
	fp.dynarray.free(emitter.labels);
	fp.dynarray.free(emitter.patches);
}

private bool failCompile(ref Emitter emitter, ecrs.registry.EntityId site, string message, string hint) {
	cast(void) doir.core.evaluation.report(*emitter.evaluation, site, diagnose.Kind.error, message, hint);
	return false;
}

private int localDisp(ref const Emitter emitter, uint offset) {
	return -emitter.frameBaseDisp + cast(int) offset;
}

private void prepareFrame(ref Emitter emitter) {
	emitter.savedGprCount = 0;
	emitter.savedXmmCount = 0;
	foreach (uint reg; 0 .. 16)
		if (doir.core.regalloc.hasMaskBit(emitter.allocation.usedCalleeSavedMask, reg))
			emitter.savedGprs[emitter.savedGprCount++] = cast(ubyte) reg;
	foreach (uint reg; 16 .. 32)
		if (doir.core.regalloc.hasMaskBit(emitter.allocation.usedCalleeSavedMask, reg))
			emitter.savedXmms[emitter.savedXmmCount++] = cast(ubyte) (reg - xmmBase);
	immutable gprBytes = cast(uint) (emitter.savedGprCount * 8);
	immutable xmmBytes = cast(uint) (emitter.savedXmmCount * 16);
	immutable shadowBytes = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64 ? 32u : 0u;
	immutable total = cast(uint) fp.algorithms.alignUp(gprBytes + xmmBytes + emitter.allocation.stackFrameBytes + shadowBytes, 16);
	emitter.subRspBytes = total - gprBytes;
	emitter.frameBaseDisp = cast(int) (gprBytes + xmmBytes + emitter.allocation.stackFrameBytes);
}

private bool isFloatEntity(ref Emitter emitter, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, entity);
	return declared !is null && doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).float_;
}

private Destination destinationOf(ref Emitter emitter, ecrs.registry.EntityId statement) {
	const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*emitter.evaluation.store, statement, emitter.profile.targetIndex);
	if (phys is null) return Destination.init;
	immutable floatFlag = isFloatEntity(emitter, statement);
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
		return Destination(phys.value, floatFlag ? xmmScratchA : regRax, floatFlag, true, true);
	immutable rawReg = cast(ubyte) (floatFlag ? phys.value - xmmBase : phys.value);
	return Destination(0, rawReg, floatFlag, false, true);
}

private bool commitDestination(ref Emitter emitter, Destination target) {
	if (!target.valid || !target.isSpilled) return true;
	if (target.isFloat) return emitXmmStore64(emitter.bytes, regRbp, localDisp(emitter, target.spillOffset), target.register);
	return emitStore64(emitter.bytes, regRbp, localDisp(emitter, target.spillOffset), target.register);
}

private ulong resolveStaticAddress(ref Emitter emitter, ecrs.registry.EntityId slotEntity, ulong byteOffset) @trusted {
	const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*emitter.evaluation.store, slotEntity);
	if (slot is null) return 0;
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
		immutable access = slot.role == doir.core.components.types.StaticRole.readOnly
			? doir.core.std.memory.AccessMode.readOnly : doir.core.std.memory.AccessMode.readWrite;
		ubyte* base = doir.core.std.memory.registerStatic(*emitter.runtime.comptimeMemory, slotEntity, fp.dynarray.slice(slot.bytes), cast(size_t) slot.sizeBytes, cast(size_t) slot.alignBytes, access);
		return base is null ? 0 : cast(ulong) cast(size_t) (base + cast(size_t) byteOffset);
	}
	foreach (ref existing; fp.dynarray.slice(emitter.runtime.staticBackings))
		if (existing.entity == slotEntity)
			return cast(ulong) cast(size_t) (existing.data + cast(size_t) byteOffset);
	immutable sizeBytes = slot.sizeBytes == 0 ? 1 : cast(size_t) slot.sizeBytes;
	immutable alignBytes = slot.alignBytes == 0 ? 1 : cast(size_t) slot.alignBytes;
	ubyte* storage = doir.core.std.memory.runtimeAllocate(sizeBytes, alignBytes);
	if (storage is null) return 0;
	const initial = fp.dynarray.slice(slot.bytes);
	immutable copyBytes = initial.length < sizeBytes ? initial.length : sizeBytes;
	if (copyBytes > 0) fp.lifecycle.copy(storage[0 .. copyBytes], initial[0 .. copyBytes]);
	if (!fp.dynarray.pushBack(emitter.runtime.staticBackings, StaticBacking(slotEntity, storage, sizeBytes))) {
		doir.core.std.memory.runtimeFree(storage);
		return 0;
	}
	return cast(ulong) cast(size_t) (storage + cast(size_t) byteOffset);
}

private ulong comptimeBitsOf(ref Emitter emitter, ref const doir.core.components.semantics.Comptime constant) {
	if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) return cast(ulong) constant.entity;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer)
		return resolveStaticAddress(emitter, constant.entity, constant.bits);
	return constant.bits;
}

private bool loadGprOperand(ref Emitter emitter, ecrs.registry.EntityId operand, ubyte targetGpr) {
	auto store = emitter.evaluation.store;
	if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			return emitLoad64(emitter.bytes, targetGpr, regRbp, localDisp(emitter, phys.value));
		if (phys.value >= xmmBase)
			return emitMovXmmToGpr(emitter.bytes, targetGpr, cast(ubyte) (phys.value - xmmBase), true);
		return emitMovRR(emitter.bytes, targetGpr, cast(ubyte) phys.value);
	}
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand))
		return emitMovImm64(emitter.bytes, targetGpr, comptimeBitsOf(emitter, *constant));
	return emitMovImm64(emitter.bytes, targetGpr, 0);
}

private bool loadXmmOperand(ref Emitter emitter, ecrs.registry.EntityId operand, ubyte targetXmm, bool isDouble) {
	auto store = emitter.evaluation.store;
	if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, operand, emitter.profile.targetIndex)) {
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			return isDouble ? emitXmmLoad64(emitter.bytes, targetXmm, regRbp, localDisp(emitter, phys.value)) : emitXmmLoad32(emitter.bytes, targetXmm, regRbp, localDisp(emitter, phys.value));
		if (phys.value >= xmmBase)
			return emitXmmMove(emitter.bytes, targetXmm, cast(ubyte) (phys.value - xmmBase));
		return emitMovGprToXmm(emitter.bytes, targetXmm, cast(ubyte) phys.value, isDouble);
	}
	ulong bits = 0;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand)) bits = constant.bits;
	return emitMovImm64(emitter.bytes, regRax, bits) && emitMovGprToXmm(emitter.bytes, targetXmm, regRax, isDouble);
}


// --- prologue, epilogue, and parallel register moves -------------------------

private bool emitParallelMoves(ref fp.dynarray.DynamicArray!ubyte bytes, ubyte[] sources, ubyte[] targets, ubyte scratch, bool isXmm) {
	bool[16] done = false;
	immutable count = sources.length;
	size_t remaining = 0;
	foreach (i; 0 .. count) {
		if (sources[i] == targets[i]) done[i] = true;
		else ++remaining;
	}
	while (remaining > 0) {
		bool progressed = false;
		foreach (i; 0 .. count) {
			if (done[i]) continue;
			bool blocked = false;
			foreach (j; 0 .. count)
				if (!done[j] && j != i && sources[j] == targets[i]) {
					blocked = true;
					break;
				}
			if (blocked) continue;
			immutable ok = isXmm ? emitXmmMove(bytes, targets[i], sources[i]) : emitMovRR(bytes, targets[i], sources[i]);
			if (!ok) return false;
			done[i] = true;
			--remaining;
			progressed = true;
		}
		if (progressed) continue;
		foreach (i; 0 .. count) {
			if (done[i]) continue;
			immutable saved = isXmm ? emitXmmMove(bytes, scratch, sources[i]) : emitMovRR(bytes, scratch, sources[i]);
			if (!saved) return false;
			immutable broken = sources[i];
			foreach (j; 0 .. count)
				if (!done[j] && sources[j] == broken) sources[j] = scratch;
			break;
		}
	}
	return true;
}

private bool emitDeadlinePoll(ref Emitter emitter) {
	if (!emitter.runtime.comptimeMode) return true;
	immutable pollStub = cast(ulong) cast(size_t) fp.dynarray.slice(emitter.runtime.pollStubCode).ptr;
	if (!emitMovImm64(emitter.bytes, regR11, cast(ulong) cast(size_t) &emitter.runtime.pollCounter)) return false;
	// dec dword ptr [r11]
	if (!putByte(emitter.bytes, 0x41) || !putByte(emitter.bytes, 0xFF) || !putByte(emitter.bytes, 0x0B)) return false;
	immutable skipJump = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, condNE, 0)) return false;
	if (!emitMovImm64(emitter.bytes, regR11, cast(ulong) cast(size_t) emitter.runtime)
		|| !emitMovImm64(emitter.bytes, regR10, pollStub) || !emitCallReg(emitter.bytes, regR10))
		return false;
	patchU32(emitter.bytes, skipJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (skipJump + 6)));
	return true;
}

private bool emitPrologue(ref Emitter emitter) {
	if (!emitPushReg(emitter.bytes, regRbp) || !emitMovRR(emitter.bytes, regRbp, regRsp)) return false;
	foreach (i; 0 .. emitter.savedGprCount)
		if (!emitPushReg(emitter.bytes, emitter.savedGprs[i])) return false;
	if (emitter.subRspBytes > 0 && !emitAluImm32(emitter.bytes, 5, regRsp, cast(int) emitter.subRspBytes)) return false;
	foreach (i; 0 .. emitter.savedXmmCount) {
		immutable disp = -cast(int) (emitter.savedGprCount * 8 + (i + 1) * 16);
		if (!emitXmmStore128(emitter.bytes, regRbp, disp, emitter.savedXmms[i])) return false;
	}
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
		if (!emitMovImm64(emitter.bytes, regR10, cast(ulong) cast(size_t) &emitter.runtime.comptimeMemory.currentFrame)) return false;
		// inc qword ptr [r10]
		if (!putByte(emitter.bytes, 0x49) || !putByte(emitter.bytes, 0xFF) || !putByte(emitter.bytes, 0x02)) return false;
	}
	if (!emitDeadlinePoll(emitter)) return false;
	return emitParameterEntryMoves(emitter);
}

private bool emitParameterEntryMoves(ref Emitter emitter) {
	auto store = emitter.evaluation.store;
	ubyte[16] gprSrc, gprDst, xmmSrc, xmmDst;
	size_t gprMoveCount = 0, xmmMoveCount = 0;
	size_t genArg = 0, fltArg = 0, stackIndex = 0;
	immutable stackBaseDisp = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64 ? 48 : 16;
	foreach (i, parameter; fp.dynarray.slice(emitter.lowered.parameters)) {
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, parameter, emitter.profile.targetIndex);
		immutable floatFlag = isFloatEntity(emitter, parameter);
		bool fromStack = false;
		ubyte incoming = 0;
		if (emitter.profile.unifiedArgSlots) {
			const regs = floatFlag ? emitter.profile.floatArgRegs : emitter.profile.generalArgRegs;
			if (i < regs.length) incoming = cast(ubyte) (floatFlag ? regs[i] - xmmBase : regs[i]);
			else fromStack = true;
		} else if (floatFlag) {
			if (fltArg < emitter.profile.floatArgRegs.length) incoming = cast(ubyte) (emitter.profile.floatArgRegs[fltArg] - xmmBase);
			else fromStack = true;
			++fltArg;
		} else {
			if (genArg < emitter.profile.generalArgRegs.length) incoming = cast(ubyte) emitter.profile.generalArgRegs[genArg];
			else fromStack = true;
			++genArg;
		}
		immutable stackDisp = stackBaseDisp + cast(int) (stackIndex * 8);
		if (fromStack) ++stackIndex;
		if (phys is null) continue;
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			if (fromStack) {
				if (!emitLoad64(emitter.bytes, regRax, regRbp, stackDisp) || !emitStore64(emitter.bytes, regRbp, localDisp(emitter, phys.value), regRax)) return false;
			} else if (floatFlag) {
				if (!emitXmmStore64(emitter.bytes, regRbp, localDisp(emitter, phys.value), incoming)) return false;
			} else {
				if (!emitStore64(emitter.bytes, regRbp, localDisp(emitter, phys.value), incoming)) return false;
			}
			continue;
		}
		if (fromStack) {
			if (floatFlag) {
				if (!emitXmmLoad64(emitter.bytes, cast(ubyte) (phys.value - xmmBase), regRbp, stackDisp)) return false;
			} else if (!emitLoad64(emitter.bytes, cast(ubyte) phys.value, regRbp, stackDisp)) return false;
		} else if (floatFlag) {
			xmmSrc[xmmMoveCount] = incoming;
			xmmDst[xmmMoveCount++] = cast(ubyte) (phys.value - xmmBase);
		} else {
			gprSrc[gprMoveCount] = incoming;
			gprDst[gprMoveCount++] = cast(ubyte) phys.value;
		}
	}
	return emitParallelMoves(emitter.bytes, gprSrc[0 .. gprMoveCount], gprDst[0 .. gprMoveCount], regR11, false)
		&& emitParallelMoves(emitter.bytes, xmmSrc[0 .. xmmMoveCount], xmmDst[0 .. xmmMoveCount], xmmScratchB, true);
}

private bool emitEpilogue(ref Emitter emitter) {
	emitter.epilogueOffset = fp.dynarray.size(emitter.bytes);
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
		immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
		immutable padBytes = isWin ? 56 : 24;
		immutable xmmOff = isWin ? 32 : 0;
		if (!emitPushReg(emitter.bytes, regRax) || !emitAluImm32(emitter.bytes, 5, regRsp, padBytes)
			|| !emitXmmStore64(emitter.bytes, regRsp, xmmOff, 0)
			|| !emitMovImm64(emitter.bytes, isWin ? regRcx : regRdi, cast(ulong) cast(size_t) emitter.runtime.comptimeMemory)
			|| !emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &doir.core.std.memory.doirCoreComptimeExitFrame)
			|| !emitCallReg(emitter.bytes, regRax)
			|| !emitXmmLoad64(emitter.bytes, 0, regRsp, xmmOff)
			|| !emitAluImm32(emitter.bytes, 0, regRsp, padBytes) || !emitPopReg(emitter.bytes, regRax))
			return false;
	}
	foreach (i; 0 .. emitter.savedXmmCount) {
		immutable disp = -cast(int) (emitter.savedGprCount * 8 + (i + 1) * 16);
		if (!emitXmmLoad128(emitter.bytes, emitter.savedXmms[i], regRbp, disp)) return false;
	}
	if (!emitLeaMem(emitter.bytes, regRsp, regRbp, -cast(int) (emitter.savedGprCount * 8))) return false;
	foreach_reverse (i; 0 .. emitter.savedGprCount)
		if (!emitPopReg(emitter.bytes, emitter.savedGprs[i])) return false;
	return emitPopReg(emitter.bytes, regRbp) && putByte(emitter.bytes, 0xC3);
}


// --- statement dispatch ------------------------------------------------------

private bool emitStatement(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
	char[256] buffer;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(*emitter.evaluation, callee, buffer);
	const builtin = doir.core.profile.builtinPath(*emitter.evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register") return true;
	if (builtin.length != 0 && emitter.runtime.statementCallback !is null)
		return emitStatementHookCall(emitter, statement);
	if (path == "place_label")
		return fp.dynarray.pushBack(emitter.labels, LabelTarget(statement, fp.dynarray.size(emitter.bytes))) && emitDeadlinePoll(emitter);
	if (path == "jump_to" || path == "jump_to_if") return emitJump(emitter, statement, path == "jump_to_if");
	if (path == "return") return emitReturn(emitter, statement);
	if (path == "halt") return emitMovImm64(emitter.bytes, regRax, 0) && emitJumpToEpilogue(emitter);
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
	if (fp.string.startsWith(path, "os.")) return emitOsCall(emitter, statement, path);
	if (path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null) {
		if (emitter.runtime.statementCallback !is null) return emitStatementHookCall(emitter, statement);
		return emitHostHookCall(emitter, statement, path);
	}
	return emitDirectCall(emitter, statement);
}

private bool emitJumpToEpilogue(ref Emitter emitter) {
	immutable dispOffset = fp.dynarray.size(emitter.bytes) + 1;
	return emitJmpRel32(emitter.bytes, 0) && fp.dynarray.pushBack(emitter.patches, BranchPatch(ecrs.registry.invalidEntity, dispOffset, true));
}

private bool emitJump(ref Emitter emitter, ecrs.registry.EntityId statement, bool conditional) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < (conditional ? 2 : 1))
		return failCompile(emitter, statement, "x64: malformed jump instruction", "verify lowering emitted a label target");
	immutable targetArg = inputs.related[conditional ? 1 : 0];
	ecrs.registry.EntityId targetLabel = targetArg;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, targetArg))
		if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) targetLabel = constant.entity;
	if (conditional) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		if (!emitAluImm32(emitter.bytes, 4, regR10, 1)) return false;
		immutable dispOffset = fp.dynarray.size(emitter.bytes) + 2;
		return emitJccRel32(emitter.bytes, condNE, 0) && fp.dynarray.pushBack(emitter.patches, BranchPatch(targetLabel, dispOffset, false));
	}
	immutable dispOffset = fp.dynarray.size(emitter.bytes) + 1;
	return emitJmpRel32(emitter.bytes, 0) && fp.dynarray.pushBack(emitter.patches, BranchPatch(targetLabel, dispOffset, false));
}

private bool emitReturn(ref Emitter emitter, ecrs.registry.EntityId statement) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		immutable valueEntity = inputs.related[0];
		if (isFloatEntity(emitter, valueEntity)) {
			const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, valueEntity);
			immutable isDouble = declared is null || doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width == 64;
			if (!loadXmmOperand(emitter, valueEntity, 0, isDouble)) return false;
		} else if (!loadGprOperand(emitter, valueEntity, regRax)) return false;
	} else if (!emitMovImm64(emitter.bytes, regRax, 0)) return false;
	return emitJumpToEpilogue(emitter);
}

private bool emitComptimeToRuntime(ref Emitter emitter, ecrs.registry.EntityId statement) {
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	ulong bits = 0;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*emitter.evaluation.store, inputs.related[0]);
		if (constant !is null) bits = comptimeBitsOf(emitter, *constant);
	}
	if (target.isFloat) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable isDouble = declared is null || doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width == 64;
		return emitMovImm64(emitter.bytes, regRax, bits) && emitMovGprToXmm(emitter.bytes, target.register, regRax, isDouble) && commitDestination(emitter, target);
	}
	return emitMovImm64(emitter.bytes, target.register, bits) && commitDestination(emitter, target);
}

private bool emitCopyOrReinterpret(ref Emitter emitter, ecrs.registry.EntityId statement, bool isCopy) {
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	immutable valueIndex = isCopy ? 1 : 0;
	if (inputs is null || fp.dynarray.size(inputs.related) <= valueIndex) return false;
	immutable operand = inputs.related[valueIndex];
	if (target.isFloat) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable isDouble = declared is null || doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width == 64;
		return loadXmmOperand(emitter, operand, target.register, isDouble) && commitDestination(emitter, target);
	}
	return loadGprOperand(emitter, operand, target.register) && commitDestination(emitter, target);
}


// --- stack and pointer operations --------------------------------------------

private ubyte abiArgReg(bool isWin, size_t index) {
	static immutable ubyte[4] sysvRegs = [regRdi, regRsi, regRdx, regRcx];
	static immutable ubyte[4] winRegs = [regRcx, regRdx, regR8, regR9];
	return isWin ? winRegs[index] : sysvRegs[index];
}

private bool emitCommitRax(ref Emitter emitter, Destination target, ulong width) {
	if (!target.valid) return true;
	if (target.isFloat)
		return emitMovGprToXmm(emitter.bytes, target.register, regRax, width == 64) && commitDestination(emitter, target);
	if (width == 1 && !emitAluImm32(emitter.bytes, 4, regRax, 1)) return false;
	return emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitComptimeStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, Destination target) {
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	immutable rt = cast(ulong) cast(size_t) emitter.runtime;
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
		if (!found) return failCompile(emitter, statement, "x64: missing stack slot for stack.allocate", "run register allocation before native emission");
		return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 1), sizeBytes)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), alignBytes)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackAlloc)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	}
	if (path == "stack.top")
		return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackTop)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (path == "stack.load" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
		immutable byteWidth = (number.width + 7) / 8;
		return loadGprOperand(emitter, inputs.related[0], regR10)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), byteWidth)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackLoad)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, number.width);
	}
	if (path == "stack.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, inputs.related[0]);
		immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
		immutable byteWidth = (number.width + 7) / 8;
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 3), byteWidth)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackStore)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, number.width);
	}
	return emitComptimeStackPushPop(emitter, statement, path, inputs, target);
}

private bool emitComptimeStackPushPop(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, const(doir.core.components.ast.FunctionInputs)* inputs, Destination target) {
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	immutable rt = cast(ulong) cast(size_t) emitter.runtime;
	if (path == "stack.push" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		if (fp.dynarray.size(inputs.related) >= 2) {
			if (!loadGprOperand(emitter, inputs.related[1], regR11)) return false;
		} else if (!emitMovImm64(emitter.bytes, regR11, 8)) return false;
		return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackPush)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	}
	if (path == "stack.pop" && inputs !is null && fp.dynarray.size(inputs.related) >= 1)
		return loadGprOperand(emitter, inputs.related[0], regR10)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStackPop)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	return failCompile(emitter, statement, "x64: unsupported stack operation", "use stack.allocate, top, load, store, push, or pop");
}

private bool emitStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null)
		return emitComptimeStackOp(emitter, statement, path, target);
	if (path == "stack.allocate") {
		immutable offset = doir.core.regalloc.stackOffsetOf(*emitter.allocation, statement);
		if (offset == uint.max) return failCompile(emitter, statement, "x64: missing stack slot for stack.allocate", "run register allocation before native emission");
		return emitLeaMem(emitter.bytes, target.register, regRbp, localDisp(emitter, offset)) && commitDestination(emitter, target);
	}
	if (path == "stack.top")
		return emitMovRR(emitter.bytes, target.register, regRsp) && commitDestination(emitter, target);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (path == "stack.load" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10) || !emitAluRR(emitter.bytes, 0x01, regR10, regRsp)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, statement);
		immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
		return emitMemoryLoad(emitter, regR10, 0, number, target);
	}
	if (path == "stack.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadGprOperand(emitter, inputs.related[1], regR10) || !emitAluRR(emitter.bytes, 0x01, regR10, regRsp)) return false;
		return emitMemoryStore(emitter, regR10, 0, inputs.related[0], target);
	}
	if (path == "stack.push" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10) || !emitAluRR(emitter.bytes, 0x29, regRsp, regR10)) return false;
		return emitMovRR(emitter.bytes, target.register, regRsp) && commitDestination(emitter, target);
	}
	if (path == "stack.pop" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10) || !emitAluRR(emitter.bytes, 0x01, regRsp, regR10)) return false;
		return emitMovRR(emitter.bytes, target.register, regRsp) && commitDestination(emitter, target);
	}
	return failCompile(emitter, statement, "x64: unsupported stack operation", "use stack.allocate, top, load, store, push, or pop");
}

private bool emitMemoryLoad(ref Emitter emitter, ubyte baseReg, int disp, doir.core.primitives.Number number, Destination target) {
	if (!target.valid) return true;
	if (number.float_) {
		immutable ok = number.width == 32 ? emitXmmLoad32(emitter.bytes, target.register, baseReg, disp) : emitXmmLoad64(emitter.bytes, target.register, baseReg, disp);
		return ok && commitDestination(emitter, target);
	}
	if (!emitLoadSized(emitter.bytes, target.register, baseReg, disp, number.width)) return false;
	if (number.width == 1 && !emitAluImm32(emitter.bytes, 4, target.register, 1)) return false;
	return commitDestination(emitter, target);
}

private bool emitMemoryStore(ref Emitter emitter, ubyte baseReg, int disp, ecrs.registry.EntityId valueEntity, Destination target) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*emitter.evaluation.store, valueEntity);
	immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
	if (number.float_) {
		immutable isDouble = number.width == 64;
		if (!loadXmmOperand(emitter, valueEntity, xmmScratchA, isDouble)) return false;
		immutable stored = isDouble ? emitXmmStore64(emitter.bytes, baseReg, disp, xmmScratchA) : emitXmmStore32(emitter.bytes, baseReg, disp, xmmScratchA);
		if (!stored) return false;
		if (!target.valid) return true;
		return emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
	}
	if (!loadGprOperand(emitter, valueEntity, regR11) || !emitStoreSized(emitter.bytes, baseReg, disp, regR11, number.width)) return false;
	if (!target.valid) return true;
	return emitMovRR(emitter.bytes, target.register, regR11) && commitDestination(emitter, target);
}

private bool emitPointerOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (path == "pointers.null")
		return emitMovImm64(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
	if (path == "pointers.is_null" && inputs !is null && fp.dynarray.size(inputs.related) >= 1)
		return loadGprOperand(emitter, inputs.related[0], regR10) && emitAluRR(emitter.bytes, 0x85, regR10, regR10)
			&& emitSetCC(emitter.bytes, condE, target.register) && commitDestination(emitter, target);
	if (path == "pointers.load" && inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
			return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), (number.width + 7) / 8)
				&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimePtrLoad)
				&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, number.width);
		}
		return emitMemoryLoad(emitter, regR10, 0, number, target);
	}
	if (path == "pointers.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[1]);
			immutable number = declared is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type);
			immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
			return loadGprOperand(emitter, inputs.related[1], regR11)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 3), (number.width + 7) / 8)
				&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimePtrStore)
				&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, number.width);
		}
		return emitMemoryStore(emitter, regR10, 0, inputs.related[1], target);
	}
	return emitPointerArithmeticOrField(emitter, statement, path, target);
}

private bool emitPointerArithmeticOrField(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path, Destination target) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 2)
		return failCompile(emitter, statement, "x64: pointer operation missing arguments", "pass pointer and index or offset");
	if (path == "pointers.offset")
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& emitAluRR(emitter.bytes, 0x01, regR10, regR11) && emitMovRR(emitter.bytes, target.register, regR10) && commitDestination(emitter, target);
	if (path == "pointers.difference") {
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
			return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
				&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimePtrDiff)
				&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
		}
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& emitAluRR(emitter.bytes, 0x29, regR10, regR11) && emitMovRR(emitter.bytes, target.register, regR10) && commitDestination(emitter, target);
	}
	if (path == "pointers.element_pointer") {
		if (!loadGprOperand(emitter, inputs.related[0], regR10) || !loadGprOperand(emitter, inputs.related[1], regR11)) return false;
		const ptrType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
		immutable strideBytes = ptrType is null ? 1 : doir.core.regalloc.pointeeStrideBytes(*emitter.evaluation, ptrType.type);
		return emitMovImm64(emitter.bytes, regRax, strideBytes)
			&& putByte(emitter.bytes, rexByte(true, regR11, regRax)) && putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0xAF) && putByte(emitter.bytes, modRm(3, regR11, regRax))
			&& emitAluRR(emitter.bytes, 0x01, regR10, regR11) && emitMovRR(emitter.bytes, target.register, regR10) && commitDestination(emitter, target);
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
		return failCompile(emitter, statement, "x64: could not resolve aggregate field layout", "pass a pointer to a defined aggregate and one of its field entities");
	immutable byteOffset = cast(int) (layout.bitOffset / 8);
	immutable bitShift = cast(ubyte) (layout.bitOffset % 8);
	if (path == "types.field_pointer")
		return loadGprOperand(emitter, inputs.related[0], regR10) && emitLeaMem(emitter.bytes, target.register, regR10, byteOffset) && commitDestination(emitter, target);
	immutable byteAlignedScalar = bitShift == 0 && (layout.number.width == 8 || layout.number.width == 16 || layout.number.width == 32 || layout.number.width == 64);
	if (path == "pointers.load_field") {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
			return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), layout.bitOffset)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 3), layout.number.width)
				&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeLoadField)
				&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, layout.number.width);
		}
		if (byteAlignedScalar) return emitMemoryLoad(emitter, regR10, byteOffset, layout.number, target);
		return emitBitFieldLoad(emitter, regR10, byteOffset, bitShift, layout.number.width, target);
	}
	if (path == "pointers.store_field" && fp.dynarray.size(inputs.related) >= 3) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
		if (emitter.runtime.comptimeMode && emitter.runtime.comptimeMemory !is null) {
			immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
			immutable packedSpec = (layout.bitOffset << 8) | (layout.number.width & 0xFF);
			return loadGprOperand(emitter, inputs.related[2], regR11)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
				&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), packedSpec)
				&& emitMovRR(emitter.bytes, abiArgReg(isWin, 3), regR11)
				&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeStoreField)
				&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, layout.number.width);
		}
		if (byteAlignedScalar) return emitMemoryStore(emitter, regR10, byteOffset, inputs.related[2], target);
		return emitBitFieldStore(emitter, regR10, byteOffset, bitShift, layout.number.width, inputs.related[2], target);
	}
	return failCompile(emitter, statement, "x64: unsupported pointer field operation", "use field_pointer, load_field, or store_field");
}

private bool emitBitFieldLoad(ref Emitter emitter, ubyte baseReg, int byteOffset, ubyte bitShift, ulong bitWidth, Destination target) {
	if (!target.valid) return true;
	immutable spanBytes = (bitShift + bitWidth + 7) / 8;
	if (!emitLoadSized(emitter.bytes, regRax, baseReg, byteOffset, spanBytes * 8)) return false;
	if (bitShift != 0 && !emitShiftImm(emitter.bytes, 5, regRax, bitShift)) return false;
	return emitZeroExtendWidth(emitter.bytes, regRax, bitWidth) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitBitFieldStore(ref Emitter emitter, ubyte baseReg, int byteOffset, ubyte bitShift, ulong bitWidth, ecrs.registry.EntityId valueEntity, Destination target) {
	immutable spanBytes = (bitShift + bitWidth + 7) / 8;
	immutable mask = doir.core.primitives.maskOf(bitWidth);
	if (!loadGprOperand(emitter, valueEntity, regR11) || !emitZeroExtendWidth(emitter.bytes, regR11, bitWidth)) return false;
	if (!emitLoadSized(emitter.bytes, regRax, baseReg, byteOffset, spanBytes * 8)) return false;
	if (!emitPushReg(emitter.bytes, regR11)) return false;
	if (!emitMovImm64(emitter.bytes, regR11, ~(mask << bitShift)) || !emitAluRR(emitter.bytes, 0x21, regRax, regR11)) return false;
	if (!emitPopReg(emitter.bytes, regR11)) return false;
	if (!emitPushReg(emitter.bytes, regR11)) return false;
	if (bitShift != 0 && !emitShiftImm(emitter.bytes, 4, regR11, bitShift)) return false;
	if (!emitAluRR(emitter.bytes, 0x09, regRax, regR11) || !emitStoreSized(emitter.bytes, baseReg, byteOffset, regRax, spanBytes * 8)) return false;
	if (!emitPopReg(emitter.bytes, regR11)) return false;
	if (!target.valid) return true;
	return emitMovRR(emitter.bytes, target.register, regR11) && commitDestination(emitter, target);
}


// --- integer and floating-point arithmetic, comparisons, and bits ------------

private bool emitNumericOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable number = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	immutable operation = doir.core.regalloc.operationOf(path).get;
	if (number.float_) return emitFloatOp(emitter, inputs, number, operation, target);
	return emitIntegerOp(emitter, inputs, number, operation, target);
}

private bool emitIntegerFinish(ref Emitter emitter, ulong width, Destination target) {
	return emitZeroExtendWidth(emitter.bytes, regRax, width) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitIntegerOp(ref Emitter emitter, const(doir.core.components.ast.FunctionInputs)* inputs, doir.core.primitives.Number number, doir.core.primitives.Operation operation, Destination target) {
	if (!target.valid) return true;
	if (!loadGprOperand(emitter, inputs.related[0], regRax)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadGprOperand(emitter, inputs.related[1], regR10)) return false;
	switch (operation) {
		case doir.core.primitives.Operation.add:
			return emitAluRR(emitter.bytes, 0x01, regRax, regR10) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.subtract:
			return emitAluRR(emitter.bytes, 0x29, regRax, regR10) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.multiply:
			return putByte(emitter.bytes, rexByte(true, regRax, regR10)) && putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0xAF)
				&& putByte(emitter.bytes, modRm(3, regRax, regR10)) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.negate:
			return emitUnaryF7(emitter.bytes, 3, regRax) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.divide, doir.core.primitives.Operation.remainder:
			return emitIntegerDivRem(emitter, number, operation == doir.core.primitives.Operation.remainder, target);
		case doir.core.primitives.Operation.bitwiseAnd, doir.core.primitives.Operation.logicalAnd:
			return emitAluRR(emitter.bytes, 0x21, regRax, regR10) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.bitwiseOr, doir.core.primitives.Operation.logicalOr:
			return emitAluRR(emitter.bytes, 0x09, regRax, regR10) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.bitwiseXor:
			return emitAluRR(emitter.bytes, 0x31, regRax, regR10) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.bitwiseNot, doir.core.primitives.Operation.logicalNot:
			return emitUnaryF7(emitter.bytes, 2, regRax) && emitIntegerFinish(emitter, number.width, target);
		case doir.core.primitives.Operation.shiftLeft, doir.core.primitives.Operation.shiftRight:
			return emitIntegerShift(emitter, number, operation == doir.core.primitives.Operation.shiftLeft, target);
		default:
			return emitIntegerCompareOrMinMax(emitter, number, operation, target);
	}
}

private bool emitComptimeUndefinedTrap(ref Emitter emitter, string message) {
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	return emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
		&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 1), cast(ulong) cast(size_t) message.ptr)
		&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 2), message.length)
		&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperTrapUndefined)
		&& emitCallReg(emitter.bytes, regRax);
}

private bool emitIntegerDivRem(ref Emitter emitter, doir.core.primitives.Number number, bool isRemainder, Destination target) {
	if (emitter.runtime.comptimeMode) {
		if (!emitZeroExtendWidth(emitter.bytes, regR10, number.width) || !emitAluRR(emitter.bytes, 0x85, regR10, regR10)) return false;
		immutable nonZeroJump = fp.dynarray.size(emitter.bytes);
		if (!emitJccRel32(emitter.bytes, condNE, 0)) return false;
		if (!emitComptimeUndefinedTrap(emitter, "UB: comptime division or remainder by zero")) return false;
		patchU32(emitter.bytes, nonZeroJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (nonZeroJump + 6)));
	}
	if (!emitPushReg(emitter.bytes, regRdx)) return false;
	if (!number.signed) {
		if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitZeroExtendWidth(emitter.bytes, regR10, number.width)) return false;
		if (!emitMovImm64(emitter.bytes, regRdx, 0) || !emitUnaryF7(emitter.bytes, 6, regR10)) return false;
		if (isRemainder && !emitMovRR(emitter.bytes, regRax, regRdx)) return false;
	} else {
		if (!emitSignExtendWidth(emitter.bytes, regRax, number.width) || !emitSignExtendWidth(emitter.bytes, regR10, number.width)) return false;
		// Guard `divisor == -1` to wrap cleanly per N-Wrap without raising hardware #DE.
		if (!emitAluImm32(emitter.bytes, 7, regR10, -1)) return false;
		immutable normalJump = fp.dynarray.size(emitter.bytes);
		if (!emitJccRel32(emitter.bytes, condNE, 0)) return false;
		if (isRemainder) {
			if (!emitMovImm64(emitter.bytes, regRax, 0)) return false;
		} else if (!emitUnaryF7(emitter.bytes, 3, regRax)) return false;
		immutable doneJump = fp.dynarray.size(emitter.bytes);
		if (!emitJmpRel32(emitter.bytes, 0)) return false;
		patchU32(emitter.bytes, normalJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (normalJump + 6)));
		if (!putByte(emitter.bytes, 0x48) || !putByte(emitter.bytes, 0x99) || !emitUnaryF7(emitter.bytes, 7, regR10)) return false;
		if (isRemainder && !emitMovRR(emitter.bytes, regRax, regRdx)) return false;
		patchU32(emitter.bytes, doneJump + 1, cast(uint) (fp.dynarray.size(emitter.bytes) - (doneJump + 5)));
	}
	return emitPopReg(emitter.bytes, regRdx) && emitZeroExtendWidth(emitter.bytes, regRax, number.width)
		&& emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitIntegerShift(ref Emitter emitter, doir.core.primitives.Number number, bool isLeft, Destination target) {
	if (emitter.runtime.comptimeMode) {
		if (!emitZeroExtendWidth(emitter.bytes, regR10, number.width)
			|| !emitAluImm32(emitter.bytes, 7, regR10, cast(int) number.width))
			return false;
		immutable validJump = fp.dynarray.size(emitter.bytes);
		if (!emitJccRel32(emitter.bytes, condB, 0)) return false;
		if (!emitComptimeUndefinedTrap(emitter, "UB: comptime shift count is at least the integer bit width")) return false;
		patchU32(emitter.bytes, validJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (validJump + 6)));
	}
	if (!emitPushReg(emitter.bytes, regRcx) || !emitMovRR(emitter.bytes, regRcx, regR10)) return false;
	if (!isLeft && number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regRax, number.width) || !emitShiftCl(emitter.bytes, 7, regRax)) return false;
	} else {
		if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitShiftCl(emitter.bytes, isLeft ? 4 : 5, regRax)) return false;
	}
	return emitPopReg(emitter.bytes, regRcx) && emitZeroExtendWidth(emitter.bytes, regRax, number.width)
		&& emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitIntegerCompareOrMinMax(ref Emitter emitter, doir.core.primitives.Number number, doir.core.primitives.Operation operation, Destination target) {
	if (number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regRax, number.width) || !emitSignExtendWidth(emitter.bytes, regR10, number.width)) return false;
	} else {
		if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitZeroExtendWidth(emitter.bytes, regR10, number.width)) return false;
	}
	if (operation == doir.core.primitives.Operation.isNegative) {
		if (!number.signed) return emitMovImm64(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
		return emitAluRR(emitter.bytes, 0x85, regRax, regRax) && emitSetCC(emitter.bytes, condS, target.register) && commitDestination(emitter, target);
	}
	if (operation == doir.core.primitives.Operation.isPositive) {
		if (!emitAluRR(emitter.bytes, 0x85, regRax, regRax)) return false;
		return emitSetCC(emitter.bytes, number.signed ? condG : condNE, target.register) && commitDestination(emitter, target);
	}
	if (!emitAluRR(emitter.bytes, 0x39, regRax, regR10)) return false;
	if (operation == doir.core.primitives.Operation.max || operation == doir.core.primitives.Operation.min) {
		immutable takeRight = operation == doir.core.primitives.Operation.max ? (number.signed ? condL : condB) : (number.signed ? condG : condA);
		// cmovcc rax, r10
		return putByte(emitter.bytes, rexByte(true, regRax, regR10)) && putByte(emitter.bytes, 0x0F)
			&& putByte(emitter.bytes, cast(ubyte) (0x40 + takeRight)) && putByte(emitter.bytes, modRm(3, regRax, regR10))
			&& emitZeroExtendWidth(emitter.bytes, regRax, number.width) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
	}
	immutable cc = integerCondCode(operation, number.signed);
	return emitSetCC(emitter.bytes, cc, target.register) && commitDestination(emitter, target);
}

private ubyte integerCondCode(doir.core.primitives.Operation operation, bool signed) {
	switch (operation) {
		case doir.core.primitives.Operation.isEqual: return condE;
		case doir.core.primitives.Operation.isNotEqual: return condNE;
		case doir.core.primitives.Operation.isLess: return signed ? condL : condB;
		case doir.core.primitives.Operation.isLessEqual: return signed ? condLE : condBE;
		case doir.core.primitives.Operation.isGreater: return signed ? condG : condA;
		case doir.core.primitives.Operation.isGreaterEqual: return signed ? condGE : condAE;
		default: return condE;
	}
}

private enum ubyte condAE = 0x3;

private bool emitFloatOp(ref Emitter emitter, const(doir.core.components.ast.FunctionInputs)* inputs, doir.core.primitives.Number number, doir.core.primitives.Operation operation, Destination target) {
	if (!target.valid) return true;
	immutable isDouble = number.width == 64;
	if (!loadXmmOperand(emitter, inputs.related[0], xmmScratchA, isDouble)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadXmmOperand(emitter, inputs.related[1], xmmScratchB, isDouble)) return false;
	switch (operation) {
		case doir.core.primitives.Operation.add:
			return emitSseScalar(emitter.bytes, isDouble, 0x58, xmmScratchA, xmmScratchB) && emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.subtract:
			return emitSseScalar(emitter.bytes, isDouble, 0x5C, xmmScratchA, xmmScratchB) && emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.multiply:
			return emitSseScalar(emitter.bytes, isDouble, 0x59, xmmScratchA, xmmScratchB) && emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.divide:
			return emitSseScalar(emitter.bytes, isDouble, 0x5E, xmmScratchA, xmmScratchB) && emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.negate:
			immutable signBit = isDouble ? 0x8000_0000_0000_0000UL : 0x8000_0000UL;
			return emitMovImm64(emitter.bytes, regRax, signBit) && emitMovGprToXmm(emitter.bytes, xmmScratchB, regRax, isDouble)
				&& putByte(emitter.bytes, 0x66) && emitRexIfNeeded(emitter.bytes, false, xmmScratchA, xmmScratchB) && putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0x57) && putByte(emitter.bytes, modRm(3, xmmScratchA, xmmScratchB))
				&& emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.remainder:
			return emitFloatRemainderCall(emitter, isDouble, target);
		case doir.core.primitives.Operation.max, doir.core.primitives.Operation.min:
			return emitFloatMinMax(emitter, isDouble, operation == doir.core.primitives.Operation.max, target);
		default:
			return emitFloatCompare(emitter, isDouble, operation, target);
	}
}

private bool emitFloatRemainderCall(ref Emitter emitter, bool isDouble, Destination target) {
	immutable firstGpr = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64 ? regRcx : regRdi;
	immutable secondGpr = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64 ? regRdx : regRsi;
	immutable helperAddr = cast(ulong) cast(size_t) (isDouble ? &helperFloatRemF64 : &helperFloatRemF32);
	return emitMovXmmToGpr(emitter.bytes, firstGpr, xmmScratchA, isDouble)
		&& emitMovXmmToGpr(emitter.bytes, secondGpr, xmmScratchB, isDouble)
		&& emitMovImm64(emitter.bytes, regRax, helperAddr) && emitCallReg(emitter.bytes, regRax)
		&& emitMovGprToXmm(emitter.bytes, target.register, regRax, isDouble) && commitDestination(emitter, target);
}

private bool emitFloatMinMax(ref Emitter emitter, bool isDouble, bool isMax, Destination target) {
	// Match `doir.core.primitives`: NaN in either operand returns canonical NaN.
	if (!emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB)) return false;
	immutable nanJump = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, condP, 0)) return false;
	immutable keepFirst = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, isMax ? condA : condB, 0)) return false;
	if (!emitXmmMove(emitter.bytes, xmmScratchA, xmmScratchB)) return false;
	immutable doneJump = fp.dynarray.size(emitter.bytes);
	if (!emitJmpRel32(emitter.bytes, 0)) return false;
	patchU32(emitter.bytes, nanJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (nanJump + 6)));
	immutable nanBits = isDouble ? 0x7FF8_0000_0000_0000UL : 0x7FC0_0000UL;
	if (!emitMovImm64(emitter.bytes, regRax, nanBits) || !emitMovGprToXmm(emitter.bytes, xmmScratchA, regRax, isDouble)) return false;
	immutable endPos = fp.dynarray.size(emitter.bytes);
	patchU32(emitter.bytes, keepFirst + 2, cast(uint) (endPos - (keepFirst + 6)));
	patchU32(emitter.bytes, doneJump + 1, cast(uint) (endPos - (doneJump + 5)));
	return emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
}

private bool emitFloatCompare(ref Emitter emitter, bool isDouble, doir.core.primitives.Operation operation, Destination target) {
	switch (operation) {
		case doir.core.primitives.Operation.isEqual:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB)
				&& emitSetCC(emitter.bytes, condE, regRax) && emitSetCC(emitter.bytes, condNP, regR10)
				&& emitAluRR(emitter.bytes, 0x21, regRax, regR10) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isNotEqual:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB)
				&& emitSetCC(emitter.bytes, condNE, regRax) && emitSetCC(emitter.bytes, condP, regR10)
				&& emitAluRR(emitter.bytes, 0x09, regRax, regR10) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isLess:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchB, xmmScratchA) && emitSetCC(emitter.bytes, condA, target.register) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isLessEqual:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchB, xmmScratchA) && emitSetCC(emitter.bytes, condAE, target.register) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isGreater:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB) && emitSetCC(emitter.bytes, condA, target.register) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isGreaterEqual:
			return emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB) && emitSetCC(emitter.bytes, condAE, target.register) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isNegative:
			return putByte(emitter.bytes, 0x66) && emitRexIfNeeded(emitter.bytes, false, xmmScratchB, xmmScratchB) && putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0x57) && putByte(emitter.bytes, modRm(3, xmmScratchB, xmmScratchB))
				&& emitUcomis(emitter.bytes, isDouble, xmmScratchB, xmmScratchA) && emitSetCC(emitter.bytes, condA, target.register) && commitDestination(emitter, target);
		case doir.core.primitives.Operation.isPositive:
			return putByte(emitter.bytes, 0x66) && emitRexIfNeeded(emitter.bytes, false, xmmScratchB, xmmScratchB) && putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0x57) && putByte(emitter.bytes, modRm(3, xmmScratchB, xmmScratchB))
				&& emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchB) && emitSetCC(emitter.bytes, condA, target.register) && commitDestination(emitter, target);
		default: return false;
	}
}

private bool emitFloatQueryOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable isDouble = fromType is null || doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type).width == 64;
	if (!loadXmmOperand(emitter, inputs.related[0], xmmScratchA, isDouble)) return false;
	if (path == "square_root")
		return emitSseScalar(emitter.bytes, isDouble, 0x51, target.register, xmmScratchA) && commitDestination(emitter, target);
	if (path == "is_not_a_number")
		return emitUcomis(emitter.bytes, isDouble, xmmScratchA, xmmScratchA) && emitSetCC(emitter.bytes, condP, target.register) && commitDestination(emitter, target);
	immutable absMask = isDouble ? 0x7FFF_FFFF_FFFF_FFFFUL : 0x7FFF_FFFFUL;
	immutable infBits = isDouble ? 0x7FF0_0000_0000_0000UL : 0x7F80_0000UL;
	return emitMovXmmToGpr(emitter.bytes, regRax, xmmScratchA, isDouble)
		&& emitMovImm64(emitter.bytes, regR10, absMask) && emitAluRR(emitter.bytes, 0x21, regRax, regR10)
		&& emitMovImm64(emitter.bytes, regR10, infBits) && emitAluRR(emitter.bytes, 0x39, regRax, regR10)
		&& emitSetCC(emitter.bytes, condE, target.register) && commitDestination(emitter, target);
}


// --- conversions and overflow predicates -------------------------------------

private bool emitConversionOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	const fromType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	const toType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable fromNum = fromType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, fromType.type);
	immutable toNum = toType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, toType.type);
	if (path == "would_overflow.truncate") {
		immutable hasTypeArg = fp.dynarray.size(inputs.related) >= 2;
		immutable valueEntity = hasTypeArg ? inputs.related[1] : inputs.related[0];
		const valueType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, valueEntity);
		immutable srcNum = valueType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, valueType.type);
		doir.core.primitives.Number dstNum = toNum;
		if (hasTypeArg) {
			const typeConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
			immutable dstEntity = (typeConst !is null && typeConst.kind == doir.core.components.semantics.ComptimeKind.entity) ? typeConst.entity : inputs.related[0];
			dstNum = doir.core.regalloc.numberOf(*emitter.evaluation, dstEntity);
		}
		return emitOverflowTruncate(emitter, valueEntity, srcNum, dstNum, target);
	}
	if (!fromNum.float_ && !toNum.float_) {
		if (!loadGprOperand(emitter, inputs.related[0], regRax)) return false;
		if (fromNum.signed) {
			if (!emitSignExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
		} else if (!emitZeroExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
		return emitZeroExtendWidth(emitter.bytes, regRax, toNum.width) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
	}
	if (fromNum.float_ && toNum.float_) {
		if (!loadXmmOperand(emitter, inputs.related[0], xmmScratchA, fromNum.width == 64)) return false;
		if (fromNum.width == toNum.width) return emitXmmMove(emitter.bytes, target.register, xmmScratchA) && commitDestination(emitter, target);
		return emitSseScalar(emitter.bytes, fromNum.width == 64, 0x5A, target.register, xmmScratchA) && commitDestination(emitter, target);
	}
	if (!fromNum.float_ && toNum.float_) return emitIntToFloat(emitter, inputs.related[0], fromNum, toNum.width == 64, target);
	return emitFloatToInt(emitter, inputs.related[0], fromNum.width == 64, toNum, target);
}

private bool emitIntToFloat(ref Emitter emitter, ecrs.registry.EntityId operand, doir.core.primitives.Number fromNum, bool toDouble, Destination target) {
	if (!loadGprOperand(emitter, operand, regRax)) return false;
	if (fromNum.signed || fromNum.width < 64) {
		if (fromNum.signed) {
			if (!emitSignExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
		} else if (!emitZeroExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
		return putByte(emitter.bytes, toDouble ? 0xF2 : 0xF3) && putByte(emitter.bytes, rexByte(true, target.register, regRax))
			&& putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0x2A) && putByte(emitter.bytes, modRm(3, target.register, regRax))
			&& commitDestination(emitter, target);
	}
	// Unsigned 64-bit -> float: halve and round-to-odd if MSB is set.
	if (!emitAluRR(emitter.bytes, 0x85, regRax, regRax)) return false;
	immutable highJump = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, condS, 0)) return false;
	if (!putByte(emitter.bytes, toDouble ? 0xF2 : 0xF3) || !putByte(emitter.bytes, rexByte(true, target.register, regRax))
		|| !putByte(emitter.bytes, 0x0F) || !putByte(emitter.bytes, 0x2A) || !putByte(emitter.bytes, modRm(3, target.register, regRax))) return false;
	immutable doneJump = fp.dynarray.size(emitter.bytes);
	if (!emitJmpRel32(emitter.bytes, 0)) return false;
	patchU32(emitter.bytes, highJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (highJump + 6)));
	if (!emitMovRR(emitter.bytes, regR10, regRax) || !emitShiftImm(emitter.bytes, 5, regRax, 1) || !emitAluImm32(emitter.bytes, 4, regR10, 1) || !emitAluRR(emitter.bytes, 0x09, regRax, regR10))
		return false;
	if (!putByte(emitter.bytes, toDouble ? 0xF2 : 0xF3) || !putByte(emitter.bytes, rexByte(true, target.register, regRax))
		|| !putByte(emitter.bytes, 0x0F) || !putByte(emitter.bytes, 0x2A) || !putByte(emitter.bytes, modRm(3, target.register, regRax))) return false;
	if (!emitSseScalar(emitter.bytes, toDouble, 0x58, target.register, target.register)) return false;
	patchU32(emitter.bytes, doneJump + 1, cast(uint) (fp.dynarray.size(emitter.bytes) - (doneJump + 5)));
	return commitDestination(emitter, target);
}

private bool emitFloatToInt(ref Emitter emitter, ecrs.registry.EntityId operand, bool fromDouble, doir.core.primitives.Number toNum, Destination target) {
	if (!loadXmmOperand(emitter, operand, xmmScratchA, fromDouble)) return false;
	if (toNum.signed || toNum.width < 64) {
		return putByte(emitter.bytes, fromDouble ? 0xF2 : 0xF3) && putByte(emitter.bytes, rexByte(true, regRax, xmmScratchA))
			&& putByte(emitter.bytes, 0x0F) && putByte(emitter.bytes, 0x2C) && putByte(emitter.bytes, modRm(3, regRax, xmmScratchA))
			&& emitZeroExtendWidth(emitter.bytes, regRax, toNum.width) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
	}
	// Unsigned 64-bit: subtract 2^63 when >= 2^63, then restore MSB.
	immutable twoPow63Bits = fromDouble ? 0x43E0_0000_0000_0000UL : 0x5F00_0000UL;
	if (!emitMovImm64(emitter.bytes, regR10, twoPow63Bits) || !emitMovGprToXmm(emitter.bytes, xmmScratchB, regR10, fromDouble)) return false;
	if (!emitUcomis(emitter.bytes, fromDouble, xmmScratchA, xmmScratchB)) return false;
	immutable largeJump = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, condAE, 0)) return false;
	if (!putByte(emitter.bytes, fromDouble ? 0xF2 : 0xF3) || !putByte(emitter.bytes, rexByte(true, regRax, xmmScratchA))
		|| !putByte(emitter.bytes, 0x0F) || !putByte(emitter.bytes, 0x2C) || !putByte(emitter.bytes, modRm(3, regRax, xmmScratchA))) return false;
	immutable doneJump = fp.dynarray.size(emitter.bytes);
	if (!emitJmpRel32(emitter.bytes, 0)) return false;
	patchU32(emitter.bytes, largeJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (largeJump + 6)));
	if (!emitSseScalar(emitter.bytes, fromDouble, 0x5C, xmmScratchA, xmmScratchB)) return false;
	if (!putByte(emitter.bytes, fromDouble ? 0xF2 : 0xF3) || !putByte(emitter.bytes, rexByte(true, regRax, xmmScratchA))
		|| !putByte(emitter.bytes, 0x0F) || !putByte(emitter.bytes, 0x2C) || !putByte(emitter.bytes, modRm(3, regRax, xmmScratchA))) return false;
	if (!emitMovImm64(emitter.bytes, regR10, 1UL << 63) || !emitAluRR(emitter.bytes, 0x31, regRax, regR10)) return false;
	patchU32(emitter.bytes, doneJump + 1, cast(uint) (fp.dynarray.size(emitter.bytes) - (doneJump + 5)));
	return emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitOverflowTruncate(ref Emitter emitter, ecrs.registry.EntityId operand, doir.core.primitives.Number fromNum, doir.core.primitives.Number toNum, Destination target) {
	if (!loadGprOperand(emitter, operand, regRax)) return false;
	if (!fromNum.signed && toNum.signed) {
		immutable ulong maxTarget = toNum.width == 1 ? 0UL : (1UL << (toNum.width - 1)) - 1;
		return emitZeroExtendWidth(emitter.bytes, regRax, fromNum.width)
			&& emitMovImm64(emitter.bytes, regR10, maxTarget) && emitAluRR(emitter.bytes, 0x39, regRax, regR10)
			&& emitSetCC(emitter.bytes, condA, target.register) && commitDestination(emitter, target);
	}
	if (fromNum.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
	} else if (!emitZeroExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
	if (!emitMovRR(emitter.bytes, regR10, regRax)) return false;
	if (toNum.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regR10, toNum.width)) return false;
	} else if (!emitZeroExtendWidth(emitter.bytes, regR10, toNum.width)) return false;
	if (!emitAluRR(emitter.bytes, 0x39, regRax, regR10) || !emitSetCC(emitter.bytes, condNE, regR11)) return false;
	if (fromNum.signed && !toNum.signed) {
		if (!emitAluRR(emitter.bytes, 0x85, regRax, regRax) || !emitSetCC(emitter.bytes, condS, regR10)
			|| !emitAluRR(emitter.bytes, 0x09, regR11, regR10)) return false;
	}
	return emitMovRR(emitter.bytes, target.register, regR11) && commitDestination(emitter, target);
}

private bool emitOverflowOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return false;
	const operation = doir.core.regalloc.wouldOverflowOf(path);
	if (operation.isNull) return failCompile(emitter, statement, "x64: unknown would_overflow operation", "use standard would_overflow primitives");
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	const firstType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	immutable number = firstType is null ? doir.core.primitives.Number(64, false, false) : doir.core.regalloc.numberOf(*emitter.evaluation, firstType.type);
	if (!loadGprOperand(emitter, inputs.related[0], regRax)) return false;
	if (fp.dynarray.size(inputs.related) >= 2 && !loadGprOperand(emitter, inputs.related[1], regR10)) return false;
	if (operation.get == doir.core.primitives.Operation.remainder)
		return emitMovImm64(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
	if (operation.get == doir.core.primitives.Operation.divide) return emitOverflowDivide(emitter, number, target);
	if (operation.get == doir.core.primitives.Operation.negate) return emitOverflowNegate(emitter, number, target);
	if (operation.get == doir.core.primitives.Operation.shiftLeft) return emitOverflowShiftLeft(emitter, number, target);
	if (operation.get == doir.core.primitives.Operation.multiply) return emitOverflowMultiply(emitter, number, target);
	return emitOverflowAddSub(emitter, number, operation.get == doir.core.primitives.Operation.add, target);
}

private bool emitOverflowAddSub(ref Emitter emitter, doir.core.primitives.Number number, bool isAdd, Destination target) {
	immutable aluOp = isAdd ? cast(ubyte) 0x01 : cast(ubyte) 0x29;
	if (number.width == 64)
		return emitAluRR(emitter.bytes, aluOp, regRax, regR10) && emitSetCC(emitter.bytes, number.signed ? condO : condB, target.register) && commitDestination(emitter, target);
	if (number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regRax, number.width) || !emitSignExtendWidth(emitter.bytes, regR10, number.width)) return false;
	} else if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitZeroExtendWidth(emitter.bytes, regR10, number.width)) return false;
	if (!emitAluRR(emitter.bytes, aluOp, regRax, regR10) || !emitMovRR(emitter.bytes, regR11, regRax)) return false;
	if (number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regR11, number.width)) return false;
	} else if (!emitZeroExtendWidth(emitter.bytes, regR11, number.width)) return false;
	return emitAluRR(emitter.bytes, 0x39, regRax, regR11) && emitSetCC(emitter.bytes, condNE, target.register) && commitDestination(emitter, target);
}

private bool emitOverflowMultiply(ref Emitter emitter, doir.core.primitives.Number number, Destination target) {
	if (!emitPushReg(emitter.bytes, regRdx)) return false;
	if (number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regRax, number.width) || !emitSignExtendWidth(emitter.bytes, regR10, number.width)) return false;
		if (!emitUnaryF7(emitter.bytes, 5, regR10)) return false;
		if (number.width == 64) {
			if (!emitSetCC(emitter.bytes, condO, regRax)) return false;
		} else {
			if (!emitMovRR(emitter.bytes, regR11, regRax) || !emitSignExtendWidth(emitter.bytes, regR11, number.width)) return false;
			if (!emitAluRR(emitter.bytes, 0x39, regRax, regR11) || !emitSetCC(emitter.bytes, condNE, regR10)) return false;
			if (!emitMovRR(emitter.bytes, regR11, regRax) || !emitShiftImm(emitter.bytes, 7, regR11, 63)) return false;
			if (!emitAluRR(emitter.bytes, 0x39, regRdx, regR11) || !emitSetCC(emitter.bytes, condNE, regRax) || !emitAluRR(emitter.bytes, 0x09, regRax, regR10)) return false;
		}
	} else {
		if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitZeroExtendWidth(emitter.bytes, regR10, number.width)) return false;
		if (!emitUnaryF7(emitter.bytes, 4, regR10)) return false;
		if (number.width == 64) {
			if (!emitSetCC(emitter.bytes, condB, regRax)) return false;
		} else {
			if (!emitMovRR(emitter.bytes, regR11, regRax) || !emitZeroExtendWidth(emitter.bytes, regR11, number.width)) return false;
			if (!emitAluRR(emitter.bytes, 0x39, regRax, regR11) || !emitSetCC(emitter.bytes, condNE, regR10)) return false;
			if (!emitAluRR(emitter.bytes, 0x85, regRdx, regRdx) || !emitSetCC(emitter.bytes, condNE, regRax) || !emitAluRR(emitter.bytes, 0x09, regRax, regR10)) return false;
		}
	}
	return emitPopReg(emitter.bytes, regRdx) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitOverflowNegate(ref Emitter emitter, doir.core.primitives.Number number, Destination target) {
	if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width)) return false;
	if (!number.signed)
		return emitAluRR(emitter.bytes, 0x85, regRax, regRax) && emitSetCC(emitter.bytes, condNE, target.register) && commitDestination(emitter, target);
	immutable minSigned = 1UL << (number.width - 1);
	return emitMovImm64(emitter.bytes, regR10, minSigned) && emitAluRR(emitter.bytes, 0x39, regRax, regR10)
		&& emitSetCC(emitter.bytes, condE, target.register) && commitDestination(emitter, target);
}

private bool emitOverflowDivide(ref Emitter emitter, doir.core.primitives.Number number, Destination target) {
	if (!number.signed) return emitMovImm64(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
	immutable minSigned = 1UL << (number.width - 1);
	if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitSignExtendWidth(emitter.bytes, regR10, number.width)) return false;
	return emitMovImm64(emitter.bytes, regR11, minSigned) && emitAluRR(emitter.bytes, 0x39, regRax, regR11) && emitSetCC(emitter.bytes, condE, regRax)
		&& emitAluImm32(emitter.bytes, 7, regR10, -1) && emitSetCC(emitter.bytes, condE, regR10)
		&& emitAluRR(emitter.bytes, 0x21, regRax, regR10) && emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitOverflowShiftLeft(ref Emitter emitter, doir.core.primitives.Number number, Destination target) {
	if (!emitPushReg(emitter.bytes, regRcx) || !emitMovRR(emitter.bytes, regRcx, regR10)) return false;
	if (!emitZeroExtendWidth(emitter.bytes, regRax, number.width) || !emitMovRR(emitter.bytes, regR11, regRax)) return false;
	if (!emitShiftCl(emitter.bytes, 4, regR11) || !emitZeroExtendWidth(emitter.bytes, regR11, number.width)) return false;
	if (number.signed) {
		if (!emitSignExtendWidth(emitter.bytes, regR11, number.width) || !emitShiftCl(emitter.bytes, 7, regR11) || !emitZeroExtendWidth(emitter.bytes, regR11, number.width)) return false;
	} else if (!emitShiftCl(emitter.bytes, 5, regR11)) return false;
	return emitPopReg(emitter.bytes, regRcx) && emitAluRR(emitter.bytes, 0x39, regRax, regR11)
		&& emitSetCC(emitter.bytes, condNE, target.register) && commitDestination(emitter, target);
}


// --- direct GOT calls, HostServices hooks, and branch patching ---------------

private bool emitStatementHookCall(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length > doir.core.lowering.maxArguments)
		return failCompile(emitter, statement, "x64: host or compiler call exceeds maximum hook arguments", "pass at most sixteen arguments");
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	immutable bufOffset = isWin ? 32 : 0;
	immutable allocBytes = isWin ? 160 : 128;
	if (!emitAluImm32(emitter.bytes, 5, regRsp, allocBytes)) return false;
	foreach (i, operand; operands) {
		if (!loadGprOperand(emitter, operand, regRax) || !emitStore64(emitter.bytes, regRsp, bufOffset + cast(int) (i * 8), regRax))
			return false;
	}
	if (!emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), cast(ulong) cast(size_t) emitter.runtime)
		|| !emitMovImm64(emitter.bytes, abiArgReg(isWin, 1), cast(ulong) statement)
		|| !emitLeaMem(emitter.bytes, abiArgReg(isWin, 2), regRsp, bufOffset)
		|| !emitMovImm64(emitter.bytes, abiArgReg(isWin, 3), operands.length)
		|| !emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperRunStatementHook)
		|| !emitCallReg(emitter.bytes, regRax)
		|| !emitAluImm32(emitter.bytes, 0, regRsp, allocBytes))
		return false;
	immutable target = destinationOf(emitter, statement);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
	immutable width = declared is null ? 64 : doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width;
	return emitCommitRax(emitter, target, width);
}

private bool emitComptimeOsSpecial(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	immutable target = destinationOf(emitter, statement);
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	immutable rt = cast(ulong) cast(size_t) emitter.runtime;
	if (path == "os.process.exit" && inputs !is null && fp.dynarray.size(inputs.related) >= 1)
		return loadGprOperand(emitter, inputs.related[0], regR10)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeExit)
			&& emitCallReg(emitter.bytes, regRax);
	if (path == "os.heap.allocate" && inputs !is null && fp.dynarray.size(inputs.related) >= 2)
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeHeapAlloc)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	if (path == "os.heap.reallocate" && inputs !is null && fp.dynarray.size(inputs.related) >= 3)
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& loadGprOperand(emitter, inputs.related[2], regRax)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 2), regR11)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 3), regRax)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeHeapRealloc)
			&& emitCallReg(emitter.bytes, regRax) && emitCommitRax(emitter, target, 64);
	if (path == "os.heap.free" && inputs !is null && fp.dynarray.size(inputs.related) >= 1)
		return loadGprOperand(emitter, inputs.related[0], regR10)
			&& emitMovImm64(emitter.bytes, abiArgReg(isWin, 0), rt)
			&& emitMovRR(emitter.bytes, abiArgReg(isWin, 1), regR10)
			&& emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperComptimeHeapFree)
			&& emitCallReg(emitter.bytes, regRax);
	return false;
}

private bool emitOsCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	if (emitter.runtime.comptimeMode && (path == "os.process.exit" || path == "os.heap.allocate" || path == "os.heap.reallocate" || path == "os.heap.free"))
		return emitComptimeOsSpecial(emitter, statement, path);
	char[128] fullBuf;
	if (path.length + 4 > fullBuf.length)
		return failCompile(emitter, statement, "x64: std.os symbol name is too long", "use a standard std.os primitive");
	fp.lifecycle.copy(fullBuf[0 .. 4], "std.");
	fp.lifecycle.copy(fullBuf[4 .. 4 + path.length], path);
	void* symbolAddr = doir.core.std.os.resolveOsSymbol(fullBuf[0 .. 4 + path.length]);
	if (symbolAddr is null)
		return failCompile(emitter, statement, "x64: unknown std.os primitive", "check that the std.os symbol exists in doir.core.std.os");
	immutable argResult = emitCallArguments(emitter, statement);
	if (!argResult.ok) return false;
	if (!emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) symbolAddr) || !emitCallReg(emitter.bytes, regRax))
		return false;
	if (argResult.pushedStackBytes > 0 && !emitAluImm32(emitter.bytes, 0, regRsp, cast(int) argResult.pushedStackBytes)) return false;
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	if (target.isFloat) return emitXmmMove(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
	return emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private bool emitAssertHook(ref Emitter emitter, const(doir.core.components.ast.FunctionInputs)* inputs) {
	if (inputs is null || fp.dynarray.size(inputs.related) < 1) return true;
	if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
	if (!emitAluImm32(emitter.bytes, 4, regR10, 1)) return false;
	immutable passJump = fp.dynarray.size(emitter.bytes);
	if (!emitJccRel32(emitter.bytes, condNE, 0)) return false;
	const(char)[] message = "runtime assertion failed";
	if (fp.dynarray.size(inputs.related) >= 2 && emitter.evaluation.strings !is null) {
		const msgConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*emitter.evaluation.store, inputs.related[1]);
		if (msgConst !is null && msgConst.kind == doir.core.components.semantics.ComptimeKind.bytes)
			message = doir.core.strings.text(*emitter.evaluation.strings, doir.core.strings.StringId(cast(uint) msgConst.bits));
	}
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	if (!emitMovImm64(emitter.bytes, isWin ? regRcx : regRdi, cast(ulong) cast(size_t) emitter.runtime)
		|| !emitMovImm64(emitter.bytes, isWin ? regRdx : regRsi, cast(ulong) cast(size_t) message.ptr)
		|| !emitMovImm64(emitter.bytes, isWin ? regR8 : regRdx, message.length)
		|| !emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperRecordAssertFail)
		|| !emitCallReg(emitter.bytes, regRax)
		|| !emitMovImm64(emitter.bytes, regRax, 0) || !emitJumpToEpilogue(emitter))
		return false;
	patchU32(emitter.bytes, passJump + 2, cast(uint) (fp.dynarray.size(emitter.bytes) - (passJump + 6)));
	return true;
}

private bool emitHostHookCall(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*emitter.evaluation.store, statement);
	if (path == "diagnostics.assert") return emitAssertHook(emitter, inputs);
	immutable target = destinationOf(emitter, statement);
	immutable isWin = emitter.runtime.abi == doir.core.regalloc.X64Abi.win64;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
	} else if (!emitMovImm64(emitter.bytes, regR10, 0)) return false;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadGprOperand(emitter, inputs.related[1], regR11)) return false;
	} else if (!emitMovImm64(emitter.bytes, regR11, 0)) return false;
	if (!isWin) {
		if (!emitMovImm64(emitter.bytes, regRdi, cast(ulong) cast(size_t) emitter.runtime)
			|| !emitMovImm64(emitter.bytes, regRsi, cast(ulong) cast(size_t) path.ptr)
			|| !emitMovImm64(emitter.bytes, regRdx, path.length)
			|| !emitMovRR(emitter.bytes, regRcx, regR10) || !emitMovRR(emitter.bytes, regR8, regR11))
			return false;
	} else {
		if (!emitMovImm64(emitter.bytes, regRcx, cast(ulong) cast(size_t) emitter.runtime)
			|| !emitMovImm64(emitter.bytes, regRdx, cast(ulong) cast(size_t) path.ptr)
			|| !emitMovImm64(emitter.bytes, regR8, path.length) || !emitMovRR(emitter.bytes, regR9, regR10))
			return false;
	}
	if (!emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) &helperRunHostHook) || !emitCallReg(emitter.bytes, regRax)) return false;
	if (!target.valid) return true;
	return emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private struct CallArgResult {
	uint pushedStackBytes = 0;
	bool ok = false;
}

private bool emitDirectCall(ref Emitter emitter, ecrs.registry.EntityId statement) {
	if (emitter.resolveSlot is null)
		return failCompile(emitter, statement, "x64: direct call has no slot resolver", "provide a SlotResolver when compiling functions with callees");
	immutable slot = emitter.resolveSlot(emitter.slotContext, statement);
	const gotSlot = slot == fp.pointer.notFound ? null : slotAddress(*emitter.runtime, slot);
	if (gotSlot is null)
		return failCompile(emitter, statement, "x64: direct callee GOT slot could not be resolved", "allocate a GOT slot for every direct callee");
	immutable argResult = emitCallArguments(emitter, statement);
	if (!argResult.ok) return false;
	// Indirect W^X GOT call: mov rax, imm64(&got[slot]); call qword ptr [rax]
	if (!emitMovImm64(emitter.bytes, regRax, cast(ulong) cast(size_t) gotSlot) || !putByte(emitter.bytes, 0xFF) || !putByte(emitter.bytes, 0x10))
		return false;
	if (argResult.pushedStackBytes > 0 && !emitAluImm32(emitter.bytes, 0, regRsp, cast(int) argResult.pushedStackBytes)) return false;
	immutable target = destinationOf(emitter, statement);
	if (!target.valid) return true;
	if (target.isFloat) return emitXmmMove(emitter.bytes, target.register, 0) && commitDestination(emitter, target);
	return emitMovRR(emitter.bytes, target.register, regRax) && commitDestination(emitter, target);
}

private CallArgResult emitCallStackArgs(ref Emitter emitter, const(ecrs.registry.EntityId)[] stackArgs) {
	if (stackArgs.length == 0) return CallArgResult(0, true);
	immutable oddPad = (stackArgs.length & 1) != 0 ? 8u : 0u;
	if (oddPad != 0 && !emitAluImm32(emitter.bytes, 5, regRsp, 8)) return CallArgResult.init;
	foreach_reverse (argument; stackArgs)
		if (!loadGprOperand(emitter, argument, regRax) || !emitPushReg(emitter.bytes, regRax)) return CallArgResult.init;
	return CallArgResult(cast(uint) (stackArgs.length * 8) + oddPad, true);
}

private CallArgResult emitCallArguments(ref Emitter emitter, ecrs.registry.EntityId statement) {
	auto store = emitter.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return CallArgResult(0, true);
	ecrs.registry.EntityId[16] stackArgs, spillEntities;
	ubyte[16] gprSrc, gprDst, xmmSrc, xmmDst, spillRegs;
	bool[16] spillIsFloat;
	size_t stackArgCount = 0, genArg = 0, fltArg = 0, gprMoveCount = 0, xmmMoveCount = 0, spillLoadCount = 0;
	foreach (i, argument; fp.dynarray.slice(inputs.related)) {
		immutable floatFlag = isFloatEntity(emitter, argument);
		bool onStack = false;
		ubyte abiReg = 0;
		if (emitter.profile.unifiedArgSlots) {
			const regs = floatFlag ? emitter.profile.floatArgRegs : emitter.profile.generalArgRegs;
			if (i < regs.length) abiReg = cast(ubyte) (floatFlag ? regs[i] - xmmBase : regs[i]);
			else onStack = true;
		} else if (floatFlag) {
			if (fltArg < emitter.profile.floatArgRegs.length) abiReg = cast(ubyte) (emitter.profile.floatArgRegs[fltArg] - xmmBase);
			else onStack = true;
			++fltArg;
		} else {
			if (genArg < emitter.profile.generalArgRegs.length) abiReg = cast(ubyte) emitter.profile.generalArgRegs[genArg];
			else onStack = true;
			++genArg;
		}
		if (onStack) {
			stackArgs[stackArgCount++] = argument;
			continue;
		}
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, argument, emitter.profile.targetIndex);
		if (phys !is null && phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register && (floatFlag == (phys.value >= xmmBase))) {
			if (floatFlag) {
				xmmSrc[xmmMoveCount] = cast(ubyte) (phys.value - xmmBase);
				xmmDst[xmmMoveCount++] = abiReg;
			} else {
				gprSrc[gprMoveCount] = cast(ubyte) phys.value;
				gprDst[gprMoveCount++] = abiReg;
			}
		} else {
			spillEntities[spillLoadCount] = argument;
			spillRegs[spillLoadCount] = abiReg;
			spillIsFloat[spillLoadCount++] = floatFlag;
		}
	}
	immutable stacked = emitCallStackArgs(emitter, stackArgs[0 .. stackArgCount]);
	if (!stacked.ok) return CallArgResult.init;
	if (!emitParallelMoves(emitter.bytes, gprSrc[0 .. gprMoveCount], gprDst[0 .. gprMoveCount], regR11, false)) return CallArgResult.init;
	if (!emitParallelMoves(emitter.bytes, xmmSrc[0 .. xmmMoveCount], xmmDst[0 .. xmmMoveCount], xmmScratchB, true)) return CallArgResult.init;
	foreach (k; 0 .. spillLoadCount) {
		if (spillIsFloat[k]) {
			const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, spillEntities[k]);
			immutable isDouble = declared is null || doir.core.regalloc.numberOf(*emitter.evaluation, declared.type).width == 64;
			if (!loadXmmOperand(emitter, spillEntities[k], spillRegs[k], isDouble)) return CallArgResult.init;
		} else if (!loadGprOperand(emitter, spillEntities[k], spillRegs[k])) return CallArgResult.init;
	}
	return stacked;
}

private bool patchBranches(ref Emitter emitter) {
	foreach (ref patch; fp.dynarray.slice(emitter.patches)) {
		size_t targetOffset = emitter.epilogueOffset;
		if (!patch.toEpilogue) {
			bool found = false;
			foreach (ref label; fp.dynarray.slice(emitter.labels))
				if (label.entity == patch.target) {
					targetOffset = label.byteOffset;
					found = true;
					break;
				}
			if (!found) return failCompile(emitter, patch.target, "x64: branch targets an unknown label", "verify every jump targets a placed label");
		}
		immutable delta = cast(ptrdiff_t) targetOffset - cast(ptrdiff_t) (patch.dispOffset + 4);
		patchU32(emitter.bytes, patch.dispOffset, cast(uint) cast(int) delta);
	}
	return true;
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
		~ "\t\tdivide : (T: deduced type, a: T, b: T) -> T\n"
		~ "\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tshift_left : (T: deduced type, a: T, b: T) -> T\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tremainder : (T: deduced type, a: T, b: T) -> T\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (T: deduced type, p: T) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv) -> Tv\n\t}\n"
		~ "\tos : namespace = {\n"
		~ "\t\tmemory : namespace = {\n\t\t\tpage_size : () -> pointer_sized\n\t\t}\n"
		~ "\t\tprocess : namespace = {\n\t\t\texit : (code: u8) -> void\n\t\t}\n"
		~ "\t\theap : namespace = {\n"
		~ "\t\t\tallocate : (size: pointer_sized, alignment: pointer_sized) -> c_string\n"
		~ "\t\t\tfree : (p: c_string) -> void\n"
		~ "\t\t}\n"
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

	private size_t slotZeroResolver(void*, ecrs.registry.EntityId) { return 0; }

	private struct LazyTestContext {
		NativeRuntime* runtime;
		void* realTarget;
		size_t invocations;
	}

	private extern(C) void* testLazyCompile(void* raw, size_t slot) @trusted {
		auto context = cast(LazyTestContext*) raw;
		++context.invocations;
		auto address = slotAddress(*context.runtime, slot);
		if (address !is null) *address = context.realTarget;
		return context.realTarget;
	}
}

@system unittest { // native x86-64 compiles recursive fib, floats, GOT lazy stubs, and runtime diagnostics.assert cleanly
	static if (supported) {
		Fixture fixture;
		openFixture(fixture, "fib : (n: std.u64) -> std.u64 = {\n"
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
			~ "\tmsg : std.c_string = \"bad input\"\n"
			~ "\t_ : void = std.diagnostics.assert(ok, msg)\n"
			~ "\tr : std.f64 = std.square_root(x)\n"
			~ "\t_ : _ = std.return(r)\n}\n");
		scope(exit) closeFixture(fixture);

		immutable fibEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
		immutable sqrtEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];
		doir.core.lowering.LoweredFunction fibLowered, sqrtLowered;
		scope(exit) doir.core.lowering.free(fixture.store, fibLowered);
		scope(exit) doir.core.lowering.free(fixture.store, sqrtLowered);
		assert(doir.core.lowering.lowerFunction(fixture.evaluation, fibEntity, null, fibLowered) == doir.core.lowering.Lowered.done, "fib lowers");
		assert(doir.core.lowering.lowerFunction(fixture.evaluation, sqrtEntity, null, sqrtLowered) == doir.core.lowering.Lowered.done, "check_sqrt lowers");

		const profile = doir.core.regalloc.hostX64RegisterProfile();
		doir.core.regalloc.AllocationResult fibAlloc, sqrtAlloc;
		scope(exit) doir.core.regalloc.free(fibAlloc);
		scope(exit) doir.core.regalloc.free(sqrtAlloc);
		assert(doir.core.regalloc.allocate(fixture.evaluation, fibLowered, profile, fibAlloc), "fib allocates");
		assert(doir.core.regalloc.allocate(fixture.evaluation, sqrtLowered, profile, sqrtAlloc), "check_sqrt allocates");

		NativeRuntime runtime;
		scope(exit) free(runtime);
		immutable fibSlot = allocateSlot(runtime, null);
		assert(fibSlot == 0, "allocated slot 0 for fib");

		NativeFunction fibCode, sqrtCode;
		scope(exit) free(fibCode);
		scope(exit) free(sqrtCode);
		assert(compileFunction(fixture.evaluation, fibLowered, fibAlloc, profile, runtime, &slotZeroResolver, null, fibCode), "fib compiles natively");
		assert(compileFunction(fixture.evaluation, sqrtLowered, sqrtAlloc, profile, runtime, null, null, sqrtCode), "check_sqrt compiles natively");

		// Install a strictly W^X lazy stub in slot 0 and verify it compiles on first call and patches the GOT!
		LazyTestContext lazyContext = LazyTestContext(&runtime, entryOf(fibCode), 0);
		const stub = createLazyStub(runtime, fibSlot, &testLazyCompile, &lazyContext);
		assert(stub !is null, "lazy stub created in W^X page");

		// Direct extern(C) call through the lazy stub!
		alias FibFn = extern(C) ulong function(ulong) @nogc nothrow;
		auto fibDirect = cast(FibFn) stub;
		assert(fibDirect(10) == 55, "direct extern(C) call through W^X lazy stub returns fib(10) == 55");
		assert(lazyContext.invocations == 1, "lazy callback ran exactly once, subsequent recursive calls hit patched GOT directly");
		assert(*slotAddress(runtime, fibSlot) is entryOf(fibCode), "GOT slot now points straight to compiled native entry");

		// Generic C-ABI invoker with float + integer args and runtime assert check.
		double sixteen = 16.0;
		ulong[2] okArgs = [*cast(ulong*) &sixteen, 1];
		doir.core.regalloc.RegisterClass[2] argClasses = [doir.core.regalloc.RegisterClass.floating, doir.core.regalloc.RegisterClass.general];
		ulong sqrtBits;
		sqrtBits = 0;
		assert(callEntry(runtime, entryOf(sqrtCode), okArgs[], argClasses[], doir.core.regalloc.RegisterClass.floating, sqrtBits), "native check_sqrt(16.0, true) succeeds");
		assert(*cast(double*) &sqrtBits == 4.0, "native sqrt(16.0) == 4.0");

		ulong[2] badArgs = [*cast(ulong*) &sixteen, 0];
		assert(!callEntry(runtime, entryOf(sqrtCode), badArgs[], argClasses[], doir.core.regalloc.RegisterClass.floating, sqrtBits), "native check_sqrt(16.0, false) reports assertion failure");
		assert(runtime.failed, "runtime records assertion failure");
		assert(runtime.failureMessage == "bad input", "assertion message preserved");
	}
}

@system unittest { // x64BackendPlugin drives doir.core.jit with lazy compilation and JitCompiled store components
	static if (supported) {
		Fixture fixture;
		openFixture(fixture, "double_it : (x: std.u64) -> std.u64 = {\n\ts : std.u64 = std.integer.add(x, x)\n\t_ : _ = std.return(s)\n}\n"
			~ "quad : (x: std.u64) -> std.u64 = {\n\ta : std.u64 = double_it(x)\n\tb : std.u64 = double_it(a)\n\t_ : _ = std.return(b)\n}\n");
		scope(exit) closeFixture(fixture);

		auto jit = doir.core.jit.create(fixture.evaluation);
		scope(exit) doir.core.jit.free(jit);
		assert(doir.core.jit.registerBackend(jit, x64BackendPlugin()), "registers x64 plugin");
		assert(doir.core.jit.compileNamed(jit, "quad"), "compiles quad with lazy stub for double_it");
		immutable doubleEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
		assert(ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, doubleEntity).lazyStub, "double_it starts lazy");

		alias QuadFn = extern(C) ulong function(ulong) @nogc nothrow;
		auto quadFn = cast(QuadFn) doir.core.jit.addressOf(jit, "quad");
		assert(quadFn !is null, "addressOf returns direct C-ABI pointer");
		assert(quadFn(9) == 36, "direct native call triggers lazy stub for double_it and returns 36");
		assert(!ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, doubleEntity).lazyStub, "double_it upgraded to compiled");
		doir.core.jit.validateInvariants(jit);
	}
}

@system unittest { // x64 comptime mode enforces deadline timeout, checked memory faults, N-Undefined, and std.os dispatch with clean unwind
	static if (supported) {
		Fixture fixture;
		openFixture(fixture, "u64_ptr : type = compiler.pointer(std.u64)\n"
			~ "page : () -> std.pointer_sized = {\n\tp : std.pointer_sized = std.os.memory.page_size()\n\t_ : _ = std.return(p)\n}\n"
			~ "spin : () -> std.u64 = {\n\tc : block = {\n\t\tt : std.u1 = 1\n\t\t_ : _ = std.block_result(t)\n\t}\n"
			~ "\tb : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n\t_ : void = std.while(c, b)\n\tz : std.u64 = 0\n\t_ : _ = std.return(z)\n}\n"
			~ "div_zero : (a: std.u64, b: std.u64) -> std.u64 = {\n\tq : std.u64 = std.integer.divide(a, b)\n\t_ : _ = std.return(q)\n}\n"
			~ "bad_shift : (a: std.u64, b: std.u64) -> std.u64 = {\n\tr : std.u64 = std.shift_left(a, b)\n\t_ : _ = std.return(r)\n}\n"
			~ "uaf : (sz: std.pointer_sized, al: std.pointer_sized) -> std.u8 = {\n"
			~ "\tp : std.c_string = std.os.heap.allocate(sz, al)\n\t_ : void = std.os.heap.free(p)\n"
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
		assert(doir.core.jit.registerBackend(jit, x64BackendPlugin()), "registers x64");

		doir.core.jit.JitComptimeConfig config;
		config.comptimeMode = true;
		config.comptimeMemory = &memory;
		config.osTable = &osTable;
		config.deadlineNs = bc.thread.monotonicNanoseconds() + 50_000_000UL;
		doir.core.jit.setComptimeConfig(jit, config);

		ulong answer;
		answer = 0;
		assert(doir.core.jit.call(jit, "page", null, answer), "std.os.memory.page_size succeeds");
		assert(answer > 0, "page_size is positive");

		assert(!doir.core.jit.call(jit, "spin", null, answer), "infinite loop hits deadline timeout");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.timeout, "reports TrapCode.timeout");

		config.deadlineNs = bc.thread.monotonicNanoseconds() + 5_000_000_000UL;
		doir.core.jit.setComptimeConfig(jit, config);

		ulong[2] divArgs = [10, 0];
		assert(!doir.core.jit.call(jit, "div_zero", divArgs[], answer), "div by zero traps in comptime mode");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.undefinedOperation, "reports undefinedOperation for div0");

		ulong[2] shiftArgs = [1, 64];
		assert(!doir.core.jit.call(jit, "bad_shift", shiftArgs[], answer), "shift >= 64 traps in comptime mode");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.undefinedOperation, "reports undefinedOperation for shift");

		ulong[2] heapArgs = [16, 8];
		assert(!doir.core.jit.call(jit, "uaf", heapArgs[], answer), "use-after-free traps cleanly");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.memoryFault, "reports memoryFault on use-after-free");

		assert(!doir.core.jit.call(jit, "dangling", null, answer), "dangling stack pointer traps across return");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.memoryFault, "reports memoryFault on dangling stack");

		ulong[1] exitArgs = [7];
		assert(!doir.core.jit.call(jit, "trap_exit", exitArgs[], answer), "std.os.process.exit traps without killing host");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.exitCalled, "reports TrapCode.exitCalled");
		assert(osCtx.exitCalled, "ComptimeOsContext recorded exit");
		assert(osCtx.exitStatus == 7, "ComptimeOsContext captured status 7");
	}
}
