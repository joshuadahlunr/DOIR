/// Native x86-64 machine-code backend and strictly W^X GOT lazy compilation stubs (`T-Intrinsic`, `H-Target`, `L-Embed`, `roadmap.md` Phase 8).
/// Emits x86-64 instructions directly from a flat standard-DOIR `LoweredFunction` and its `AllocationResult` into page-backed `fp.dynarray.createExecutable!ubyte` buffers, transitioning every code page from RW to RX once and never patching executable memory in place.
/// Uses the host platform's native C ABI (System V AMD64 on POSIX, Win64 x64 on Windows) so compiled entry points are directly `extern(C)`-callable without trampolines.
///
/// Examples:
/// ---
/// version(X86_64) assert(supported);
/// ---
module doir.core.backends.x64;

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
static import fp.algorithms;
static import fp.dynarray;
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

/// Shared native runtime holding the mutable RW GOT table, lazy-stub code pages, generic C-ABI invoker, and assertion failure state.
struct NativeRuntime {
	GotChunk* gotHead = null; /// Linked chunks of permanently stable RW GOT function-pointer entries.
	size_t slotCount = 0; /// Total number of allocated GOT slots.
	fp.dynarray.DynamicArray!(fp.dynarray.DynamicArray!ubyte) stubPages; /// Sealed RX pages holding W^X lazy stubs.
	fp.dynarray.DynamicArray!ubyte invokerCode; /// Sealed RX generic C-ABI invoker supporting up to 16 mixed int/float arguments.
	const(char)[] failureMessage; /// Assertion or trap message from the most recent execution.
	NativeHostCallback hostCallback = null; /// Optional callback for custom runtime host hooks.
	void* hostContext = null; /// Opaque context forwarded to `hostCallback`.
	doir.core.regalloc.X64Abi abi = hostAbi(); /// Active x86-64 calling convention.
	bool failed = false; /// True if the most recent native execution failed a runtime assertion.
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
	runtime.failureMessage = null;
	static if (!supported) {
		return false;
	} else {
		if (entry is null || arguments.length > 16 || arguments.length != argumentClasses.length) return false;
		if (!ensureInvoker(runtime)) return false;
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
		alias InvokerFn = extern(C) ulong function(void*, const(ulong)*, const(ulong)*, const(ulong)*, size_t, uint) @nogc nothrow;
		auto invoker = cast(InvokerFn) fp.dynarray.slice(runtime.invokerCode).ptr;
		result = invoker(entry, gprSlots.ptr, xmmSlots.ptr, stackSlots.ptr, stackCount, returnClass == doir.core.regalloc.RegisterClass.floating ? 1u : 0u);
		return !runtime.failed;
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
	/// version(DoirJitDynamicPlugin) assert(doir_jit_backend_v1() is x64BackendPlugin());
	/// ---
	export extern(C) const(doir.core.jit.JitBackendPlugin)* doir_jit_backend_v1() {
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
);


// --- runtime C helpers for float.remainder and HostServices ------------------

// wrapper: C-ABI helper called by emitted x86-64 code for exact `f32` remainder
private extern(C) ulong helperFloatRemF32(ulong leftBits, ulong rightBits) @trusted {
	return doir.core.primitives.evaluate(doir.core.primitives.Operation.remainder, doir.core.primitives.Number(32, false, true), leftBits, rightBits).bits;
}

// wrapper: C-ABI helper called by emitted x86-64 code for exact `f64` remainder
private extern(C) ulong helperFloatRemF64(ulong leftBits, ulong rightBits) @trusted {
	return doir.core.primitives.evaluate(doir.core.primitives.Operation.remainder, doir.core.primitives.Number(64, false, true), leftBits, rightBits).bits;
}

private extern(C) void helperRecordAssertFail(NativeRuntime* runtime, const(char)* messagePtr, size_t messageLen) @trusted {
	if (runtime is null) return;
	runtime.failed = true;
	runtime.failureMessage = (messagePtr !is null && messageLen > 0) ? messagePtr[0 .. messageLen] : "runtime assertion failed";
}

private extern(C) ulong helperRunHostHook(NativeRuntime* runtime, const(char)* pathPtr, size_t pathLen, ulong firstArg, ulong secondArg) @trusted {
	if (runtime is null || runtime.hostCallback is null) return 0;
	bool hookFailed;
	hookFailed = false;
	const path = (pathPtr !is null && pathLen > 0) ? pathPtr[0 .. pathLen] : null;
	immutable answer = runtime.hostCallback(runtime.hostContext, path, firstArg, secondArg, hookFailed);
	if (hookFailed) {
		runtime.failed = true;
		runtime.failureMessage = "runtime host hook failed";
	}
	return answer;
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

private bool ensureInvoker(ref NativeRuntime runtime) {
	if (fp.dynarray.size(runtime.invokerCode) != 0) return true;
	fp.dynarray.DynamicArray!ubyte scratch;
	scope(exit) fp.dynarray.free(scratch);
	immutable encoded = runtime.abi == doir.core.regalloc.X64Abi.win64 ? encodeWin64Invoker(scratch) : encodeSysVInvoker(scratch);
	if (!encoded) return false;
	return sealExecutableBuffer(scratch, runtime.invokerCode);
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

private bool encodeInvokerEpilogue(ref fp.dynarray.DynamicArray!ubyte bytes) {
	if (!emitCallReg(bytes, regR12)) return false;
	if (!emitAluRR(bytes, 0x85, regR13, regR13)) return false;
	immutable skipFloatRet = fp.dynarray.size(bytes);
	if (!emitJccRel32(bytes, condE, 0)) return false;
	if (!emitMovXmmToGpr(bytes, regRax, 0, true)) return false;
	patchU32(bytes, skipFloatRet + 2, cast(uint) (fp.dynarray.size(bytes) - (skipFloatRet + 6)));
	return emitLeaMem(bytes, regRsp, regRbp, -16) && emitPopReg(bytes, regR13) && emitPopReg(bytes, regR12) && emitPopReg(bytes, regRbp) && putByte(bytes, 0xC3);
}

private bool encodeSysVInvoker(ref fp.dynarray.DynamicArray!ubyte bytes) {
	// Signature: ulong invoke(rdi=target, rsi=gpr*, rdx=xmm*, rcx=stk*, r8=stkCount, r9=returnsFloat)
	if (!emitPushReg(bytes, regRbp) || !emitMovRR(bytes, regRbp, regRsp)
		|| !emitPushReg(bytes, regR12) || !emitPushReg(bytes, regR13))
		return false;
	if (!emitMovRR(bytes, regR12, regRdi) || !emitMovRR(bytes, regR13, regR9)) return false;
	if (!encodeInvokerStackLoop(bytes, regR8, regRcx, regR10)) return false;
	foreach (ubyte index; 0 .. 8)
		if (!emitXmmLoad64(bytes, index, regRdx, index * 8)) return false;
	if (!emitLoad64(bytes, regRdi, regRsi, 0) || !emitLoad64(bytes, regRdx, regRsi, 16)
		|| !emitLoad64(bytes, regRcx, regRsi, 24) || !emitLoad64(bytes, regR8, regRsi, 32)
		|| !emitLoad64(bytes, regR9, regRsi, 40) || !emitLoad64(bytes, regRsi, regRsi, 8))
		return false;
	return encodeInvokerEpilogue(bytes);
}

private bool encodeWin64Invoker(ref fp.dynarray.DynamicArray!ubyte bytes) {
	// Signature: ulong invoke(rcx=target, rdx=gpr*, r8=xmm*, r9=stk*, [rbp+48]=stkCount, [rbp+56]=returnsFloat)
	if (!emitPushReg(bytes, regRbp) || !emitMovRR(bytes, regRbp, regRsp)
		|| !emitPushReg(bytes, regR12) || !emitPushReg(bytes, regR13))
		return false;
	if (!emitMovRR(bytes, regR12, regRcx) || !emitLoad64(bytes, regR13, regRbp, 56) || !emitLoad64(bytes, regR10, regRbp, 48))
		return false;
	if (!encodeInvokerStackLoop(bytes, regR10, regR9, regR11)) return false;
	if (!emitAluImm32(bytes, 5, regRsp, 32)) return false;
	foreach (ubyte index; 0 .. 4)
		if (!emitXmmLoad64(bytes, index, regR8, index * 8)) return false;
	if (!emitLoad64(bytes, regRcx, regRdx, 0) || !emitLoad64(bytes, regR8, regRdx, 16)
		|| !emitLoad64(bytes, regR9, regRdx, 24) || !emitLoad64(bytes, regRdx, regRdx, 8))
		return false;
	return encodeInvokerEpilogue(bytes);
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
		return emitMovImm64(emitter.bytes, targetGpr, constant.bits);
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

private bool emitPrologue(ref Emitter emitter) {
	if (!emitPushReg(emitter.bytes, regRbp) || !emitMovRR(emitter.bytes, regRbp, regRsp)) return false;
	foreach (i; 0 .. emitter.savedGprCount)
		if (!emitPushReg(emitter.bytes, emitter.savedGprs[i])) return false;
	if (emitter.subRspBytes > 0 && !emitAluImm32(emitter.bytes, 5, regRsp, cast(int) emitter.subRspBytes)) return false;
	foreach (i; 0 .. emitter.savedXmmCount) {
		immutable disp = -cast(int) (emitter.savedGprCount * 8 + (i + 1) * 16);
		if (!emitXmmStore128(emitter.bytes, regRbp, disp, emitter.savedXmms[i])) return false;
	}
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
	if (path == "place_label") return fp.dynarray.pushBack(emitter.labels, LabelTarget(statement, fp.dynarray.size(emitter.bytes)));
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
	if (path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null)
		return emitHostHookCall(emitter, statement, path);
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
		if (constant !is null) bits = constant.bits;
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

private bool emitStackOp(ref Emitter emitter, ecrs.registry.EntityId statement, const(char)[] path) {
	immutable target = destinationOf(emitter, statement);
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
		return emitMemoryLoad(emitter, regR10, 0, number, target);
	}
	if (path == "pointers.store" && inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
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
	if (path == "pointers.difference")
		return loadGprOperand(emitter, inputs.related[0], regR10) && loadGprOperand(emitter, inputs.related[1], regR11)
			&& emitAluRR(emitter.bytes, 0x29, regR10, regR11) && emitMovRR(emitter.bytes, target.register, regR10) && commitDestination(emitter, target);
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
		if (byteAlignedScalar) return emitMemoryLoad(emitter, regR10, byteOffset, layout.number, target);
		return emitBitFieldLoad(emitter, regR10, byteOffset, bitShift, layout.number.width, target);
	}
	if (path == "pointers.store_field" && fp.dynarray.size(inputs.related) >= 3) {
		if (!loadGprOperand(emitter, inputs.related[0], regR10)) return false;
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

private bool emitIntegerDivRem(ref Emitter emitter, doir.core.primitives.Number number, bool isRemainder, Destination target) {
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
	if (path == "would_overflow.truncate") return emitOverflowTruncate(emitter, inputs.related[0], fromNum, toNum, target);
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
	if (!loadGprOperand(emitter, operand, regRax) || !emitZeroExtendWidth(emitter.bytes, regRax, fromNum.width)) return false;
	if (!emitMovRR(emitter.bytes, regR10, regRax) || !emitZeroExtendWidth(emitter.bytes, regR10, toNum.width)) return false;
	if (toNum.signed && !emitSignExtendWidth(emitter.bytes, regR10, toNum.width)) return false;
	if (!emitZeroExtendWidth(emitter.bytes, regR10, fromNum.width)) return false;
	return emitAluRR(emitter.bytes, 0x39, regRax, regR10) && emitSetCC(emitter.bytes, condNE, target.register) && commitDestination(emitter, target);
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
		~ "\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_less_equal : (T: deduced type, a: T, b: T) -> u1\n"
		~ "\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tremainder : (T: deduced type, a: T, b: T) -> T\n\t}\n"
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
