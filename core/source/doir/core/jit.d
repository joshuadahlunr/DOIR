/// Embedder waterfall JIT and backend plugin interface (`L-Embed`, `T-Intrinsic`, `H-Det`, `roadmap.md` Phase 8).
/// `doir-core` intentionally ships no built-in native or VM JIT backend: every fast or fallback backend implements `JitBackendPlugin` and is either registered statically (`registerBackend`) or loaded dynamically (`loadBackendPlugin`) from a shared library exporting `doir_jit_backend_v2`.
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
static import doir.core.evaluation;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.regalloc;
static import doir.core.std.memory;
static import doir.core.std.os;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io.library;
static import fp.pointer;
static import std.algorithm.mutation;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- backend plugin ABI ------------------------------------------------------

/// ABI version checked when registering or dynamically loading a `JitBackendPlugin`.
enum uint jitBackendAbiVersion = 2;

/// C symbol name exported by dynamic JIT backend plugin shared libraries.
enum string jitBackendExportSymbol = "doir_jit_backend_v2";

/// Structured failure reason reported by a JIT backend plugin after a failed `call` (`H-Det`, `IL-Steps`, `IL-Memory`).
enum TrapCode : ubyte {
	none, /// No trap occurred.
	assertion, /// `std.diagnostics.assert` condition evaluated to false.
	undefinedOperation, /// Undefined arithmetic or shift (`N-Undefined`).
	signedOverflow, /// Signed division overflow (`N-Overflow`).
	memoryFault, /// Checked comptime memory violation (`MEM-Heap`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`).
	outOfMemory, /// Comptime memory or stack limit exceeded (`IL-Memory`).
	timeout, /// Comptime evaluation exceeded its wall-clock deadline (`IL-Steps`).
	exitCalled, /// `std.os.process.exit` was called during comptime execution.
	hookFailed, /// A `HostServices` or `compiler.*` hook failed during execution.
	hookPending, /// A `HostServices` or `compiler.*` hook returned `pending`.
	invalidCall, /// Slot out of range, missing entry, or lazy callee compilation failed.
}

/// C-ABI callback invoked by a backend plugin during comptime execution for `HostServices` and `compiler.*` statements (`C-Interpret`, `H-Hook`).
alias StatementHookCallback = extern(C) bool function(
	void* context,
	ecrs.registry.EntityId statement,
	const(ulong)* argBits,
	size_t argCount,
	ulong* resultBits,
	bool* isPending,
) @nogc nothrow;

/// Execution configuration supplied by `Jit` to a backend plugin for comptime evaluation (`C-Interpret`, `IL-Steps`, `IL-Memory`).
struct JitComptimeConfig {
	ulong deadlineNs = 0; /// Monotonic nanosecond deadline (`bc.thread.monotonicNanoseconds()`); `0` disables timeout polling.
	doir.core.std.memory.ComptimeMemory* comptimeMemory = null; /// Checked comptime memory store, or null for unchecked runtime execution.
	doir.core.std.os.OsTable* osTable = null; /// Active `std.os` dispatch table, or null to use the live host OS table.
	StatementHookCallback statementCallback = null; /// Optional callback for `HostServices` and `compiler.*` statements.
	void* statementContext = null; /// Opaque pointer forwarded to `statementCallback`.
	bool comptimeMode = false; /// True to enable checked comptime memory, `N-Undefined` traps, and cooperative deadline polling.
}

/// Host callbacks supplied by `Jit` to a backend plugin runtime when `createRuntime` is called.
struct JitHostApi {
	void* hostContext = null; /// Permanently stable host handle passed back to every callback below.
	void* ecrsRegistry = null; /// Host `ecrs.registry.registryHandle()` so dynamic plugins share every `ComponentId`.
	extern(C) bool function(void* hostContext, size_t slot) @nogc nothrow compileLazy = null; /// Compiles lazy `slot` on demand; returns true on success.
	extern(C) void* function(void* hostContext, size_t slot) @nogc nothrow compileLazyNative = null; /// Compiles lazy `slot` and returns its native entry point (or null).
	extern(C) size_t function(void* hostContext, ecrs.registry.EntityId callSite) @nogc nothrow resolveSlot = null; /// Resolves a direct call statement entity to its backend slot index (`fp.pointer.notFound` if missing).
}

/// Metadata produced by `JitBackendPlugin.compileSlot` for one compiled function.
struct JitCompiledSlot {
	void* entry = null; /// Directly `extern(C)`-callable entry point for native backends, or null for non-native backends.
	uint codeSize = 0; /// Emitted native byte count, bytecode opcode count, or zero for direct interpreters.
	bool isNativeEntry = false; /// True if `entry` is directly callable using the host platform C ABI.
}

/// Pure C-ABI vtable implemented by every statically linked or dynamically loaded JIT backend plugin.
struct JitBackendPlugin {
	uint abiVersion = jitBackendAbiVersion; /// Must equal `jitBackendAbiVersion`.
	const(char)* name = null; /// NUL-terminated backend name (e.g. `"x64"`, `"mizu"`, `"doir-fallback"`).
	extern(C) bool function() @nogc nothrow supported = null; /// True when this backend can execute on the current host.
	extern(C) bool function(size_t targetIndex, doir.core.regalloc.RegisterProfile* output) @nogc nothrow registerProfile = null; /// Optional: fills `*output` and returns true if this backend wants linear-scan register allocation.
	extern(C) void* function(JitHostApi* hostApi) @nogc nothrow createRuntime = null; /// Allocates and returns an opaque backend runtime instance.
	extern(C) void function(void* runtime) @nogc nothrow destroyRuntime = null; /// Releases an opaque backend runtime instance.
	extern(C) size_t function(void* runtime) @nogc nothrow allocateSlot = null; /// Reserves a new function slot index (`fp.pointer.notFound` on refusal).
	extern(C) void* function(void* runtime, size_t slot) @nogc nothrow createLazyStub = null; /// Optional: installs a lazy compilation stub in `slot` and returns its native entry point (or null).
	extern(C) bool function(
		void* runtime,
		size_t slot,
		doir.core.evaluation.Evaluation* evaluation,
		const(doir.core.lowering.LoweredFunction)* lowered,
		const(doir.core.regalloc.AllocationResult)* allocation,
		const(doir.core.regalloc.RegisterProfile)* profile,
		JitCompiledSlot* output,
	) @nogc nothrow compileSlot = null; /// Compiles `lowered` into `slot` and populates `*output`.
	extern(C) bool function(
		void* runtime,
		size_t slot,
		const(ulong)* arguments,
		const(doir.core.regalloc.RegisterClass)* argumentClasses,
		size_t argumentCount,
		doir.core.regalloc.RegisterClass returnClass,
		ulong* result,
	) @nogc nothrow callSlot = null; /// Executes compiled (or lazy) `slot` with `arguments` and writes the 64-bit bit pattern to `*result`.
	extern(C) void* function(void* runtime, size_t slot) @nogc nothrow addressOfSlot = null; /// Optional: returns the current native entry or stub address for `slot`, or null.
	extern(C) const(char)* function(const(void)* runtime, size_t* length) @nogc nothrow lastFailure = null; /// Optional: returns the failure message from the most recent `callSlot`.
	extern(C) void function(void* runtime, JitComptimeConfig* config) @nogc nothrow configureComptime = null; /// Optional: applies comptime execution configuration before compilation or execution.
	extern(C) TrapCode function(const(void)* runtime) @nogc nothrow lastTrapCode = null; /// Optional: returns the structured `TrapCode` from the most recent `callSlot`.
}

/// Entry-point signature exported as `doir_jit_backend_v2` by dynamic JIT backend shared libraries.
alias PluginEntryPoint = extern(C) const(JitBackendPlugin)* function() @nogc nothrow;

/// Returns `plugin`'s name as a D slice, or empty if null.
///
/// Params:
///   plugin = Backend plugin descriptor.
///
/// Returns: Slice over `plugin.name`, or empty if null.
///
/// Examples:
/// ---
/// assert(pluginName(null).length == 0);
/// ---
const(char)[] pluginName(const(JitBackendPlugin)* plugin) @trusted {
	if (plugin is null || plugin.name is null) return null;
	size_t length = 0;
	while (plugin.name[length] != '\0') ++length;
	return plugin.name[0 .. length];
}

/// Checks whether `plugin` satisfies `jitBackendAbiVersion` and supplies all required vtable entries.
///
/// Params:
///   plugin = Candidate plugin descriptor.
///
/// Returns: `true` if `plugin` can be registered safely.
///
/// Examples:
/// ---
/// JitBackendPlugin empty;
/// assert(!isValidPlugin(&empty));
/// ---
bool isValidPlugin(const(JitBackendPlugin)* plugin) {
	return plugin !is null
		&& plugin.abiVersion == jitBackendAbiVersion
		&& plugin.name !is null
		&& plugin.supported !is null
		&& plugin.createRuntime !is null
		&& plugin.destroyRuntime !is null
		&& plugin.allocateSlot !is null
		&& plugin.compileSlot !is null
		&& plugin.callSlot !is null;
}


// --- Jit embedder API --------------------------------------------------------

private struct HostBox {
	Jit* jit = null;
	JitHostApi api;
}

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

/// Embeddable demand-driven waterfall JIT (`L-Embed`) driving one selected `JitBackendPlugin`.
/// Registers zero built-in backends on creation; callers register static plugins via `registerBackend` or dynamic libraries via `loadBackendPlugin`.
struct Jit {
	doir.core.evaluation.Evaluation* evaluation = null; /// Core evaluation owning the store, strings, positions, and levels.
	fp.dynarray.DynamicArray!(const(JitBackendPlugin)*) backends; /// Registered backend plugins in priority order.
	fp.dynarray.DynamicArray!(fp.io.library.Library*) loadedLibraries; /// Dynamically loaded plugin libraries closed on `free`.
	fp.dynarray.DynamicArray!SlotRecord slots; /// Compiled and lazy function slots owned by this JIT.
	const(JitBackendPlugin)* activePlugin = null; /// Selected backend plugin once initialized.
	const(char)[] preferredBackend = null; /// Optional explicit backend name selected by `selectBackend`.
	void* runtime = null; /// Opaque backend runtime created by `activePlugin.createRuntime`.
	HostBox* hostBox = null; /// Permanently stable heap box forwarding plugin callbacks back to `this`.
	const(doir.core.lowering.LoweredFunction)* compilingLowered = null; /// Lowered function currently being encoded (for `resolveSlot`).
	doir.core.regalloc.RegisterProfile activeProfile; /// Register profile requested by `activePlugin`, when `usesRegalloc` is true.
	JitComptimeConfig comptimeConfig; /// Active comptime execution settings pushed to the backend plugin.
	size_t targetIndex = 0; /// Per-target component index written by register allocation.
	doir.core.lowering.LowerMode lowerMode = doir.core.lowering.LowerMode.runtime; /// Lowering mode passed to `doir.core.lowering.lowerFunction`.
	bool usesRegalloc = false; /// True when `activePlugin.registerProfile` supplied a `RegisterProfile`.
	bool attachComponents = true; /// When false, suppresses `JitCompiled` component writes (used by transient comptime runs).
	bool lastCompilePending = false; /// True when the most recent compilation stopped because lowering returned `Lowered.pending`.
}

/// Creates a new `Jit` attached to `evaluation` with no built-in backends registered.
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

/// Strips `JitCompiled` components from compiled entities, frees retained lowered IR and backend runtime state, and closes any dynamically loaded plugin libraries.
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
			doir.core.regalloc.free(record.allocation);
			fp.dynarray.free(record.key);
		}
	}
	if (jit.runtime !is null && jit.activePlugin !is null && jit.activePlugin.destroyRuntime !is null)
		jit.activePlugin.destroyRuntime(jit.runtime);
	if (jit.hostBox !is null)
		cast(void) fp.pointer.allocator(jit.hostBox, 0);
	foreach_reverse (handle; fp.dynarray.slice(jit.loadedLibraries))
		if (handle !is null) cast(void) fp.io.library.close(handle);
	fp.dynarray.free(jit.slots);
	fp.dynarray.free(jit.backends);
	fp.dynarray.free(jit.loadedLibraries);
	jit = Jit.init;
}

/// Registers a statically or dynamically obtained `JitBackendPlugin` with `jit`.
/// Ignores duplicate registrations with the same backend name; fails if `plugin` has an invalid ABI version or missing callbacks.
///
/// Params:
///   jit = JIT instance.
///   plugin = Valid backend plugin vtable pointer (must outlive `jit`).
///
/// Returns: `true` if registered (or already registered), `false` if invalid or allocation refused.
///
/// Examples:
/// ---
/// Jit jit;
/// scope(exit) free(jit);
/// assert(!registerBackend(jit, null));
/// ---
bool registerBackend(ref Jit jit, const(JitBackendPlugin)* plugin) {
	if (!isValidPlugin(plugin)) return false;
	const candidateName = pluginName(plugin);
	foreach (existing; fp.dynarray.slice(jit.backends))
		if (pluginName(existing) == candidateName) return true;
	if (!fp.dynarray.pushBack(jit.backends, plugin)) {
		if (jit.evaluation !is null) jit.evaluation.refused = true;
		return false;
	}
	return true;
}

/// Dynamically loads a shared-library JIT backend plugin from `path`, resolves `doir_jit_backend_v2`, validates its ABI, and registers it with `jit`.
///
/// Params:
///   jit = JIT instance that takes ownership of the loaded library handle until `free`.
///   path = Filesystem path or library name passed to `fp.io.library.loadShared`.
///
/// Returns: `true` on success, `false` if dynamic loading is unsupported, symbol lookup fails, or ABI validation fails.
///
/// Examples:
/// ---
/// Jit jit;
/// scope(exit) free(jit);
/// assert(!loadBackendPlugin(jit, "doir_definitely_missing_plugin.so"));
/// ---
bool loadBackendPlugin(ref Jit jit, scope const(char)[] path) @trusted {
	static if (!fp.io.library.dynamicLoadingSupported) {
		return false;
	} else {
		auto handle = fp.io.library.loadShared(path);
		if (handle is null) return false;
		auto entrySymbol = cast(PluginEntryPoint) fp.io.library.lookup(jitBackendExportSymbol, handle);
		if (entrySymbol is null) {
			cast(void) fp.io.library.close(handle);
			return false;
		}
		const plugin = entrySymbol();
		if (!isValidPlugin(plugin) || !fp.dynarray.pushBack(jit.loadedLibraries, handle)) {
			cast(void) fp.io.library.close(handle);
			if (jit.evaluation !is null && isValidPlugin(plugin)) jit.evaluation.refused = true;
			return false;
		}
		if (!registerBackend(jit, plugin)) {
			immutable last = fp.dynarray.size(jit.loadedLibraries);
			cast(void) fp.dynarray.resize(jit.loadedLibraries, last - 1);
			cast(void) fp.io.library.close(handle);
			return false;
		}
		return true;
	}
}

/// Pins `jit` to use the registered backend plugin named `name` when initializing its runtime.
/// Must be called before the first compilation.
///
/// Params:
///   jit = JIT instance.
///   name = Backend plugin name (e.g. `"x64"`, `"mizu"`, `"doir-fallback"`).
///
/// Returns: `true` if `jit` has not initialized a runtime yet, `false` if a runtime is already active.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(selectBackend(jit, "mizu"));
/// ---
bool selectBackend(ref Jit jit, const(char)[] name) {
	if (jit.runtime !is null) return false;
	jit.preferredBackend = name;
	return true;
}

/// Returns the active backend plugin's name once initialized, or empty before initialization.
///
/// Params:
///   jit = JIT instance.
///
/// Returns: Active plugin name, or empty slice.
///
/// Examples:
/// ---
/// Jit jit;
/// assert(activeBackendName(jit).length == 0);
/// ---
const(char)[] activeBackendName(ref const Jit jit) {
	return pluginName(jit.activePlugin);
}

/// Returns the failure or assertion message recorded by the active backend plugin during the most recent `call`, or empty if none.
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
const(char)[] lastFailure(ref const Jit jit) @trusted {
	if (jit.activePlugin is null || jit.activePlugin.lastFailure is null || jit.runtime is null) return null;
	size_t length;
	length = 0;
	const raw = jit.activePlugin.lastFailure(jit.runtime, &length);
	return (raw !is null && length > 0) ? raw[0 .. length] : null;
}

/// Applies comptime execution configuration (`deadlineNs`, checked memory, OS table, and statement hooks) to `jit` and its active plugin runtime.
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
	if (jit.runtime !is null && jit.activePlugin !is null && jit.activePlugin.configureComptime !is null)
		jit.activePlugin.configureComptime(jit.runtime, &jit.comptimeConfig);
}

/// Returns the structured `TrapCode` recorded by the active backend plugin during the most recent `call`, or `TrapCode.none`.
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
	if (jit.activePlugin is null || jit.activePlugin.lastTrapCode is null || jit.runtime is null) return TrapCode.none;
	return jit.activePlugin.lastTrapCode(jit.runtime);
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
/// Returns: `true` if every defined function compiled cleanly, `false` on error or missing backend plugin.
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
/// assert(!compileAll(jit));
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
	return jit.activePlugin.callSlot(jit.runtime, jit.slots[resolved].slot, null, null, 0, doir.core.regalloc.RegisterClass.general, &result);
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
	return jit.activePlugin.callSlot(jit.runtime, jit.slots[slot].slot, arguments.ptr, argumentClasses.ptr, arguments.length, returnClass, &result);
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
	if (jit.activePlugin !is null && jit.activePlugin.addressOfSlot !is null && jit.runtime !is null)
		return jit.activePlugin.addressOfSlot(jit.runtime, jit.slots[index].slot);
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
	return jit.activePlugin.callSlot(jit.runtime, jit.slots[resolved].slot, arguments.ptr, argClasses.ptr, arguments.length, returnClass, &result);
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

/// Asserts structural invariants of `jit`: every registered plugin satisfies `isValidPlugin`, and every attached `JitCompiled` component matches its slot record.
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
	foreach (plugin; fp.dynarray.slice(jit.backends))
		assert(isValidPlugin(plugin), "every registered JIT plugin satisfies the vtable ABI");
	if (jit.runtime !is null) {
		assert(jit.activePlugin !is null, "active runtime has an active plugin");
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

private extern(C) bool hostCompileLazy(void* rawBox, size_t slot) @trusted {
	auto box = cast(HostBox*) rawBox;
	if (box is null || box.jit is null) return false;
	return compileSlotNow(*box.jit, slot);
}

private extern(C) void* hostCompileLazyNative(void* rawBox, size_t slot) @trusted {
	auto box = cast(HostBox*) rawBox;
	if (box is null || box.jit is null) return null;
	if (!compileSlotNow(*box.jit, slot)) return null;
	auto jit = box.jit;
	if (slot >= fp.dynarray.size(jit.slots)) return null;
	return jit.slots[slot].entry;
}

private extern(C) size_t hostResolveSlot(void* rawBox, ecrs.registry.EntityId callSite) @trusted {
	auto box = cast(HostBox*) rawBox;
	if (box is null || box.jit is null || box.jit.compilingLowered is null) return fp.pointer.notFound;
	auto jit = box.jit;
	const lowered = jit.compilingLowered;
	foreach (ref callee; fp.dynarray.slice(lowered.callees)) {
		if (callee.callSite != callSite) continue;
		const keys = callee.keyCount == 0 ? null : fp.dynarray.slice(lowered.calleeKeys)[callee.keyStart .. callee.keyStart + callee.keyCount];
		return getOrCreateSlot(*jit, callee.routine, keys, false, true);
	}
	return fp.pointer.notFound;
}

private bool ensureRuntime(ref Jit jit) @trusted {
	if (jit.evaluation is null || jit.evaluation.store is null) return false;
	if (jit.runtime !is null) {
		refreshHostBox(jit);
		return true;
	}
	const(JitBackendPlugin)* chosen = pickBackend(jit);
	if (chosen is null) {
		cast(void) doir.core.evaluation.report(*jit.evaluation, jit.evaluation.program, diagnose.Kind.error, "L-Backend: no compatible JIT backend plugin is registered", "register a supported JitBackendPlugin (such as x64, mizu, or a fallback plugin) before compiling");
		return false;
	}
	auto box = cast(HostBox*) fp.pointer.allocator(null, HostBox.sizeof);
	if (box is null) {
		jit.evaluation.refused = true;
		return false;
	}
	*box = HostBox.init;
	box.jit = &jit;
	box.api = JitHostApi(box, ecrs.registry.registryHandle(), &hostCompileLazy, &hostCompileLazyNative, &hostResolveSlot);
	void* runtime = chosen.createRuntime(&box.api);
	if (runtime is null) {
		cast(void) fp.pointer.allocator(box, 0);
		jit.evaluation.refused = true;
		return false;
	}
	jit.activePlugin = chosen;
	jit.hostBox = box;
	jit.runtime = runtime;
	if (chosen.configureComptime !is null)
		chosen.configureComptime(runtime, &jit.comptimeConfig);
	jit.usesRegalloc = chosen.registerProfile !is null && chosen.registerProfile(jit.targetIndex, &jit.activeProfile);
	return true;
}

private const(JitBackendPlugin)* pickBackend(ref const Jit jit) {
	if (jit.preferredBackend.length != 0) {
		foreach (plugin; fp.dynarray.slice(jit.backends))
			if (pluginName(plugin) == jit.preferredBackend && plugin.supported()) return plugin;
		return null;
	}
	foreach (plugin; fp.dynarray.slice(jit.backends))
		if (plugin.supported()) return plugin;
	return null;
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
	immutable backendSlot = jit.activePlugin.allocateSlot(jit.runtime);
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
	if (createStub && jit.activePlugin.createLazyStub !is null)
		record.entry = jit.activePlugin.createLazyStub(jit.runtime, backendSlot);
	if (!fp.dynarray.pushBack(jit.slots, record)) {
		fp.dynarray.free(record.key);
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
	immutable savedCreateHook = evaluation.createHook;
	doir.core.evaluation.WriteLog* savedWrites = null;
	if (jit.lowerMode == doir.core.lowering.LowerMode.comptime) {
		evaluation.createHook = null;
		std.algorithm.mutation.swap(savedWrites, evaluation.writes);
	}
	scope(exit) {
		if (jit.lowerMode == doir.core.lowering.LowerMode.comptime) {
			evaluation.createHook = savedCreateHook;
			std.algorithm.mutation.swap(savedWrites, evaluation.writes);
		}
	}
	immutable loweredOutcome = isProgramRoot
		? doir.core.lowering.lowerProgram(*evaluation, routine, lowered)
		: doir.core.lowering.lowerFunction(*evaluation, routine, keySlice, lowered, ecrs.registry.invalidEntity, null, jit.lowerMode);
	if (loweredOutcome != doir.core.lowering.Lowered.done) {
		jit.lastCompilePending = loweredOutcome == doir.core.lowering.Lowered.pending;
		return false;
	}
	return !jit.usesRegalloc || doir.core.regalloc.allocate(*evaluation, lowered, jit.activeProfile, allocation);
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
	if (!jit.activePlugin.compileSlot(jit.runtime, backendSlot, jit.evaluation, &lowered, jit.usesRegalloc ? &allocation : null, jit.usesRegalloc ? &jit.activeProfile : null, &compiledSlot))
		return false;

	// Re-fetch slot record by index because `resolveSlot` may have grown `jit.slots` while compiling.
	auto record = &jit.slots[recordIndex];
	record.compiled = true;
	record.entry = compiledSlot.entry;
	record.codeSize = compiledSlot.codeSize;
	if (!jit.evaluation.disableLoweringProvenance) {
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

private ecrs.registry.EntityId findTopLevelFunction(ref const Jit jit, const(char)[] name) {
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
			if ((doir.core.types.flagsAt(evaluation, paramType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
				continue;
			if (runtimeIndex < argCount && doir.core.regalloc.numberOf(evaluation, paramType).float_)
				argClasses[runtimeIndex] = doir.core.regalloc.RegisterClass.floating;
			++runtimeIndex;
		}
	}
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType)) {
		if (doir.core.regalloc.numberOf(evaluation, returned.type).float_)
			returnClass = doir.core.regalloc.RegisterClass.floating;
	}
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.semantics;

	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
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
		JitHostApi host;
		size_t slotsAllocated;
		size_t compiledCount;
		size_t lazyCalleeSlot;
		bool[8] isCompiled;
	}

	private extern(C) bool mockSupported() { return true; }

	private extern(C) void* mockCreateRuntime(JitHostApi* host) @trusted {
		auto state = cast(MockRuntime*) fp.pointer.allocator(null, MockRuntime.sizeof);
		if (state is null) return null;
		*state = MockRuntime.init;
		state.host = *host;
		state.lazyCalleeSlot = fp.pointer.notFound;
		return state;
	}

	private extern(C) void mockDestroyRuntime(void* raw) @trusted {
		if (raw !is null) cast(void) fp.pointer.allocator(raw, 0);
	}

	private extern(C) size_t mockAllocateSlot(void* raw) @trusted {
		auto state = cast(MockRuntime*) raw;
		return state.slotsAllocated++;
	}

	private extern(C) void* mockCreateLazyStub(void*, size_t slot) @trusted {
		return cast(void*) (0x1000 + slot);
	}

	private extern(C) bool mockCompileSlot(void* raw, size_t slot, doir.core.evaluation.Evaluation*, const(doir.core.lowering.LoweredFunction)* lowered, const(doir.core.regalloc.AllocationResult)*, const(doir.core.regalloc.RegisterProfile)*, JitCompiledSlot* output) @trusted {
		auto state = cast(MockRuntime*) raw;
		foreach (ref callee; fp.dynarray.slice(lowered.callees))
			state.lazyCalleeSlot = state.host.resolveSlot(state.host.hostContext, callee.callSite);
		state.isCompiled[slot] = true;
		++state.compiledCount;
		output.entry = cast(void*) (0x2000 + slot);
		output.codeSize = 42;
		output.isNativeEntry = true;
		return true;
	}

	private extern(C) bool mockCallSlot(void* raw, size_t slot, const(ulong)* arguments, const(doir.core.regalloc.RegisterClass)*, size_t argumentCount, doir.core.regalloc.RegisterClass, ulong* result) @trusted {
		auto state = cast(MockRuntime*) raw;
		if (!state.isCompiled[slot] && !state.host.compileLazy(state.host.hostContext, slot)) return false;
		if (state.lazyCalleeSlot != fp.pointer.notFound && !state.isCompiled[state.lazyCalleeSlot])
			if (!state.host.compileLazy(state.host.hostContext, state.lazyCalleeSlot)) return false;
		*result = argumentCount >= 1 ? arguments[0] + 100 : 100;
		return true;
	}

	private static immutable JitBackendPlugin mockPlugin = JitBackendPlugin(
		jitBackendAbiVersion,
		"mock",
		&mockSupported,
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

@system unittest { // core ships zero builtin backends, while plugins wire JitCompiled, lazy compilation, and provenance release
	Fixture fixture;
	openFixture(fixture, "callee : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\n"
		~ "caller : (x: std.u64) -> std.u64 = {\n\ty : std.u64 = callee(x)\n\t_ : _ = std.return(y)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable calleeEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	immutable callerEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];

	// With zero plugins registered, compilation fails cleanly with L-Backend diagnostic.
	auto bareJit = create(fixture.evaluation);
	scope(exit) free(bareJit);
	assert(!compileNamed(bareJit, "caller"), "core refuses to compile without a registered backend plugin");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) > 0, "reports L-Backend diagnostic");

	// Registering a plugin compiles caller, installs a lazy stub on callee, and upgrades callee on first call.
	auto jit = create(fixture.evaluation);
	assert(registerBackend(jit, &mockPlugin), "registers mock backend plugin");
	assert(compileNamed(jit, "caller"), "compiles caller via plugin");
	assert(activeBackendName(jit) == "mock", "selected mock plugin");
	validateInvariants(jit);

	const callerInfo = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, callerEntity);
	const calleeLazy = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, calleeEntity);
	assert(callerInfo !is null, "caller carries JitCompiled component");
	assert(!callerInfo.lazyStub, "caller is compiled eagerly");
	assert(callerInfo.backendName == "mock", "JitCompiled records plugin name");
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
	assert(registerBackend(jit, &mockPlugin), "registers mock backend plugin");
	assert(compileNamed(jit, "id"), "compiles id with provenance disabled");
	const info = ecrs.context.findComponent!(doir.core.components.lowering.JitCompiled)(fixture.store, idEntity);
	assert(info !is null, "id carries JitCompiled");
	assert(info.lowered == ecrs.registry.invalidEntity, "detached lowered IR released immediately when provenance is disabled");
	validateInvariants(jit);
}
