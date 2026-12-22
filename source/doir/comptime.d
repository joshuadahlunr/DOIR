/// Full-compiler comptime bridge (`roadmap.md` Phase 10 & Phase 12, `C-Interpret`, `H-Hook`, `H-Det`).
/// Delegates comptime evaluation to `doir.core.comptime.ComptimeRunner` with tiered `ComptimeHost.auto_` execution: cold/one-shot calls start on baked-in portable Mizu (`45 µs/fn`) with zero native-backend bootstrap, promoting hot routines (`>= autoPromoteCalls` invocations or `>= autoPromoteNs` execution time) and explicit `--comptime-host=jit` / `compiler.jit_backend(level)` overrides to native x86-64 JIT.
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024 - 1) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ---
module doir.comptime;

static import bc.thread;
static import doir.core.components.semantics;
static import doir.core.comptime;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.jit_native;
static import doir.module_cache;
static import ecrs.registry;
static import fp.dynarray;

@nogc nothrow:


// --- public types and re-exports ---------------------------------------------

/// Backend selector for comptime execution (`--comptime-host=jit|mizu|auto`, `H-Det`).
public alias ComptimeHost = doir.core.comptime.ComptimeHost;

/// How `evaluate` handles compile-time lowering or backend compilation failures.
public alias FailurePolicy = doir.core.comptime.FailurePolicy;

/// Maximum nested comptime evaluations compiled inside one another before staying pending.
enum size_t maxNesting = doir.core.comptime.maxNesting;

/// Maximum comptime specialization bindings forwarded to one comptime function call.
enum size_t maxComptimeSpecKeys = doir.core.comptime.maxComptimeSpecKeys;

/// Hint reported when a comptime evaluation exceeds its wall-clock deadline (`IL-Steps`).
enum timeoutHint = doir.core.comptime.timeoutHint;

/// Tier-0 Mizu invocation count at which `ComptimeHost.auto_` promotes a routine to native x86-64 JIT.
enum uint autoPromoteCalls = 16;

/// Accumulated Tier-0 Mizu execution time (150 ms) at which `ComptimeHost.auto_` promotes a routine to native x86-64 JIT.
enum ulong autoPromoteNs = 150_000_000UL;

/// Per-routine tiering heat counters tracked under `ComptimeHost.auto_` (`H-Det`).
struct TierHeat {
	ulong execNs = 0; /// Accumulated Tier-0 Mizu wall-clock execution time in nanoseconds.
	ecrs.registry.EntityId routine = ecrs.registry.invalidEntity; /// Comptime routine tracked.
	uint calls = 0; /// Completed Tier-0 Mizu invocations.
	bool promoted = false; /// True once promoted to Tier-1 native x86-64 JIT.
}

/// The comptime host's settings and counts for one build.
struct Host {
	double timeout = 0; /// Seconds one evaluation may run, or `0` to guess them from `programBytes` (`guessTimeout`).
	size_t programBytes; /// The size of the program's source, which the guess grows with.
	size_t nesting; /// How many evaluations are being compiled inside one another now.
	size_t runs; /// How many evaluations ran on the comptime host.
	size_t promotedRuns; /// How many evaluations ran on Tier-1 native x86-64 JIT.
	ComptimeHost host = ComptimeHost.auto_; /// Preferred comptime execution backend (`auto_`, `jit`, or `mizu`).
	const(char)[] preludeDir = null; /// Borrowed directory holding `reference/backends.comptime_x64.doir`.
	doir.module_cache.ModuleCache* moduleCache = null; /// Optional on-disk `.bin.doir` cache for `_backends/` warm hits.
	ecrs.registry.EntityId jitBackendRoot = ecrs.registry.invalidEntity; /// Optional `compiler.jit_backend(level)` override root from `doir.tower`.
	ecrs.registry.EntityId defaultNativeTarget = ecrs.registry.invalidEntity; /// Lazily cached `x64_comptime_jit` target root in this build's evaluation.
	doir.core.comptime.ComptimeRunner runner; /// Persistent Tier-0 Mizu runner caching compiled slots across calls in one build revision; owned.
	doir.core.comptime.ComptimeRunner nativeRunner; /// Persistent Tier-1 native x86-64 runner initialized lazily on promotion or explicit `jit`; owned.
	doir.core.jit_native.NativeJitContext nativeCtx; /// Stable context pointer referenced by `nativeRunner.nativeContext` while cached slots live.
	fp.dynarray.DynamicArray!TierHeat heat; /// Per-routine Tier-0 heat counters for `ComptimeHost.auto_` promotion; owned.
	ulong cachedRevision = ulong.max; /// Query engine revision the cached JIT slots belong to.
}


// --- public API --------------------------------------------------------------

// wrapper: re-exports DOIRcore's default comptime timeout curve for full-compiler callers
/// The seconds one comptime evaluation may run in a program of `programBytes` bytes: five, and one more per whole 64 KiB (`IL-Steps`).
///
/// Params:
///   programBytes = The size of the program's source.
///
/// Returns: The time limit in seconds.
///
/// Examples:
/// ---
/// assert(guessTimeout(128 * 1024) == 7.0);
/// ---
double guessTimeout(size_t programBytes) {
	return doir.core.comptime.guessTimeout(programBytes);
}

// wrapper: re-exports DOIRcore's --comptime-host parser for CLI callers
/// Parses a `--comptime-host` option value (`"auto"`, `"jit"`, or `"mizu"`) into `output`.
///
/// Params:
///   text = Option value slice.
///   output = Receives the parsed `ComptimeHost` on success.
///
/// Returns: `true` if `text` is recognized, `false` otherwise.
///
/// Examples:
/// ---
/// ComptimeHost selected = ComptimeHost.auto_;
/// assert(parseComptimeHost("jit", selected));
/// assert(selected == ComptimeHost.jit);
/// ---
bool parseComptimeHost(const(char)[] text, ref ComptimeHost output) {
	return doir.core.comptime.parseComptimeHost(text, output);
}

/// Releases cached compiled JIT slots held by `host` while preserving its configuration settings (used on incremental source edits).
///
/// Params:
///   host = The comptime host whose cached JIT slots to drop.
///
/// Examples:
/// ---
/// Host host;
/// host.timeout = 3.0;
/// invalidate(host);
/// assert(host.timeout == 3.0);
/// ---
void invalidate(ref Host host) {
	doir.core.comptime.free(host.runner);
	doir.core.comptime.free(host.nativeRunner);
	fp.dynarray.clear(host.heat);
	host.nativeCtx = doir.core.jit_native.NativeJitContext.init;
}

/// Frees every cached JIT slot and runtime owned by `host`, resetting it to `Host.init`.
///
/// Params:
///   host = The comptime host to release.
///
/// Examples:
/// ---
/// Host host;
/// free(host);
/// assert(host.runs == 0);
/// ---
void free(ref Host host) {
	doir.core.comptime.free(host.runner);
	doir.core.comptime.free(host.nativeRunner);
	fp.dynarray.free(host.heat);
	host = Host.init;
}

/// Runs `routine` on `values` at `call` through `doir.core.comptime` using tiered `auto` (Mizu tier-0 promoting hot routines to native `x64`), forced `jit`, or `mizu`.
///
/// Params:
///   host = The build's comptime host settings and counters.
///   evaluation = The build's evaluation.
///   call = The declaration holding the call (or program root for `write_object`).
///   routine = The function to run, which must carry a body.
///   values = Its explicit argument comptime values.
///   result = Where its returned comptime value goes.
///   policy = Whether compile-time unsupported constructs soften to `pending` or report as errors.
///
/// Returns: `HookResult.done`, `HookResult.pending`, or `HookResult.failed`.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Host host;
/// scope(exit) free(host);
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(evaluate(host, evaluation, call, call, null, result) == doir.core.host.HookResult.pending);
/// ---
doir.core.host.HookResult evaluate(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result, FailurePolicy policy = FailurePolicy.softenToPending) {
	ecrs.registry.EntityId selectedTarget = ecrs.registry.invalidEntity;
	immutable useNative = selectNativeTarget(host, evaluation, routine, selectedTarget);
	if (useNative) {
		immutable beforeDiags = fp.dynarray.size(evaluation.diagnostics);
		immutable savedPendingAt = evaluation.pendingAt;
		immutable savedPendingReason = evaluation.pendingReason;
		immutable outcome = evaluateNative(host, evaluation, call, routine, values, selectedTarget, result, policy);
		if (outcome == doir.core.host.HookResult.done || evaluation.refused || fp.dynarray.size(evaluation.diagnostics) != beforeDiags)
			return outcome;
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedPendingReason;
	}
	return evaluateMizu(host, evaluation, call, routine, values, result, policy);
}


// --- helpers -----------------------------------------------------------------

private TierHeat* findHeat(ref Host host, ecrs.registry.EntityId routine) {
	foreach (ref item; fp.dynarray.slice(host.heat))
		if (item.routine == routine) return &item;
	return null;
}

private void recordHeat(ref Host host, ecrs.registry.EntityId routine, ulong elapsedNs) {
	if (host.host != ComptimeHost.auto_ || host.jitBackendRoot != ecrs.registry.invalidEntity) return;
	auto item = findHeat(host, routine);
	if (item is null) {
		if (!fp.dynarray.pushBack(host.heat, TierHeat(elapsedNs, routine, 1, false))) return;
		item = fp.dynarray.back(host.heat);
	} else {
		++item.calls;
		item.execNs += elapsedNs;
	}
	if (item.calls >= autoPromoteCalls || item.execNs >= autoPromoteNs) {
		version(DoirPhaseProfile) {
			if (!item.promoted) {
				static import fp.io;
				cast(void) fp.io.print(fp.io.Console.error, "[PROF] comptime promote routine=", routine, " calls=", item.calls, " execMs=", item.execNs / 1_000_000, "\n");
			}
		}
		item.promoted = true;
	}
}

private bool selectNativeTarget(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, ref ecrs.registry.EntityId selectedTarget) {
	if (host.host == ComptimeHost.mizu || !doir.core.jit_native.supported) return false;
	if (evaluation.targetPointerBits != 0 && evaluation.targetPointerBits != size_t.sizeof * 8) return false;
	if (host.jitBackendRoot != ecrs.registry.invalidEntity) {
		if (doir.core.jit_native.isMizuTarget(evaluation, host.jitBackendRoot)) return false;
		selectedTarget = host.jitBackendRoot;
		return true;
	}
	if (host.host == ComptimeHost.auto_) {
		const item = findHeat(host, routine);
		if (item is null || !item.promoted) return false;
	}
	auto diskCache = doir.module_cache.backendDiskCache(host.moduleCache);
	if (!doir.core.jit_native.ensureDefaultComptimeTarget(evaluation, host.preludeDir, host.moduleCache !is null ? &diskCache : null, host.defaultNativeTarget))
		return false;
	selectedTarget = host.defaultNativeTarget;
	return true;
}

private doir.core.host.HookResult evaluateNative(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ecrs.registry.EntityId selectedTarget, ref doir.core.components.semantics.Comptime result, FailurePolicy policy) {
	if (host.nesting == 0 && (host.nativeCtx.evaluation !is &evaluation || host.nativeCtx.targetRoot != selectedTarget)) {
		doir.core.comptime.free(host.nativeRunner);
		host.nativeCtx = doir.core.jit_native.NativeJitContext(&evaluation, selectedTarget);
	}
	host.nativeRunner.timeout = host.timeout;
	host.nativeRunner.programBytes = host.programBytes;
	host.nativeRunner.nesting = host.nesting;
	host.nativeRunner.runs = host.runs;
	host.nativeRunner.host = ComptimeHost.jit;
	host.nativeRunner.nativeEngine = doir.core.jit_native.nativeEngine();
	host.nativeRunner.nativeContext = &host.nativeCtx;
	++host.nesting;
	scope(exit) --host.nesting;
	immutable outcome = doir.core.comptime.evaluate(host.nativeRunner, evaluation, call, routine, values, result, policy);
	host.runs = host.nativeRunner.runs;
	if (outcome == doir.core.host.HookResult.done) ++host.promotedRuns;
	return outcome;
}

private doir.core.host.HookResult evaluateMizu(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result, FailurePolicy policy) {
	host.runner.timeout = host.timeout;
	host.runner.programBytes = host.programBytes;
	host.runner.nesting = host.nesting;
	host.runner.runs = host.runs;
	host.runner.host = ComptimeHost.mizu;
	host.runner.nativeEngine = null;
	host.runner.nativeContext = null;
	++host.nesting;
	scope(exit) --host.nesting;
	immutable startNs = bc.thread.monotonicNanoseconds();
	immutable outcome = doir.core.comptime.evaluate(host.runner, evaluation, call, routine, values, result, policy);
	immutable elapsedNs = bc.thread.monotonicNanoseconds() - startNs;
	host.runs = host.runner.runs;
	if (outcome == doir.core.host.HookResult.done) recordHeat(host, routine, elapsedNs);
	return outcome;
}


// --- tests -------------------------------------------------------------------

@system unittest { // Tiered ComptimeHost.auto_ starts on Mizu and promotes hot routines after autoPromoteCalls
	Host host;
	scope(exit) free(host);
	immutable routine = ecrs.registry.EntityId(42);
	foreach (_; 0 .. autoPromoteCalls - 1) {
		recordHeat(host, routine, 100);
		assert(!findHeat(host, routine).promoted, "routine stays on Tier-0 Mizu below threshold");
	}
	recordHeat(host, routine, 100);
	assert(findHeat(host, routine).promoted, "routine promotes at autoPromoteCalls");
	invalidate(host);
	assert(findHeat(host, routine) is null, "invalidate clears tiering heat");

	immutable slowRoutine = ecrs.registry.EntityId(99);
	recordHeat(host, slowRoutine, autoPromoteNs);
	assert(findHeat(host, slowRoutine).promoted, "long-running routine promotes at autoPromoteNs");
}
