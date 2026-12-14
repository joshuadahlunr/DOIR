/// Full-compiler comptime bridge (`roadmap.md` Phase 10 & Phase 12, `C-Interpret`, `H-Hook`, `H-Det`).
/// Delegates comptime evaluation to `doir.core.comptime.ComptimeRunner`, attaching `doir.jit_native` (full-path DOIR-backend native x86-64 JIT driven by `reference/backends.comptime_x64.doir` or `compiler.jit_backend(level)`) on x86-64 Posix hosts and falling back to baked-in portable Mizu (`--comptime-host=mizu` or `compiler.jit_backend(mizu)`).
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024 - 1) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ---
module doir.comptime;

static import doir.core.components.semantics;
static import doir.core.comptime;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.jit_native;
static import doir.module_cache;
static import ecrs.registry;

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

/// The comptime host's settings and counts for one build.
struct Host {
	double timeout = 0; /// Seconds one evaluation may run, or `0` to guess them from `programBytes` (`guessTimeout`).
	size_t programBytes; /// The size of the program's source, which the guess grows with.
	size_t nesting; /// How many evaluations are being compiled inside one another now.
	size_t runs; /// How many evaluations ran on the comptime host.
	ComptimeHost host = ComptimeHost.auto_; /// Preferred comptime execution backend (`auto_`, `jit`, or `mizu`).
	const(char)[] preludeDir = null; /// Borrowed directory holding `reference/backends.comptime_x64.doir`.
	doir.module_cache.ModuleCache* moduleCache = null; /// Optional on-disk `.bin.doir` cache for `_backends/` warm hits.
	ecrs.registry.EntityId jitBackendRoot = ecrs.registry.invalidEntity; /// Optional `compiler.jit_backend(level)` override root from `doir.tower`.
	ecrs.registry.EntityId defaultNativeTarget = ecrs.registry.invalidEntity; /// Lazily cached `x64_comptime_jit` target root in this build's evaluation.
	doir.core.comptime.ComptimeRunner runner; /// Persistent comptime runner caching compiled JIT slots across calls in one build revision; owned.
	doir.core.jit_native.NativeJitContext nativeCtx; /// Stable context pointer referenced by `runner.nativeContext` while cached slots live.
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
	host = Host.init;
}

/// Runs `routine` on `values` at `call` through `doir.core.comptime` using the build's selected comptime host (`x64` JIT by default on x86-64, or `mizu` via `--comptime-host=mizu`).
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
	host.runner.timeout = host.timeout;
	host.runner.programBytes = host.programBytes;
	if (host.runner.nesting == 0) {
		host.runner.nesting = host.nesting;
		host.runner.runs = host.runs;
	}
	host.runner.host = host.host;

	ecrs.registry.EntityId selectedTarget = ecrs.registry.invalidEntity;
	bool useNative = false;
	auto diskCache = doir.module_cache.backendDiskCache(host.moduleCache);
	if (host.host != ComptimeHost.mizu) {
		if (host.jitBackendRoot != ecrs.registry.invalidEntity) {
			if (doir.core.jit_native.isMizuTarget(evaluation, host.jitBackendRoot)) {
				host.runner.host = ComptimeHost.mizu;
			} else if (doir.core.jit_native.supported) {
				selectedTarget = host.jitBackendRoot;
				useNative = true;
			}
		} else if (doir.core.jit_native.supported
			&& doir.core.jit_native.ensureDefaultComptimeTarget(evaluation, host.preludeDir, host.moduleCache !is null ? &diskCache : null, host.defaultNativeTarget)) {
			selectedTarget = host.defaultNativeTarget;
			useNative = true;
		}
	}
	if (useNative) {
		if (host.runner.nesting == 0 && (host.nativeCtx.evaluation !is &evaluation || host.nativeCtx.targetRoot != selectedTarget)) {
			doir.core.comptime.free(host.runner);
			host.runner.timeout = host.timeout;
			host.runner.programBytes = host.programBytes;
			host.runner.nesting = host.nesting;
			host.runner.runs = host.runs;
			host.runner.host = host.host;
			host.nativeCtx = doir.core.jit_native.NativeJitContext(&evaluation, selectedTarget);
		}
		host.runner.nativeEngine = doir.core.jit_native.nativeEngine();
		host.runner.nativeContext = &host.nativeCtx;
	} else {
		host.runner.nativeEngine = null;
		host.runner.nativeContext = null;
	}
	immutable outcome = doir.core.comptime.evaluate(host.runner, evaluation, call, routine, values, result, policy);
	host.nesting = host.runner.nesting;
	host.runs = host.runner.runs;
	return outcome;
}
