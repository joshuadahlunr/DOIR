/// Full-compiler comptime bridge (`roadmap.md` Phase 10, `C-Interpret`, `H-Hook`, `H-Det`).
/// Delegates comptime evaluation to `doir.core.comptime.ComptimeRunner` with both `doir.core.backends.x64` (native JIT default on x86-64) and `doir.core.backends.mizu` (portable fallback and differential twin selected via `--comptime-host=mizu`).
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024 - 1) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ---
module doir.comptime;

static import doir.core.backends.mizu;
static import doir.core.backends.x64;
static import doir.core.components.semantics;
static import doir.core.comptime;
static import doir.core.evaluation;
static import doir.core.host;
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
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(evaluate(host, evaluation, call, call, null, result) == doir.core.host.HookResult.pending);
/// ---
doir.core.host.HookResult evaluate(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result, FailurePolicy policy = FailurePolicy.softenToPending) {
	doir.core.comptime.ComptimeRunner runner;
	scope(exit) doir.core.comptime.free(runner);
	if (!doir.core.comptime.registerBackend(runner, doir.core.backends.x64.x64BackendPlugin())
		|| !doir.core.comptime.registerBackend(runner, doir.core.backends.mizu.mizuBackendPlugin())) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	runner.timeout = host.timeout;
	runner.programBytes = host.programBytes;
	runner.nesting = host.nesting;
	runner.runs = host.runs;
	runner.host = host.host;
	immutable outcome = doir.core.comptime.evaluate(runner, evaluation, call, routine, values, result, policy);
	host.nesting = runner.nesting;
	host.runs = runner.runs;
	return outcome;
}
