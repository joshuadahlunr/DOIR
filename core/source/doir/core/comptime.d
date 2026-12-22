/// Unified backend-independent comptime runner (`roadmap.md` Phase 10 & Phase 12, `C-Interpret`, `H-Hook`, `H-Det`).
/// Drives `doir.core.jit.Jit` in `LowerMode.comptime` on baked-in portable Mizu by default (or an optional DOIR-backend `NativeEngine` supplied by full `DOIR` via `ComptimeRunner.nativeEngine`, with `--comptime-host=jit|mizu|auto` selection).
/// Shares one comptime execution, memory-checking, trap-reporting, and `HostServices` bridge across `bin/doir-core`, `bin/doir`, and embedders.
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ComptimeHost chosen = ComptimeHost.auto_;
/// assert(parseComptimeHost("mizu", chosen));
/// assert(chosen == ComptimeHost.mizu);
/// ---
module doir.core.comptime;

static import bc.thread;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_memory;
static import doir.core.jit;
static import doir.core.lowering;
static import doir.core.mizu_jit;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.std.os;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Selector choosing which execution engine runs comptime functions (`--comptime-host=jit|mizu|auto`, `H-Det`).
enum ComptimeHost : ubyte {
	auto_, /// Use the native DOIR-backend engine when attached, otherwise baked-in portable Mizu.
	jit, /// Pin comptime execution to the native DOIR-backend JIT engine.
	mizu, /// Pin comptime execution to the baked-in portable Mizu VM.
}

/// How `evaluate` handles compile-time lowering or backend compilation failures.
enum FailurePolicy : ubyte {
	softenToPending, /// Drop speculative compile diagnostics and return `HookResult.pending` (`C-Interpret`).
	reportErrors, /// Keep diagnostics and return `HookResult.failed` (used for `compiler_impl.write_object`).
}

/// Reusable comptime runner settings, optional native engine override, and counters for one evaluation or build.
struct ComptimeRunner {
	const(doir.core.jit.NativeEngine)* nativeEngine = null; /// Optional native DOIR-backend engine override (supplied by full `DOIR`); null uses baked-in Mizu.
	void* nativeContext = null; /// Optional opaque caller context forwarded to `nativeEngine.createRuntime`.
	doir.core.std.memory.ComptimeMemory* memoryOverride = null; /// Optional custom `ComptimeMemory` override, or null to use `evaluation.comptimeMemory`.
	doir.core.std.os.OsTable* osTableOverride = null; /// Optional custom `OsTable` override, or null to build a comptime OS table automatically.
	double timeout = 0; /// Seconds one evaluation may run, or `0` to guess from `programBytes` (`guessTimeout`).
	size_t programBytes = 0; /// Source size in bytes used by `guessTimeout` when `timeout <= 0`.
	size_t nesting = 0; /// Active nested comptime compilations in flight.
	size_t runs = 0; /// Total comptime executions completed.
	ComptimeHost host = ComptimeHost.auto_; /// Active backend preference (`auto_`, `jit`, or `mizu`).
	doir.core.jit.Jit cachedJit; /// Persistent JIT instance reused across top-level (`nesting == 0`) comptime calls; owned.
	doir.core.evaluation.Evaluation* cachedEvaluation = null; /// Evaluation `cachedJit` was created against.
	const(doir.core.jit.NativeEngine)* cachedNativeEngine = null; /// Native engine active when `cachedJit` was created.
	void* cachedNativeContext = null; /// Native context active when `cachedJit` was created.
	ComptimeHost cachedHost = ComptimeHost.auto_; /// Host mode active when `cachedJit` was created.
	bool hasCachedJit = false; /// Whether `cachedJit` is currently live and ready for reuse.
}

/// Maximum nested comptime evaluations compiled inside one another before staying pending.
enum size_t maxNesting = 8;

/// Maximum comptime specialization bindings forwarded to one comptime function call.
enum size_t maxComptimeSpecKeys = 16;

/// Hint reported when a comptime evaluation exceeds its wall-clock deadline (`IL-Steps`).
enum timeoutHint = "if it does finish, give it longer with `--comptime-timeout <seconds>`; unless given, the limit is guessed from the size of the program";


// --- public API --------------------------------------------------------------

/// Resets `runner` to its empty initial state.
///
/// Params:
///   runner = Comptime runner to release.
///
/// Examples:
/// ---
/// ComptimeRunner runner;
/// free(runner);
/// assert(runner.runs == 0);
/// ---
void free(ref ComptimeRunner runner) {
	if (runner.hasCachedJit) doir.core.jit.free(runner.cachedJit);
	runner = ComptimeRunner.init;
}

/// Computes the default wall-clock timeout in seconds for a program of `programBytes` bytes: five seconds plus one per whole 64 KiB (`IL-Steps`).
///
/// Params:
///   programBytes = Size of the program's source in bytes.
///
/// Returns: Timeout limit in seconds.
///
/// Examples:
/// ---
/// assert(guessTimeout(128 * 1024) == 7.0);
/// ---
double guessTimeout(size_t programBytes) {
	return 5.0 + cast(double) (programBytes / (64 * 1024));
}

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
/// ComptimeHost host = ComptimeHost.auto_;
/// assert(parseComptimeHost("jit", host));
/// assert(host == ComptimeHost.jit);
/// assert(!parseComptimeHost("unknown", host));
/// ---
bool parseComptimeHost(const(char)[] text, ref ComptimeHost output) {
	if (text == "auto") {
		output = ComptimeHost.auto_;
		return true;
	}
	if (text == "jit") {
		output = ComptimeHost.jit;
		return true;
	}
	if (text == "mizu") {
		output = ComptimeHost.mizu;
		return true;
	}
	return false;
}

/// Installs `runner` as `evaluation.comptimeHook` so `doir.core.folding` automatically runs non-foldable comptime functions on `runner`.
///
/// Params:
///   evaluation = Core evaluation receiving the comptime hook.
///   runner = Comptime runner that must outlive `evaluation`'s folding calls.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// ComptimeRunner runner;
/// installComptimeHook(evaluation, runner);
/// assert(evaluation.comptimeHook !is null);
/// ---
void installComptimeHook(ref doir.core.evaluation.Evaluation evaluation, ref ComptimeRunner runner) {
	evaluation.comptimeHook = &coreComptimeHook;
	evaluation.comptimeContext = &runner;
}

/// Runs `routine` on `values` at `call` through `runner`'s selected `JitBackendPlugin` in comptime mode (`C-Interpret`, `H-Hook`, `H-Det`).
/// Traps report diagnostics at `call`: `IL-Steps` (timeout), `IL-Memory` (memory/stack cap), `MEM-*` (checked comptime memory), `UB` (`N-Undefined`), `N-Overflow`, `DG-Assert`, or `OS-Comptime`.
///
/// Params:
///   runner = Comptime runner holding registered plugins and timeout settings.
///   evaluation = Active core evaluation.
///   call = Declaration holding the call (or program root for `write_object`).
///   routine = Function entity with a body to execute.
///   values = Explicit comptime argument values.
///   result = Receives the returned comptime value on `HookResult.done`.
///   policy = Whether compile-time unsupported constructs soften to `pending` or report errors.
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
/// ComptimeRunner runner;
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(evaluate(runner, evaluation, call, call, null, result) == doir.core.host.HookResult.pending);
/// ---
doir.core.host.HookResult evaluate(
	ref ComptimeRunner runner,
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId routine,
	const(doir.core.components.semantics.Comptime)[] values,
	ref doir.core.components.semantics.Comptime result,
	FailurePolicy policy = FailurePolicy.softenToPending,
) {
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, routine))
		return doir.core.host.HookResult.failed;
	immutable returnKind = returnKindOf(evaluation, call, routine);
	if (returnKind.category == ReturnCategory.unsupported)
		return pending(evaluation, call, "the comptime host hands back only void, a number of at most 64 bits, a pointer, a string, or an entity/type");
	if (runner.nesting >= maxNesting)
		return pending(evaluation, call, "comptime calls are compiled inside one another deeper than the comptime host goes");
	if (runner.host == ComptimeHost.jit && runner.nativeEngine is null)
		return pending(evaluation, call, "native JIT comptime execution was requested, but no native JIT engine is available on this host");

	CallArguments split;
	if (!splitCallArguments(evaluation, call, routine, values, split))
		return policy == FailurePolicy.reportErrors ? doir.core.host.HookResult.failed
			: pending(evaluation, call, "the comptime host could not bind this call's arguments");

	immutable savedLoweringRuntime = evaluation.loweringRuntime;
	evaluation.loweringRuntime = false;
	scope(exit) evaluation.loweringRuntime = savedLoweringRuntime;
	return executeInJit(runner, evaluation, call, routine, split, returnKind, result, policy);
}


// --- internal execution and hook bridge --------------------------------------

private enum ReturnCategory : ubyte {
	unsupported,
	void_,
	number,
	entity,
	pointer,
}

private struct ReturnKind {
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	ReturnCategory category = ReturnCategory.unsupported;
	doir.core.regalloc.RegisterClass regClass = doir.core.regalloc.RegisterClass.general;
}

private struct CallArguments {
	doir.core.lowering.KeyEntry[maxComptimeSpecKeys] specKeys;
	size_t specCount = 0;
	doir.core.components.semantics.Comptime[doir.core.lowering.maxArguments] runtimeValues;
	ulong[doir.core.lowering.maxArguments] runtimeArgs;
	doir.core.regalloc.RegisterClass[doir.core.lowering.maxArguments] argClasses;
	size_t runtimeArgCount = 0;
}

private struct HookSession {
	doir.core.evaluation.Evaluation* evaluation = null;
	doir.core.std.memory.ComptimeMemory* memory = null;
	doir.core.jit.Jit* activeJit = null;
	ecrs.registry.EntityId rootCall = ecrs.registry.invalidEntity;
	bool hookFailed = false;
	bool hookPending = false;
}

private struct ResultTypeContext {
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId resultType = ecrs.registry.invalidEntity;
}

private extern(C) doir.core.host.HookResult coreComptimeHook(
	void* rawEvaluation,
	ecrs.registry.EntityId,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId prototype,
	const(doir.core.components.semantics.Comptime)* arguments,
	size_t count,
	doir.core.components.semantics.Comptime* result,
) @trusted {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) rawEvaluation;
	if (evaluation is null || evaluation.comptimeContext is null || result is null)
		return doir.core.host.HookResult.pending;
	auto runner = cast(ComptimeRunner*) evaluation.comptimeContext;
	const given = arguments is null ? null : arguments[0 .. count];
	return evaluate(*runner, *evaluation, call, prototype, given, *result);
}

private doir.core.jit.Jit* prepareCachedJit(ref ComptimeRunner runner, ref doir.core.evaluation.Evaluation evaluation) @trusted {
	if (runner.hasCachedJit
		&& runner.cachedEvaluation is &evaluation
		&& runner.cachedHost == runner.host
		&& runner.cachedNativeEngine is runner.nativeEngine
		&& runner.cachedNativeContext is runner.nativeContext)
		return &runner.cachedJit;
	if (runner.hasCachedJit) doir.core.jit.free(runner.cachedJit);
	runner.cachedJit = doir.core.jit.create(evaluation);
	runner.cachedJit.attachComponents = false;
	if (runner.host != ComptimeHost.mizu && runner.nativeEngine !is null)
		cast(void) doir.core.jit.setNativeEngine(runner.cachedJit, runner.nativeEngine, runner.nativeContext);
	runner.cachedEvaluation = &evaluation;
	runner.cachedHost = runner.host;
	runner.cachedNativeEngine = runner.nativeEngine;
	runner.cachedNativeContext = runner.nativeContext;
	runner.hasCachedJit = true;
	return &runner.cachedJit;
}

private doir.core.host.HookResult executeInJit(
	ref ComptimeRunner runner,
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId routine,
	ref const CallArguments split,
	ReturnKind returnKind,
	ref doir.core.components.semantics.Comptime result,
	FailurePolicy policy,
) {
	auto activeMemory = runner.memoryOverride !is null ? runner.memoryOverride
		: (evaluation.activeComptimeMemory !is null ? evaluation.activeComptimeMemory : &evaluation.comptimeMemory);
	doir.core.std.memory.ComptimeMemory* savedActiveMem;
	savedActiveMem = evaluation.activeComptimeMemory;
	evaluation.activeComptimeMemory = activeMemory;
	scope(exit) evaluation.activeComptimeMemory = savedActiveMem;

	auto osContext = doir.core.std.os.ComptimeOsContext(activeMemory);
	auto defaultOsTable = doir.core.std.os.comptimeOsTable(&osContext);
	doir.core.std.os.OsTable* activeOsTable;
	activeOsTable = runner.osTableOverride !is null ? runner.osTableOverride : &defaultOsTable;

	auto session = HookSession(&evaluation, activeMemory, null, call, false, false);
	immutable seconds = runner.timeout > 0 ? runner.timeout : guessTimeout(runner.programBytes);
	immutable deadlineNs = bc.thread.monotonicNanoseconds() + cast(ulong) (seconds * 1e9);

	doir.core.jit.Jit localJit;
	bool ownLocalJit = false;
	doir.core.jit.Jit* activeJit = null;
	if (runner.nesting == 0) {
		activeJit = prepareCachedJit(runner, evaluation);
	} else {
		localJit = doir.core.jit.create(evaluation);
		localJit.attachComponents = false;
		if (runner.host != ComptimeHost.mizu && runner.nativeEngine !is null)
			cast(void) doir.core.jit.setNativeEngine(localJit, runner.nativeEngine, runner.nativeContext);
		ownLocalJit = true;
		activeJit = &localJit;
	}
	scope(exit) if (ownLocalJit) doir.core.jit.free(localJit);
	session.activeJit = activeJit;

	doir.core.jit.JitComptimeConfig savedComptimeConfig;
	savedComptimeConfig = activeJit.comptimeConfig;
	doir.core.jit.JitComptimeConfig config;
	config.comptimeMode = true;
	config.deadlineNs = deadlineNs;
	config.comptimeMemory = activeMemory;
	config.osTable = activeOsTable;
	config.statementCallback = &dispatchStatementHook;
	config.statementContext = &session;
	doir.core.jit.setComptimeConfig(*activeJit, config);
	scope(exit) doir.core.jit.setComptimeConfig(*activeJit, savedComptimeConfig);

	ulong[doir.core.lowering.maxArguments] resolvedArgs;
	foreach (i; 0 .. split.runtimeArgCount) {
		if (!resolveComptimeArgBits(evaluation, *activeMemory, activeJit, split.runtimeValues[i], resolvedArgs[i]))
			return policy == FailurePolicy.reportErrors ? doir.core.host.HookResult.failed
				: pending(evaluation, call, "the comptime host could not materialize a static pointer argument");
	}

	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	ulong rawResult;
	rawResult = 0;
	++runner.nesting;
	immutable ran = doir.core.jit.callSpecialized(
		*activeJit,
		routine,
		split.specKeys[0 .. split.specCount],
		resolvedArgs[0 .. split.runtimeArgCount],
		split.argClasses[0 .. split.runtimeArgCount],
		returnKind.regClass,
		rawResult,
	);
	--runner.nesting;

	return finishExecution(runner, evaluation, *activeJit, session, activeMemory, call, returnKind, rawResult, ran, reported, seconds, policy, result);
}

private doir.core.host.HookResult finishExecution(
	ref ComptimeRunner runner,
	ref doir.core.evaluation.Evaluation evaluation,
	ref const doir.core.jit.Jit jit,
	ref const HookSession session,
	const(doir.core.std.memory.ComptimeMemory)* activeMemory,
	ecrs.registry.EntityId call,
	ReturnKind returnKind,
	ulong rawResult,
	bool ran,
	size_t reported,
	double seconds,
	FailurePolicy policy,
	ref doir.core.components.semantics.Comptime result,
) {
	immutable trap = doir.core.jit.lastTrapCode(jit);
	if (session.hookPending || trap == doir.core.jit.TrapCode.hookPending)
		return pending(evaluation, call, "a HostServices or compiler builtin called during comptime execution is not implemented yet");
	if (ran) {
		++runner.runs;
		return writeReturnValue(evaluation, activeMemory, returnKind, rawResult, result);
	}
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	if (session.hookFailed) {
		++runner.runs;
		return doir.core.host.HookResult.failed;
	}
	if (trap != doir.core.jit.TrapCode.none && trap != doir.core.jit.TrapCode.invalidCall) {
		++runner.runs;
		return reportTrap(evaluation, call, trap, doir.core.jit.lastFailure(jit), seconds);
	}
	if (policy == FailurePolicy.reportErrors)
		return jit.lastCompilePending ? doir.core.host.HookResult.pending : doir.core.host.HookResult.failed;
	dropDiagnostics(evaluation, reported);
	return pending(evaluation, call, "the comptime host cannot compile or run this call's body yet");
}


// --- statement hook dispatch -------------------------------------------------

// wrapper: `Evaluation.typeHook` resolving formal type parameters for `statementCallback`
private ecrs.registry.EntityId resolveSiteResultType(void* raw, ecrs.registry.EntityId type) {
	auto context = cast(ResultTypeContext*) raw;
	if (type != context.resultType && doir.core.types.shapeOf(*context.evaluation.store, type) == doir.core.types.Shape.none)
		return context.resultType;
	return type;
}

private extern(C) bool dispatchStatementHook(
	void* rawSession,
	ecrs.registry.EntityId statement,
	const(ulong)* argBits,
	size_t argCount,
	ulong* resultBits,
	bool* isPending,
) @trusted {
	auto session = cast(HookSession*) rawSession;
	if (session is null || resultBits is null || isPending is null) return false;
	immutable destFrameAddr = *resultBits;
	*resultBits = 0;
	*isPending = false;
	auto evaluation = session.evaluation;
	auto store = evaluation.store;

	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length != argCount || argCount > doir.core.lowering.maxArguments) {
		session.hookFailed = true;
		return false;
	}

	doir.core.components.semantics.Comptime[doir.core.lowering.maxArguments] arguments;
	foreach (i, operand; operands)
		arguments[i] = reconstructOperand(*evaluation, session.memory, operand, argBits[i]);

	immutable realSite = sourceSiteOf(*store, statement, session.rootCall);
	immutable callTarget = matchingCallSite(*store, realSite, statement) ? realSite : statement;
	immutable resultType = declaredTypeOf(*evaluation, statement);

	immutable savedTypeHook = evaluation.typeHook;
	void* savedTypeContext;
	savedTypeContext = evaluation.typeContext;
	auto typeContext = ResultTypeContext(evaluation, resultType);
	if (resultType != ecrs.registry.invalidEntity) {
		evaluation.typeHook = &resolveSiteResultType;
		evaluation.typeContext = &typeContext;
	}
	scope(exit) {
		evaluation.typeHook = savedTypeHook;
		evaluation.typeContext = savedTypeContext;
	}

	// The deadline bounds this run (`IL-Steps`), however many compiler calls it makes, so a call's steps count only against that call.
	immutable savedSteps = evaluation.steps;
	evaluation.steps = 0;
	scope(exit) evaluation.steps = savedSteps;
	doir.core.components.semantics.Comptime folded;
	final switch (doir.core.folding.foldCallWith(*evaluation, realSite, callTarget, arguments[0 .. argCount], folded)) {
		case doir.core.folding.Folding.folded:
			if (destFrameAddr != 0 && folded.kind == doir.core.components.semantics.ComptimeKind.entity
				&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, folded.entity)) {
				if (!writeComptimeAggregateBytes(*evaluation, session.memory, session.activeJit, resultType, folded.entity, cast(ubyte*) cast(size_t) destFrameAddr, 0)) {
					*isPending = true;
					session.hookPending = true;
					return false;
				}
				return true;
			}
			if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
				if (session.memory is null || !resolveComptimeArgBits(*evaluation, *session.memory, session.activeJit, folded, *resultBits)) {
					*isPending = true;
					session.hookPending = true;
					return false;
				}
				return true;
			}
			*resultBits = encodeComptimeRegisterBits(folded);
			return true;
		case doir.core.folding.Folding.pending:
			*isPending = true;
			session.hookPending = true;
			return false;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed:
			session.hookFailed = true;
			return false;
	}
}

private bool resolveComptimeFnHandle(ref doir.core.std.memory.ComptimeMemory memory, doir.core.jit.Jit* activeJit, ecrs.registry.EntityId fnEntity, ref ulong handle) @trusted {
	if (activeJit !is null && activeJit.hostBox !is null) {
		immutable fnSlot = doir.core.jit.resolveFunctionSlot(activeJit.hostBox, fnEntity);
		if (fnSlot != fp.pointer.notFound) {
			if (activeJit.activeEngine !is null && activeJit.activeEngine.addressOfSlot !is null && activeJit.runtime !is null) {
				if (auto nativeAddr = activeJit.activeEngine.addressOfSlot(activeJit.runtime, fnSlot)) {
					handle = cast(ulong) cast(size_t) nativeAddr;
					cast(void) doir.core.std.memory.registerFunctionAddress(memory, fnEntity, handle);
					return true;
				}
			}
			handle = doir.core.mizu_jit.mizuComptimeFnTag | cast(ulong) (fnSlot + 1);
			cast(void) doir.core.std.memory.registerFunctionAddress(memory, fnEntity, handle);
			return true;
		}
	}
	handle = doir.core.std.memory.registerSymbolicTarget(memory, fnEntity);
	return handle != 0;
}

private bool resolveComptimeArgBits(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.std.memory.ComptimeMemory memory, doir.core.jit.Jit* activeJit, ref const doir.core.components.semantics.Comptime value, ref ulong bits) @trusted {
	if (value.kind != doir.core.components.semantics.ComptimeKind.staticPointer) {
		bits = encodeComptimeRegisterBits(value);
		return true;
	}
	if (value.entity == ecrs.registry.invalidEntity) {
		bits = value.bits;
		return true;
	}
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, value.entity)) {
		ubyte* base = null;
		if (!doir.core.host_memory.materializeStaticSlot(evaluation, memory, value.entity, base)) return false;
		foreach (ref reloc; fp.dynarray.slice(slot.relocations)) {
			if (reloc.target == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*evaluation.store, reloc.target)) continue;
			ulong fnHandle;
			fnHandle = 0;
			if (!resolveComptimeFnHandle(memory, activeJit, reloc.target, fnHandle)) return false;
			immutable entry = doir.core.std.memory.ComptimeRelocation(cast(size_t) reloc.offset, reloc.target, reloc.addend, cast(size_t) reloc.widthBytes);
			cast(void) doir.core.std.memory.seedStaticRelocation(memory, value.entity, entry, fnHandle);
		}
		bits = cast(ulong) cast(size_t) (base + cast(ptrdiff_t) value.bits);
		return true;
	}
	if (doir.core.evaluation.hasBody(*evaluation.store, value.entity))
		return resolveComptimeFnHandle(memory, activeJit, value.entity, bits);
	immutable locality = doir.core.host_memory.isThreadLocalEntity(evaluation, value.entity)
		? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
	immutable anchor = doir.core.std.memory.registerSymbolicTarget(memory, value.entity, locality);
	if (anchor == 0) return false;
	bits = cast(ulong) (cast(long) anchor + cast(long) value.bits);
	return true;
}

private ulong encodeComptimeRegisterBits(ref const doir.core.components.semantics.Comptime value) {
	if (value.kind == doir.core.components.semantics.ComptimeKind.coreAttribute)
		return cast(ulong) value.entity | ((value.bits & 0xFFFF_FFFFUL) << 32);
	if (value.kind == doir.core.components.semantics.ComptimeKind.bytes)
		return doir.core.components.semantics.comptimeBytesTag | (value.bits & 0xFFFF_FFFFUL);
	return value.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) value.entity : value.bits;
}

private ulong readLittleEndianWord(const(ubyte)* source, size_t byteWidth) @trusted {
	ulong word = 0;
	immutable capped = byteWidth > 8 ? 8 : byteWidth;
	foreach (offset; 0 .. capped)
		word |= cast(ulong) source[offset] << (offset * 8);
	return word;
}

private void writeLittleEndianWord(ubyte* destination, size_t byteWidth, ulong bits) @trusted {
	immutable capped = byteWidth > 8 ? 8 : byteWidth;
	foreach (offset; 0 .. capped)
		destination[offset] = cast(ubyte) ((bits >> (offset * 8)) & 0xFFUL);
}

private doir.core.components.semantics.Comptime decodeScalarOrPointerBits(
	ref doir.core.evaluation.Evaluation evaluation,
	const(doir.core.std.memory.ComptimeMemory)* memory,
	ecrs.registry.EntityId type,
	ulong bits,
) @trusted {
	auto store = evaluation.store;
	if (isCoreAttributeStructType(evaluation, type)) {
		immutable meta = bits >> 32;
		if (meta != 0)
			return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) (bits & 0xFFFF_FFFFUL)], meta, doir.core.components.semantics.ComptimeKind.coreAttribute);
		return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	if (isEntityType(evaluation, type))
		return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
	if (doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.pointer) {
		if ((bits & doir.core.components.semantics.comptimeBytesMask) == doir.core.components.semantics.comptimeBytesTag && isBytePointerType(evaluation, type))
			return doir.core.components.semantics.Comptime([type], bits & 0xFFFF_FFFFUL, doir.core.components.semantics.ComptimeKind.bytes);
		if (bits == 0 || (memory !is null && doir.core.std.memory.ownsAddress(*memory, cast(const(ubyte)*) cast(size_t) bits)))
			return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.pointer);
		if (isBytePointerType(evaluation, type))
			return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.bytes);
		return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.pointer);
	}
	immutable kind = kindOf(evaluation, type);
	immutable masked = kind == doir.core.components.semantics.ComptimeKind.float_ ? bits : bits & maskOf(evaluation, type);
	return doir.core.components.semantics.Comptime([type], masked, kind);
}

// bounded: 16, reconstructing nested comptime aggregates passed from Mizu frame slots to `statementCallback`
private doir.core.components.semantics.Comptime reconstructAggregateFromBytes(
	ref doir.core.evaluation.Evaluation evaluation,
	const(doir.core.std.memory.ComptimeMemory)* memory,
	ecrs.registry.EntityId site,
	ecrs.registry.EntityId aggType,
	const(ubyte)* base,
	size_t depth,
) @trusted {
	if (depth >= 16) return doir.core.components.semantics.Comptime.init;
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	fp.dynarray.DynamicArray!ulong offsets;
	scope(exit) {
		fp.dynarray.free(fields);
		fp.dynarray.free(offsets);
	}
	if (!doir.core.types.fieldsOf(evaluation, aggType, fields))
		return doir.core.components.semantics.Comptime.init;
	immutable fieldCount = fp.dynarray.size(fields);
	if (fieldCount > 0 && (!fp.dynarray.resize(offsets, fieldCount) || !doir.core.types.offsetsOf(evaluation, aggType, fp.dynarray.slice(offsets))))
		return doir.core.components.semantics.Comptime.init;
	doir.core.components.semantics.ComptimeAggregate built;
	bool ownsBuilt = true;
	scope(exit) if (ownsBuilt) built.finalize();
	foreach (fieldIndex, fieldEntity; fp.dynarray.slice(fields)) {
		immutable fieldType = declaredTypeOf(evaluation, fieldEntity);
		immutable byteOffset = cast(size_t) (offsets[fieldIndex] / 8);
		doir.core.components.semantics.Comptime fieldValue;
		if (base !is null && doir.core.types.shapeOf(*store, fieldType) == doir.core.types.Shape.aggregate && !isCoreAttributeStructType(evaluation, fieldType)) {
			fieldValue = reconstructAggregateFromBytes(evaluation, memory, site, fieldType, base + byteOffset, depth + 1);
		} else {
			immutable fieldLayout = doir.core.types.layoutOf(evaluation, fieldType, doir.core.positions.end);
			immutable fieldBytes = fieldLayout.isNull ? 8 : cast(size_t) ((fieldLayout.get.size + 7) / 8);
			immutable rawBits = base is null ? 0UL : readLittleEndianWord(base + byteOffset, fieldBytes);
			fieldValue = decodeScalarOrPointerBits(evaluation, memory, fieldType, rawBits);
		}
		if (!fp.dynarray.pushBack(built.items, fieldValue)) {
			evaluation.refused = true;
			return doir.core.components.semantics.Comptime.init;
		}
	}
	immutable holder = doir.core.evaluation.createEntity(evaluation, site);
	if (holder == ecrs.registry.invalidEntity
		|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, holder, doir.core.components.ast.TypeOf([aggType]))
		|| !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, holder, doir.core.components.semantics.MadeFor([site]))
		|| !ecrs.context.setComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, holder, built)) {
		evaluation.refused = true;
		return doir.core.components.semantics.Comptime.init;
	}
	ownsBuilt = false;
	if (!doir.core.evaluation.wrote!(doir.core.components.semantics.ComptimeAggregate)(evaluation, holder)) {
		evaluation.refused = true;
		return doir.core.components.semantics.Comptime.init;
	}
	return doir.core.components.semantics.Comptime([holder], 0, doir.core.components.semantics.ComptimeKind.entity);
}

// bounded: 16, materializing `ComptimeAggregate` values returned by `statementCallback` into a Mizu frame slot
private bool writeComptimeAggregateBytes(
	ref doir.core.evaluation.Evaluation evaluation,
	doir.core.std.memory.ComptimeMemory* memory,
	doir.core.jit.Jit* activeJit,
	ecrs.registry.EntityId aggType,
	ecrs.registry.EntityId aggHolder,
	ubyte* destination,
	size_t depth,
) @trusted {
	if (depth >= 16 || destination is null) return false;
	auto store = evaluation.store;
	const aggComp = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, aggHolder);
	if (aggComp is null) return false;
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) itemsCopy;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	fp.dynarray.DynamicArray!ulong offsets;
	scope(exit) {
		fp.dynarray.free(itemsCopy);
		fp.dynarray.free(fields);
		fp.dynarray.free(offsets);
	}
	foreach (item; fp.dynarray.slice(aggComp.items))
		if (!fp.dynarray.pushBack(itemsCopy, item)) return false;
	immutable aggLayout = doir.core.types.layoutOf(evaluation, aggType, doir.core.positions.end);
	if (aggLayout.isNull) return false;
	immutable aggBytes = cast(size_t) ((aggLayout.get.size + 7) / 8);
	foreach (index; 0 .. aggBytes) destination[index] = 0;
	if (!doir.core.types.fieldsOf(evaluation, aggType, fields)) return false;
	immutable fieldCount = fp.dynarray.size(fields);
	if (fieldCount > 0 && (!fp.dynarray.resize(offsets, fieldCount) || !doir.core.types.offsetsOf(evaluation, aggType, fp.dynarray.slice(offsets))))
		return false;
	immutable itemCount = fp.dynarray.size(itemsCopy);
	foreach (fieldIndex, fieldEntity; fp.dynarray.slice(fields)) {
		if (fieldIndex >= itemCount) break;
		immutable item = itemsCopy[fieldIndex];
		if (item.kind == doir.core.components.semantics.ComptimeKind.none) continue;
		immutable fieldType = declaredTypeOf(evaluation, fieldEntity);
		immutable byteOffset = cast(size_t) (offsets[fieldIndex] / 8);
		if (item.kind == doir.core.components.semantics.ComptimeKind.entity
			&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, item.entity)) {
			if (!writeComptimeAggregateBytes(evaluation, memory, activeJit, fieldType, item.entity, destination + byteOffset, depth + 1))
				return false;
			continue;
		}
		ulong fieldBits = 0;
		if (item.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
			if (memory is null || !resolveComptimeArgBits(evaluation, *memory, activeJit, item, fieldBits))
				return false;
		} else {
			fieldBits = encodeComptimeRegisterBits(item);
		}
		immutable fieldLayout = doir.core.types.layoutOf(evaluation, fieldType, doir.core.positions.end);
		immutable fieldBytes = fieldLayout.isNull ? 8 : cast(size_t) ((fieldLayout.get.size + 7) / 8);
		writeLittleEndianWord(destination + byteOffset, fieldBytes, fieldBits);
	}
	return true;
}

private doir.core.components.semantics.Comptime reconstructOperand(
	ref doir.core.evaluation.Evaluation evaluation,
	const(doir.core.std.memory.ComptimeMemory)* memory,
	ecrs.registry.EntityId operand,
	ulong bits,
) @trusted {
	auto store = evaluation.store;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand))
		return *constant;
	immutable type = declaredTypeOf(evaluation, operand);
	if (doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.aggregate && !isCoreAttributeStructType(evaluation, type)) {
		immutable built = reconstructAggregateFromBytes(evaluation, memory, operand, type, cast(const(ubyte)*) cast(size_t) bits, 0);
		if (built.kind != doir.core.components.semantics.ComptimeKind.none) return built;
	}
	return decodeScalarOrPointerBits(evaluation, memory, type, bits);
}


// --- argument binding, return decoding, and diagnostics ----------------------

private bool splitCallArguments(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId routine,
	const(doir.core.components.semantics.Comptime)[] values,
	ref CallArguments output,
) {
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, routine);
	if (declared is null) return values.length == 0;
	immutable fnType = doir.core.types.through(*store, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return false;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");

	ecrs.registry.EntityId[32] boundTypes = ecrs.registry.invalidEntity;
	size_t nextValue = 0;
	foreach (i, parameter; formal) {
		immutable paramType = declaredTypeOf(evaluation, parameter);
		if (paramType == deduced) continue;
		doir.core.components.semantics.Comptime boundValue;
		if (nextValue < values.length) boundValue = values[nextValue++];
		else {
			const defaultValue = doir.core.folding.valueOf(evaluation, parameter);
			if (defaultValue.isNull) return false;
			boundValue = defaultValue.get;
		}
		if (i < boundTypes.length) boundTypes[i] = valueTypeOf(evaluation, boundValue, paramType);
		if (mustSpecializeTopParam(evaluation, parameter, paramType)) {
			if (output.specCount >= output.specKeys.length) return false;
			output.specKeys[output.specCount++] = doir.core.lowering.KeyEntry([parameter], boundValue);
		} else {
			if (doir.core.components.semantics.isWideNumberKind(boundValue.kind) || boundValue.kind == doir.core.components.semantics.ComptimeKind.vector)
				return false;
			if (output.runtimeArgCount >= output.runtimeArgs.length) return false;
			immutable argType = valueTypeOf(evaluation, boundValue, paramType);
			output.argClasses[output.runtimeArgCount] = doir.core.regalloc.registerClassOf(evaluation, argType);
			output.runtimeValues[output.runtimeArgCount] = boundValue;
			output.runtimeArgs[output.runtimeArgCount++] = encodeComptimeRegisterBits(boundValue);
		}
	}
	if (nextValue != values.length) return false;
	return bindDeducedParams(evaluation, call, fnType, formal, boundTypes[], output.specKeys[], output.specCount);
}

private bool bindDeducedParams(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId fnType,
	const(ecrs.registry.EntityId)[] formal,
	const(ecrs.registry.EntityId)[] boundTypes,
	doir.core.lowering.KeyEntry[] specKeys,
	ref size_t specCount,
) {
	auto store = evaluation.store;
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	foreach (parameter; formal) {
		if (declaredTypeOf(evaluation, parameter) != deduced) continue;
		ecrs.registry.EntityId solved = (returned !is null && returned.type == parameter) ? declaredTypeOf(evaluation, call) : ecrs.registry.invalidEntity;
		foreach (i, typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			if (i < boundTypes.length && boundTypes[i] != ecrs.registry.invalidEntity) solved = boundTypes[i];
			break;
		}
		if (solved == ecrs.registry.invalidEntity || specCount >= specKeys.length) return false;
		specKeys[specCount++] = doir.core.lowering.KeyEntry([parameter], doir.core.components.semantics.Comptime([solved], 0, doir.core.components.semantics.ComptimeKind.entity));
	}
	return true;
}

private bool mustSpecializeTopParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameter, ecrs.registry.EntityId paramType) {
	if (paramType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, paramType) == doir.core.types.Shape.function_) return true;
	if (paramType != doir.core.resolution.builtinNamed(evaluation, "type") && isEntityType(evaluation, paramType))
		return false;
	return doir.core.types.isComptimeParameter(evaluation, parameter, paramType);
}

private ReturnKind returnKindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine) {
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	immutable voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	immutable routineType = declaredTypeOf(evaluation, routine);
	if (routineType != ecrs.registry.invalidEntity && doir.core.types.shapeOf(*evaluation.store, routineType) == doir.core.types.Shape.function_) {
		const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, routineType);
		type = returned is null ? voidType : doir.core.types.through(*evaluation.store, returned.type);
	}
	immutable concreteRoutineReturn = type != ecrs.registry.invalidEntity
		&& (type == voidType || isEntityType(evaluation, type) || doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.none);
	if (!concreteRoutineReturn) {
		immutable callType = declaredTypeOf(evaluation, call);
		if (callType != ecrs.registry.invalidEntity) type = callType;
	}
	if (type == ecrs.registry.invalidEntity) return ReturnKind.init;
	if (type == voidType)
		return ReturnKind(type, ReturnCategory.void_, doir.core.regalloc.RegisterClass.general);
	if (isEntityType(evaluation, type))
		return ReturnKind(type, ReturnCategory.entity, doir.core.regalloc.RegisterClass.general);
	if (doir.core.types.shapeOf(*evaluation.store, type) == doir.core.types.Shape.pointer) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, type);
		if (pointer !is null && pointer.kind == doir.core.components.types.PointerKind.vector)
			return ReturnKind.init;
		return ReturnKind(type, ReturnCategory.pointer, doir.core.regalloc.RegisterClass.general);
	}
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.base)
		return ReturnKind.init;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition is null || definition.size == 0 || definition.size > 64)
		return ReturnKind.init;
	immutable regClass = doir.core.regalloc.registerClassOf(evaluation, type);
	return ReturnKind(type, ReturnCategory.number, regClass);
}

private doir.core.host.HookResult writeReturnValue(
	ref doir.core.evaluation.Evaluation evaluation,
	const(doir.core.std.memory.ComptimeMemory)* memory,
	ReturnKind returnKind,
	ulong rawResult,
	ref doir.core.components.semantics.Comptime result,
) @trusted {
	final switch (returnKind.category) {
		case ReturnCategory.unsupported:
			return doir.core.host.HookResult.pending;
		case ReturnCategory.void_:
			result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none);
			return doir.core.host.HookResult.done;
		case ReturnCategory.entity:
			if (isCoreAttributeStructType(evaluation, returnKind.type) && (rawResult >> 32) != 0)
				result = doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) (rawResult & 0xFFFF_FFFFUL)], rawResult >> 32, doir.core.components.semantics.ComptimeKind.coreAttribute);
			else
				result = doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) rawResult], 0, doir.core.components.semantics.ComptimeKind.entity);
			return doir.core.host.HookResult.done;
		case ReturnCategory.pointer:
			if ((rawResult & doir.core.components.semantics.comptimeBytesMask) == doir.core.components.semantics.comptimeBytesTag && isBytePointerType(evaluation, returnKind.type)) {
				result = doir.core.components.semantics.Comptime([returnKind.type], rawResult & 0xFFFF_FFFFUL, doir.core.components.semantics.ComptimeKind.bytes);
				return doir.core.host.HookResult.done;
			}
			if (rawResult != 0 && memory !is null) {
				immutable resolved = doir.core.std.memory.resolvePointerTarget(*memory, rawResult);
				if ((resolved.kind == doir.core.std.memory.PointerTargetKind.relocatable
					|| resolved.kind == doir.core.std.memory.PointerTargetKind.threadLocal)
					&& resolved.target != ecrs.registry.invalidEntity) {
					result = doir.core.components.semantics.Comptime([resolved.target], cast(ulong) resolved.addend, doir.core.components.semantics.ComptimeKind.staticPointer);
					return doir.core.host.HookResult.done;
				}
			}
			immutable owned = rawResult != 0 && memory !is null && doir.core.std.memory.ownsAddress(*memory, cast(const(ubyte)*) cast(size_t) rawResult);
			immutable ptrKind = (!owned && rawResult != 0 && isBytePointerType(evaluation, returnKind.type))
				? doir.core.components.semantics.ComptimeKind.bytes : doir.core.components.semantics.ComptimeKind.pointer;
			result = doir.core.components.semantics.Comptime([returnKind.type], rawResult, ptrKind);
			return doir.core.host.HookResult.done;
		case ReturnCategory.number:
			immutable kind = kindOf(evaluation, returnKind.type);
			immutable masked = kind == doir.core.components.semantics.ComptimeKind.float_ ? rawResult : rawResult & maskOf(evaluation, returnKind.type);
			result = doir.core.components.semantics.Comptime([returnKind.type], masked, kind);
			return doir.core.host.HookResult.done;
	}
}

private ecrs.registry.EntityId declaredTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	return declared is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, declared.type);
}

private ecrs.registry.EntityId valueTypeOf(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value, ecrs.registry.EntityId fallback) {
	immutable isNumber = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_ || doir.core.components.semantics.isWideNumberKind(value.kind);
	if (isNumber && value.entity != ecrs.registry.invalidEntity)
		return doir.core.types.through(*evaluation.store, value.entity);
	return fallback;
}

private bool isCoreAttributeStructType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, type);
	return attrId !is null && attrId.value >= doir.core.components.types.CoreAttributeId.location
		&& attrId.value <= doir.core.components.types.CoreAttributeId.mangler;
}

private bool isEntityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	foreach (_; 0 .. 8) {
		if (type == ecrs.registry.invalidEntity) return false;
		if (isCoreAttributeStructType(evaluation, type)) return true;
		char[128] builtinBuffer;
		const builtinName = doir.core.profile.builtinPath(evaluation, type, builtinBuffer);
		char[256] stdBuffer;
		const stdName = doir.core.folding.stdPath(evaluation, type, stdBuffer);
		if (type == doir.core.resolution.builtinNamed(evaluation, "type")
			|| builtinName == "entity"
			|| builtinName == "label"
			|| builtinName == "atomic_ordering"
			|| stdName == "meta.entity"
			|| stdName == "meta.source_location.location")
			return true;
		const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*evaluation.store, type);
		if (made is null || made.declaration == ecrs.registry.invalidEntity || made.declaration == type)
			return false;
		type = made.declaration;
	}
	return false;
}

private bool isBytePointerType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.pointer) return false;
	const pointerComp = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, type);
	if (pointerComp is null || pointerComp.kind != doir.core.components.types.PointerKind.pointer) return false;
	immutable pointee = doir.core.types.through(*evaluation.store, pointerComp.pointee);
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, pointee);
	return definition !is null && definition.size == 8;
}

private doir.core.components.semantics.ComptimeKind kindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	immutable float_ = (doir.core.types.flagsAt(evaluation, type, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
	return float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
}

private ulong maskOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition is null || definition.size == 0 || definition.size >= 64) return ulong.max;
	return (ulong(1) << definition.size) - 1;
}

private ecrs.registry.EntityId sourceSiteOf(ref const ecrs.context.Context store, ecrs.registry.EntityId statement, ecrs.registry.EntityId fallback) {
	if (const provenance = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(store, statement))
		if (provenance.source != ecrs.registry.invalidEntity) return provenance.source;
	return fallback;
}

private bool matchingCallSite(ref const ecrs.context.Context store, ecrs.registry.EntityId sourceSite, ecrs.registry.EntityId statement) {
	const srcCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(store, sourceSite);
	const stmtCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(store, statement);
	if (srcCall is null || stmtCall is null) return false;
	return doir.core.types.through(store, srcCall.callee) == doir.core.types.through(store, stmtCall.callee);
}

private void dropDiagnostics(ref doir.core.evaluation.Evaluation evaluation, size_t count) {
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics)[count .. $]) doir.core.diagnostics.free(diagnostic);
	cast(void) fp.dynarray.resize(evaluation.diagnostics, count);
}

private doir.core.host.HookResult reportTrap(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, doir.core.jit.TrapCode code, const(char)[] detail, double seconds) {
	if (code == doir.core.jit.TrapCode.timeout) {
		auto message = fp.string.joined("IL-Steps: this comptime evaluation ran past its time limit, ", seconds, " s, so it was stopped");
		if (message.isNull) return refused(evaluation);
		scope(exit) fp.string.free(message.get);
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, fp.string.slice(message.get), timeoutHint);
		return doir.core.host.HookResult.failed;
	}
	const(char)[] message = detail.length != 0 ? detail : "UB: this comptime evaluation trapped";
	const(char)[] hint = "check the values this call is given";
	if (code == doir.core.jit.TrapCode.outOfMemory) {
		if (!fp.string.startsWith(message, "IL-Memory:"))
			message = "IL-Memory: this comptime evaluation exceeded the comptime memory limit";
		hint = "allocate less stack or heap memory at comptime";
	} else if (code == doir.core.jit.TrapCode.memoryFault) {
		if (!fp.string.startsWith(message, "MEM-"))
			message = "MEM-Access: this comptime evaluation made an invalid memory access";
		hint = "check allocation lifetimes, pointer bounds, alignment, and writability during comptime";
	} else if (code == doir.core.jit.TrapCode.signedOverflow) {
		message = "N-Overflow: this comptime evaluation's signed division overflows";
	} else if (code == doir.core.jit.TrapCode.assertion) {
		if (!fp.string.startsWith(message, "DG-Assert:"))
			message = "DG-Assert: comptime assertion failed";
		hint = "fix the condition passed to `std.diagnostics.assert`";
	} else if (code == doir.core.jit.TrapCode.exitCalled) {
		message = "OS-Comptime: `std.os.process.exit` cannot terminate the compiler during comptime evaluation";
		hint = "return an error or call `std.diagnostics.error` instead of exiting at comptime";
	} else if (code == doir.core.jit.TrapCode.undefinedOperation && !fp.string.startsWith(message, "UB:")) {
		message = "UB: this comptime evaluation performed an undefined operation";
	}
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, hint);
	return doir.core.host.HookResult.failed;
}

private doir.core.host.HookResult pending(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, string reason) {
	doir.core.evaluation.pending(evaluation, call, reason);
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult refused(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return doir.core.host.HookResult.failed;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.semantics;
	static import doir.core.strings;

	private struct MockComptimeState {
		doir.core.jit.TrapCode forcedTrap = doir.core.jit.TrapCode.none;
		bool sawComptimeMode = false;
	}

	private void* comptimeMockCreate(void*, doir.core.jit.JitHost*) @trusted {
		auto state = cast(MockComptimeState*) fp.pointer.allocator(null, MockComptimeState.sizeof);
		if (state !is null) *state = MockComptimeState.init;
		return state;
	}

	private void comptimeMockDestroy(void* raw) @trusted {
		if (raw !is null) cast(void) fp.pointer.allocator(raw, 0);
	}

	private size_t comptimeMockAllocSlot(void*) { return 0; }

	private bool comptimeMockCompile(void*, size_t, ref doir.core.evaluation.Evaluation, ref const doir.core.lowering.LoweredFunction, const(doir.core.regalloc.AllocationResult)*, const(doir.core.regalloc.RegisterProfile)*, ref doir.core.jit.JitCompiledSlot output) @trusted {
		output.entry = null;
		output.codeSize = 4;
		output.isNativeEntry = false;
		return true;
	}

	private bool comptimeMockCall(void* raw, size_t, const(ulong)[] arguments, const(doir.core.regalloc.RegisterClass)[], doir.core.regalloc.RegisterClass, ref ulong result) @trusted {
		auto state = cast(MockComptimeState*) raw;
		if (arguments.length >= 1 && arguments[0] == 999) {
			state.forcedTrap = doir.core.jit.TrapCode.timeout;
			return false;
		}
		result = arguments.length >= 1 ? arguments[0] * 3 : 0;
		return true;
	}

	private void comptimeMockConfigure(void* raw, ref doir.core.jit.JitComptimeConfig config) @trusted {
		auto state = cast(MockComptimeState*) raw;
		state.sawComptimeMode = config.comptimeMode;
	}

	private doir.core.jit.TrapCode comptimeMockLastTrap(const(void)* raw) @trusted {
		const state = cast(const(MockComptimeState)*) raw;
		return state is null ? doir.core.jit.TrapCode.none : state.forcedTrap;
	}

	private static immutable doir.core.jit.NativeEngine mockComptimeEngine = doir.core.jit.NativeEngine(
		"mock",
		null,
		&comptimeMockCreate,
		&comptimeMockDestroy,
		&comptimeMockAllocSlot,
		null,
		&comptimeMockCompile,
		&comptimeMockCall,
		null,
		null,
		&comptimeMockConfigure,
		&comptimeMockLastTrap,
	);
}

@system unittest { // ComptimeRunner drives NativeEngine overrides through installComptimeHook and maps traps cleanly
	enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n\tnever_comptime : (T: type) -> type\n}\n";
	enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\tnothing : void = void()\n\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\twhile : (c: block, b: block) -> void\n\tlogical_not : (a: u1) -> u1\n}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable source = "spin : (x: std.u64) -> std.u64 = {\n"
		~ "\tc : block = {\n\t\tf : std.u1 = 0\n\t\t_ : _ = std.block_result(f)\n\t}\n"
		~ "\tb : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(c, b)\n\t_ : _ = std.return(x)\n}\n"
		~ "arg : std.u64 = 14\nout : std.u64 = spin(arg)\n";
	immutable program = doir.core.parse.parse(store, strings, positions, source).get.root;
	immutable stdRoot = doir.core.parse.parse(store, strings, positions, testStd).get.root;
	immutable machineRoot = doir.core.parse.parse(store, strings, positions, doir.core.machine.source).get.root;
	immutable builtinRoot = doir.core.parse.parse(store, strings, positions, testBuiltin).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, program), "adds program");
	assert(doir.core.evaluation.addLevel(evaluation, stdRoot), "adds std");
	assert(doir.core.evaluation.addLevel(evaluation, machineRoot), "adds machine");
	assert(doir.core.evaluation.addLevel(evaluation, builtinRoot), "adds builtin");

	ComptimeRunner runner;
	scope(exit) free(runner);
	runner.nativeEngine = &mockComptimeEngine;
	runner.host = ComptimeHost.jit;
	installComptimeHook(evaluation, runner);

	foreach_reverse (level; fp.dynarray.slice(evaluation.levels))
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, level), "evaluates cleanly");
	immutable outDecl = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related[2];
	const folded = doir.core.folding.valueOf(evaluation, outDecl);
	assert(!folded.isNull, "folded through ComptimeRunner");
	assert(folded.get.bits == 42, "14 * 3 == 42");
	assert(runner.runs == 1, "one comptime run recorded");

	// Timeout trap produces an IL-Steps diagnostic naming --comptime-timeout.
	immutable spinFn = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related[0];
	immutable u64Type = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, outDecl).type;
	doir.core.components.semantics.Comptime[1] timeoutArg = [doir.core.components.semantics.Comptime([u64Type], 999, doir.core.components.semantics.ComptimeKind.integer)];
	doir.core.components.semantics.Comptime ignored;
	assert(evaluate(runner, evaluation, outDecl, spinFn, timeoutArg[], ignored) == doir.core.host.HookResult.failed, "timeout fails");
	assert(fp.dynarray.size(evaluation.diagnostics) == 1, "one diagnostic reported");
	assert(fp.string.startsWith(fp.string.slice(evaluation.diagnostics[0].message), "IL-Steps:"), "reports IL-Steps");
}

@system unittest { // StringId(0) comptime byte strings survive VM register round-trips without colliding with null pointers
	enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%8 : pointer_sized = 8\n\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n\tbyte : type = base_type(%8, %8)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n\tnever_comptime : (T: type) -> type\n"
		~ "\tpointer : (T: type) -> type\n\tbyte_pointer : type = pointer(byte)\n}\n";
	enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tpointers : namespace = {\n\t\tnull : (Tptr: deduced type) -> Tptr\n\t\tis_null : (Tptr: deduced type, p: Tptr) -> u1\n\t}\n}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable zeroId = doir.core.strings.intern(strings, "first.doir");
	assert(zeroId.value == 0, "first interned string gets StringId(0)");

	immutable source = "echo : (s: compiler.byte_pointer) -> compiler.byte_pointer = {\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "null_check : (s: compiler.byte_pointer) -> std.u1 = {\n"
		~ "\tr : std.u1 = std.pointers.is_null(s)\n\t_ : _ = std.return(r)\n}\n"
		~ "make_null : () -> compiler.byte_pointer = {\n"
		~ "\tn : compiler.byte_pointer = std.pointers.null()\n\t_ : _ = std.return(n)\n}\n";
	immutable program = doir.core.parse.parse(store, strings, positions, source).get.root;
	immutable stdRoot = doir.core.parse.parse(store, strings, positions, testStd).get.root;
	immutable machineRoot = doir.core.parse.parse(store, strings, positions, doir.core.machine.source).get.root;
	immutable builtinRoot = doir.core.parse.parse(store, strings, positions, testBuiltin).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, program), "adds program");
	assert(doir.core.evaluation.addLevel(evaluation, stdRoot), "adds std");
	assert(doir.core.evaluation.addLevel(evaluation, machineRoot), "adds machine");
	assert(doir.core.evaluation.addLevel(evaluation, builtinRoot), "adds builtin");

	ComptimeRunner runner;
	scope(exit) free(runner);
	runner.host = ComptimeHost.mizu;
	installComptimeHook(evaluation, runner);

	foreach_reverse (level; fp.dynarray.slice(evaluation.levels))
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, level), "evaluates cleanly");

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	immutable echoFn = decls[0];
	immutable nullCheckFn = decls[1];
	immutable makeNullFn = decls[2];
	immutable bytePtrType = ecrs.context.getComponent!(doir.core.components.ast.FunctionReturn)(store, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, echoFn).type).type;

	doir.core.components.semantics.Comptime[1] zeroArg = [doir.core.components.semantics.Comptime([bytePtrType], zeroId.value, doir.core.components.semantics.ComptimeKind.bytes)];
	doir.core.components.semantics.Comptime echoed;
	assert(evaluate(runner, evaluation, echoFn, echoFn, zeroArg[], echoed) == doir.core.host.HookResult.done, "echo folds StringId(0)");
	assert(echoed.kind == doir.core.components.semantics.ComptimeKind.bytes, "StringId(0) stays ComptimeKind.bytes");
	assert(echoed.bits == 0, "StringId(0) preserves id 0");

	doir.core.components.semantics.Comptime isNullResult;
	assert(evaluate(runner, evaluation, nullCheckFn, nullCheckFn, zeroArg[], isNullResult) == doir.core.host.HookResult.done, "null_check folds StringId(0)");
	assert(isNullResult.bits == 0, "StringId(0) is not reported as null");

	doir.core.components.semantics.Comptime nullResult;
	assert(evaluate(runner, evaluation, makeNullFn, makeNullFn, null, nullResult) == doir.core.host.HookResult.done, "make_null folds");
	assert(nullResult.kind == doir.core.components.semantics.ComptimeKind.pointer, "null remains ComptimeKind.pointer");
	assert(nullResult.bits == 0, "null address is zero");
}

@system unittest { // compiler.entity preserves ComptimeKind.entity through MadeFor aliases, stack slots, and comptime helper returns
	enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%1 : pointer_sized = 1\n\t%64 : pointer_sized = 64\n\tbit : type = base_type(%1, %1)\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n\tpointer : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n\talways_comptime : (T: type) -> type\n"
		~ "\tentity_of : (T: deduced type, binding: T) -> entity\n\thandle_equal : (a: entity, b: entity) -> bit\n}\n";
	enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (Tptr: deduced type, Tvalue: deduced type, p: Tptr) -> Tvalue\n\t\tstore : (Tptr: deduced type, Tvalue: deduced type, p: Tptr, v: Tvalue) -> Tvalue\n\t}\n}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable source = "ent_ptr : type = compiler.pointer(compiler.entity)\n"
		~ "roundtrip_t : type = (e: compiler.entity) -> compiler.entity\n"
		~ "_ : type = compiler.always_comptime(roundtrip_t)\n"
		~ "roundtrip : roundtrip_t = {\n"
		~ "\tslot : ent_ptr = std.stack.allocate(compiler.entity)\n"
		~ "\t_ : compiler.entity = std.pointers.store(slot, e)\n"
		~ "\tloaded : compiler.entity = std.pointers.load(slot)\n"
		~ "\t_ : _ = std.return(loaded)\n"
		~ "}\n"
		~ "same_via_stack_t : type = (e: compiler.entity) -> std.u1\n"
		~ "_ : type = compiler.always_comptime(same_via_stack_t)\n"
		~ "same_via_stack : same_via_stack_t = {\n"
		~ "\tslot : ent_ptr = std.stack.allocate(compiler.entity)\n"
		~ "\t_ : compiler.entity = std.pointers.store(slot, e)\n"
		~ "\tloaded : compiler.entity = std.pointers.load(slot)\n"
		~ "\teq : std.u1 = compiler.handle_equal(loaded, e)\n"
		~ "\t_ : _ = std.return(eq)\n"
		~ "}\n"
		~ "target_decl : std.u64 = 7\n"
		~ "e_orig : compiler.entity = compiler.entity_of(target_decl)\n"
		~ "e_back : compiler.entity = roundtrip(e_orig)\n"
		~ "eq_ret : std.u1 = compiler.handle_equal(e_back, e_orig)\n"
		~ "eq_stk : std.u1 = same_via_stack(e_orig)\n";

	immutable program = doir.core.parse.parse(store, strings, positions, source).get.root;
	immutable stdRoot = doir.core.parse.parse(store, strings, positions, testStd).get.root;
	immutable machineRoot = doir.core.parse.parse(store, strings, positions, doir.core.machine.source).get.root;
	immutable builtinRoot = doir.core.parse.parse(store, strings, positions, testBuiltin).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, program), "adds program");
	assert(doir.core.evaluation.addLevel(evaluation, stdRoot), "adds std");
	assert(doir.core.evaluation.addLevel(evaluation, machineRoot), "adds machine");
	assert(doir.core.evaluation.addLevel(evaluation, builtinRoot), "adds builtin");

	ComptimeRunner runner;
	scope(exit) free(runner);
	runner.host = ComptimeHost.mizu;
	installComptimeHook(evaluation, runner);

	foreach_reverse (level; fp.dynarray.slice(evaluation.levels))
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, level), "evaluates cleanly");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "zero diagnostics");

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	const backVal = doir.core.folding.valueOf(evaluation, decls[9]);
	assert(!backVal.isNull, "roundtrip folded");
	assert(backVal.get.kind == doir.core.components.semantics.ComptimeKind.entity, "returned compiler.entity stays ComptimeKind.entity");
	assert(backVal.get.entity == decls[7], "returned entity matches target_decl");
	const eqRet = doir.core.folding.valueOf(evaluation, decls[10]);
	assert(!eqRet.isNull, "eq_ret folded");
	assert(eqRet.get.bits == 1, "handle_equal on returned entity succeeds");
	const eqStk = doir.core.folding.valueOf(evaluation, decls[11]);
	assert(!eqStk.isNull, "eq_stk folded");
	assert(eqStk.get.bits == 1, "handle_equal on stack-loaded entity succeeds");
}

@system unittest { // comptime functions returning and accepting aggregates support both compiler.field_of and stack store/load_field
	enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n\tpointer : (T: type) -> type\n"
		~ "\tnever_comptime : (T: type) -> type\n\talways_comptime : (T: type) -> type\n\tnever_inline : (T: type) -> type\n"
		~ "\tentity_of : (T: deduced type, binding: T) -> entity\n\tfield_of : (Tagg: deduced type, agg: Tagg, field: entity) -> _\n}\n";
	enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n"
		~ "\t\tload : (Tptr: deduced type, Tvalue: deduced type, p: Tptr) -> Tvalue\n"
		~ "\t\tstore : (Tptr: deduced type, Tvalue: deduced type, p: Tptr, v: Tvalue) -> Tvalue\n"
		~ "\t\tload_field : (Tptr: deduced type, p: Tptr, field: compiler.entity) -> _\n"
		~ "\t\tstore_field : (Tptr: deduced type, Tvalue: deduced type, p: Tptr, field: compiler.entity, v: Tvalue) -> Tvalue\n"
		~ "\t}\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable source = "pair_t : type = {\n\ta : std.u64\n\tb : std.u64\n}\n"
		~ "pair_ptr : type = compiler.pointer(pair_t)\n"
		~ "make_pair_t : type = (x: std.u64, y: std.u64) -> pair_t\n"
		~ "_ : type = compiler.always_comptime(make_pair_t)\n"
		~ "_ : type = compiler.never_inline(make_pair_t)\n"
		~ "make_pair : make_pair_t = {\n"
		~ "\tp : pair_t = pair_t(x, y)\n"
		~ "\t_ : _ = std.return(p)\n"
		~ "}\n"
		~ "sum_pair_t : type = (p: pair_t) -> std.u64\n"
		~ "_ : type = compiler.always_comptime(sum_pair_t)\n"
		~ "_ : type = compiler.never_inline(sum_pair_t)\n"
		~ "sum_pair : sum_pair_t = {\n"
		~ "\tfa : compiler.entity = compiler.entity_of(pair_t.a)\n"
		~ "\tfb : compiler.entity = compiler.entity_of(pair_t.b)\n"
		~ "\tva : std.u64 = compiler.field_of(p, fa)\n"
		~ "\tslot : pair_ptr = std.stack.allocate(pair_t)\n"
		~ "\t_ : pair_t = std.pointers.store(slot, p)\n"
		~ "\tvb : std.u64 = std.pointers.load_field(slot, fb)\n"
		~ "\ts : std.u64 = std.integer.add(va, vb)\n"
		~ "\t_ : _ = std.return(s)\n"
		~ "}\n"
		~ "check_t : type = () -> std.u64\n"
		~ "_ : type = compiler.always_comptime(check_t)\n"
		~ "check : check_t = {\n"
		~ "\tten : std.u64 = 10\n"
		~ "\tthirty_two : std.u64 = 32\n"
		~ "\tbuilt : pair_t = make_pair(ten, thirty_two)\n"
		~ "\tfb : compiler.entity = compiler.entity_of(pair_t.b)\n"
		~ "\tb_val : std.u64 = compiler.field_of(built, fb)\n"
		~ "\tsum_val : std.u64 = sum_pair(built)\n"
		~ "\ttotal : std.u64 = std.integer.add(b_val, sum_val)\n"
		~ "\t_ : _ = std.return(total)\n"
		~ "}\n"
		~ "out_total : std.u64 = check()\n";

	immutable program = doir.core.parse.parse(store, strings, positions, source).get.root;
	immutable stdRoot = doir.core.parse.parse(store, strings, positions, testStd).get.root;
	immutable machineRoot = doir.core.parse.parse(store, strings, positions, doir.core.machine.source).get.root;
	immutable builtinRoot = doir.core.parse.parse(store, strings, positions, testBuiltin).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, program), "adds program");
	assert(doir.core.evaluation.addLevel(evaluation, stdRoot), "adds std");
	assert(doir.core.evaluation.addLevel(evaluation, machineRoot), "adds machine");
	assert(doir.core.evaluation.addLevel(evaluation, builtinRoot), "adds builtin");

	ComptimeRunner runner;
	scope(exit) free(runner);
	runner.host = ComptimeHost.mizu;
	installComptimeHook(evaluation, runner);

	foreach_reverse (level; fp.dynarray.slice(evaluation.levels))
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, level), "evaluates cleanly");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "zero diagnostics");

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	const gotTotal = doir.core.folding.valueOf(evaluation, decls[$ - 1]);
	assert(!gotTotal.isNull, "check() folded");
	assert(gotTotal.get.bits == 74, "field_of (32) + sum_pair via field_of & stack load_field (10 + 32) == 74");
}

@system unittest { // Mizu statementHook marshals multi-field (>8B) user aggregates across compiler.attributes.set/get and folding field_of
	enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n\tpointer : (T: type) -> type\n"
		~ "\tnever_comptime : (T: type) -> type\n\talways_comptime : (T: type) -> type\n\tnever_inline : (T: type) -> type\n"
		~ "\tentity_of : (T: deduced type, binding: T) -> entity\n\tfield_of : (Tagg: deduced type, agg: Tagg, field: entity) -> _\n"
		~ "\tattributes : namespace = {\n"
		~ "\t\tid_of_type : (ty: entity) -> pointer_sized\n"
		~ "\t\tset : (Tval: deduced type, target: entity, id: pointer_sized, value: Tval) -> Tval\n"
		~ "\t\tget : (target: entity, id: pointer_sized) -> _\n"
		~ "\t}\n}\n";
	enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (Tptr: deduced type, Tvalue: deduced type, p: Tptr) -> Tvalue\n"
		~ "\t\tstore : (Tptr: deduced type, Tvalue: deduced type, p: Tptr, v: Tvalue) -> Tvalue\n"
		~ "\t\tload_field : (Tptr: deduced type, p: Tptr, field: compiler.entity) -> _\n"
		~ "\t\tstore_field : (Tptr: deduced type, Tvalue: deduced type, p: Tptr, field: compiler.entity, v: Tvalue) -> Tvalue\n\t}\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable source = "triple_t : type = {\n\ta : std.u64\n\tb : std.u64\n\tc : std.u64\n}\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "target_sym : type = {}\n"
		~ "attach_t : type = (tgt: compiler.entity, base: std.u64) -> std.u64\n"
		~ "_ : type = compiler.always_comptime(attach_t)\n"
		~ "attach : attach_t = {\n"
		~ "\tslot : u64_ptr = std.stack.allocate(std.u64)\n"
		~ "\t_ : std.u64 = std.pointers.store(slot, base)\n"
		~ "\ta_v : std.u64 = std.pointers.load(slot)\n"
		~ "\tten : std.u64 = 10\n"
		~ "\tb_v : std.u64 = std.integer.add(a_v, ten)\n"
		~ "\tc_v : std.u64 = std.integer.add(b_v, ten)\n"
		~ "\trec : triple_t = triple_t(a_v, b_v, c_v)\n"
		~ "\tty_e : compiler.entity = compiler.entity_of(triple_t)\n"
		~ "\taid : compiler.pointer_sized = compiler.attributes.id_of_type(ty_e)\n"
		~ "\t_ : triple_t = compiler.attributes.set(tgt, aid, rec)\n"
		~ "\tgot : triple_t = compiler.attributes.get(tgt, aid)\n"
		~ "\tfc : compiler.entity = compiler.entity_of(triple_t.c)\n"
		~ "\trc : std.u64 = compiler.field_of(got, fc)\n"
		~ "\t_ : _ = std.return(rc)\n"
		~ "}\n"
		~ "tgt_e : compiler.entity = compiler.entity_of(target_sym)\n"
		~ "seed : std.u64 = 7\n"
		~ "from_mizu : std.u64 = attach(tgt_e, seed)\n"
		~ "ty_e2 : compiler.entity = compiler.entity_of(triple_t)\n"
		~ "aid2 : compiler.pointer_sized = compiler.attributes.id_of_type(ty_e2)\n"
		~ "folded_got : triple_t = compiler.attributes.get(tgt_e, aid2)\n"
		~ "fa2 : compiler.entity = compiler.entity_of(triple_t.a)\n"
		~ "fb2 : compiler.entity = compiler.entity_of(triple_t.b)\n"
		~ "fc2 : compiler.entity = compiler.entity_of(triple_t.c)\n"
		~ "out_a : std.u64 = compiler.field_of(folded_got, fa2)\n"
		~ "out_b : std.u64 = compiler.field_of(folded_got, fb2)\n"
		~ "out_c : std.u64 = compiler.field_of(folded_got, fc2)\n";

	immutable program = doir.core.parse.parse(store, strings, positions, source).get.root;
	immutable stdRoot = doir.core.parse.parse(store, strings, positions, testStd).get.root;
	immutable machineRoot = doir.core.parse.parse(store, strings, positions, doir.core.machine.source).get.root;
	immutable builtinRoot = doir.core.parse.parse(store, strings, positions, testBuiltin).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, program), "adds program");
	assert(doir.core.evaluation.addLevel(evaluation, stdRoot), "adds std");
	assert(doir.core.evaluation.addLevel(evaluation, machineRoot), "adds machine");
	assert(doir.core.evaluation.addLevel(evaluation, builtinRoot), "adds builtin");

	ComptimeRunner runner;
	scope(exit) free(runner);
	runner.host = ComptimeHost.mizu;
	installComptimeHook(evaluation, runner);

	foreach_reverse (level; fp.dynarray.slice(evaluation.levels))
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, level), "evaluates cleanly");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "zero diagnostics");

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	assert(doir.core.folding.valueOf(evaluation, decls[$ - 10]).get.bits == 27, "Mizu get+field_of returns c == 27");
	assert(doir.core.folding.valueOf(evaluation, decls[$ - 3]).get.bits == 7, "folded field_of returns a == 7");
	assert(doir.core.folding.valueOf(evaluation, decls[$ - 2]).get.bits == 17, "folded field_of returns b == 17");
	assert(doir.core.folding.valueOf(evaluation, decls[$ - 1]).get.bits == 27, "folded field_of returns c == 27");
}
