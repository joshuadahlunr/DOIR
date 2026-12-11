/// Target-independent Mizu comptime bridge (`roadmap.md` Phase 9, `C-Interpret`, `H-Hook`).
/// Temporarily runs comptime calls that DOIRcore cannot fold — and `compiler_impl.write_object` bodies — by lowering through `doir.core.lowering` (`LowerMode.comptime`), allocating with `mizuRegisterProfile`, and executing in-process on `doir.core.backends.mizu`, completely independent of the build's output target.
/// Each run is on a timer (`IL-Steps`): `Host.timeout` seconds, or a time guessed from the size of the build's source (`guessTimeout`), after which Mizu's `label` traps (`mizu.opcode.TrapCode.timedOut`).
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024 - 1) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ---
module doir.comptime;

static import bc.thread;
static import diagnose;
static import doir.core.backends.mizu;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import mizu.opcode;
static import std.algorithm.mutation;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// The comptime host's settings and counts for one build.
struct Host {
	double timeout = 0; /// Seconds one evaluation may run, or 0 to guess them from `programBytes` (`guessTimeout`).
	size_t programBytes; /// The size of the program's source, which the guess grows with.
	size_t nesting; /// How many evaluations are being compiled inside one another now.
	size_t runs; /// How many evaluations ran on Mizu.
}

/// How `evaluate` handles compile-time lowering or Mizu emission failures.
enum FailurePolicy : ubyte {
	softenToPending, /// Drop speculative compile diagnostics and return `HookResult.pending` (`C-Interpret`).
	reportErrors, /// Keep diagnostics and return `HookResult.failed` (used for `compiler_impl.write_object`).
}

/// How deep evaluations may be compiled inside one another before the inner one stays pending.
enum size_t maxNesting = 8;

/// Maximum comptime specialization bindings forwarded to one comptime function call.
enum size_t maxComptimeSpecKeys = 16;

/// How to give a run that does finish more time.
enum timeoutHint = "if it does finish, give it longer with `--comptime-timeout <seconds>`; unless given, the limit is guessed from the size of the program";


// --- public API --------------------------------------------------------------

/// The seconds one comptime evaluation may run in a program of `programBytes` bytes: five, and one more per whole 64 KiB, so a larger program may do more work at comptime.
/// Five seconds leaves room above `IL-Steps`' minimum of 2^24 steps, about 1.5 seconds of a loop on Mizu on a desktop of 2026.
///
/// Params:
///   programBytes = The size of the program's source.
///
/// Returns: The time limit in seconds.
/// Examples:
/// ---
/// assert(guessTimeout(128 * 1024) == 7.0);
/// ---
double guessTimeout(size_t programBytes) {
	return 5.0 + cast(double) (programBytes / (64 * 1024));
}

/// Runs `routine` on `values` at `call` using the target-independent in-process Mizu backend (`C-Interpret`, `H-Hook`).
/// A run that traps is reported at `call`: past its time `IL-Steps`, out of stack `IL-Memory`, division by zero `UB`, or signed overflow `N-Overflow`.
///
/// Params:
///   host = The build's comptime host.
///   evaluation = The build's evaluation.
///   call = The declaration holding the call (or program root for `write_object`).
///   routine = The function to run, which must carry a body.
///   values = Its explicit argument comptime values.
///   result = Where its returned comptime value goes.
///   policy = Whether compile-time unsupported constructs soften to `pending` or report as errors.
///
/// Returns: `HookResult.done`, `HookResult.pending`, or `HookResult.failed`.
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
	immutable returnKind = returnKindOf(evaluation, call, routine);
	if (returnKind.category == ReturnCategory.unsupported)
		return pending(evaluation, call, "the comptime host hands back only void, a number of at most 64 bits, a string, or an entity/type");
	if (host.nesting >= maxNesting)
		return pending(evaluation, call, "comptime calls are compiled inside one another deeper than the comptime host goes");

	doir.core.lowering.KeyEntry[maxComptimeSpecKeys] specKeys;
	size_t specCount = 0;
	ulong[16] runtimeArgs;
	size_t runtimeArgCount = 0;
	if (!splitCallArguments(evaluation, call, routine, values, specKeys[], specCount, runtimeArgs[], runtimeArgCount))
		return policy == FailurePolicy.reportErrors ? doir.core.host.HookResult.failed
			: pending(evaluation, call, "the comptime host could not bind this call's arguments");

	ComptimeSession session;
	session.evaluation = &evaluation;
	session.rootCall = call;
	session.profile = doir.core.regalloc.mizuRegisterProfile(0);
	session.runtime.compileCallback = &lazyCompileSlot;
	session.runtime.compileContext = &session;
	session.runtime.statementCallback = &dispatchStatementHook;
	session.runtime.statementContext = &session;
	immutable seconds = host.timeout > 0 ? host.timeout : guessTimeout(host.programBytes);
	session.runtime.deadline = bc.thread.monotonicNanoseconds() + cast(ulong) (seconds * 1e9);
	scope(exit) freeSession(session);

	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	immutable rootSlot = registerSlot(session, routine, specKeys[0 .. specCount]);
	if (rootSlot == fp.pointer.notFound) return refused(evaluation);

	++host.nesting;
	immutable compiled = compileSlot(session, rootSlot);
	--host.nesting;
	if (!compiled) {
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		if (policy == FailurePolicy.reportErrors)
			return session.compilePending ? doir.core.host.HookResult.pending : doir.core.host.HookResult.failed;
		dropDiagnostics(evaluation, reported);
		return pending(evaluation, call, "the comptime host cannot compile this call's body yet");
	}

	ulong rawResult;
	rawResult = 0;
	++host.nesting;
	immutable ran = doir.core.backends.mizu.executeSlot(session.runtime, rootSlot, runtimeArgs[0 .. runtimeArgCount], rawResult);
	--host.nesting;

	if (session.hookPending || session.runtime.hookPending)
		return pending(evaluation, call, "a HostServices or compiler builtin called during comptime execution is not implemented yet");
	++host.runs;
	if (session.hookFailed) return doir.core.host.HookResult.failed;
	if (!ran) {
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		if (session.runtime.lastTrapCode != mizu.opcode.TrapCode.none)
			return reportTrap(evaluation, call, session.runtime.lastTrapCode, seconds);
		if (policy == FailurePolicy.reportErrors) return doir.core.host.HookResult.failed;
		dropDiagnostics(evaluation, reported);
		return pending(evaluation, call, "the comptime host could not run a helper called by this body yet");
	}
	return writeReturnValue(evaluation, returnKind, rawResult, result);
}


// --- internal session state --------------------------------------------------

private enum ReturnCategory : ubyte {
	unsupported,
	void_,
	number,
	entity,
	bytes,
}

private struct ReturnKind {
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	ReturnCategory category = ReturnCategory.unsupported;
}

private struct SlotEntry {
	ecrs.registry.EntityId routine = ecrs.registry.invalidEntity;
	doir.core.lowering.KeyEntry[maxComptimeSpecKeys] keys;
	size_t keyCount = 0;
	doir.core.lowering.LoweredFunction lowered;
	doir.core.regalloc.AllocationResult allocation;
	doir.core.backends.mizu.MizuFunction compiled;
	bool built = false;
}

private struct ComptimeSession {
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId rootCall = ecrs.registry.invalidEntity;
	doir.core.regalloc.RegisterProfile profile;
	doir.core.backends.mizu.MizuRuntime runtime;
	fp.dynarray.DynamicArray!SlotEntry slots;
	const(doir.core.lowering.LoweredFunction)* compilingLowered = null;
	bool compilePending = false;
	bool hookFailed = false;
	bool hookPending = false;
}

private struct ResultTypeContext {
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId resultType = ecrs.registry.invalidEntity;
}

private void freeSession(ref ComptimeSession session) {
	auto evaluation = session.evaluation;
	if (evaluation !is null && evaluation.store !is null) {
		foreach (ref entry; fp.dynarray.slice(session.slots)) {
			doir.core.backends.mizu.free(entry.compiled);
			doir.core.regalloc.free(entry.allocation);
			doir.core.lowering.free(*evaluation.store, entry.lowered);
		}
	}
	fp.dynarray.free(session.slots);
	doir.core.backends.mizu.free(session.runtime);
}


// --- slot management and compilation -----------------------------------------

private bool keysEqual(const(doir.core.lowering.KeyEntry)[] first, const(doir.core.lowering.KeyEntry)[] second) {
	if (first.length != second.length) return false;
	foreach (i; 0 .. first.length) {
		if (first[i].parameter != second[i].parameter || first[i].value.kind != second[i].value.kind
			|| first[i].value.entity != second[i].value.entity || first[i].value.bits != second[i].value.bits)
			return false;
	}
	return true;
}

private size_t registerSlot(ref ComptimeSession session, ecrs.registry.EntityId routine, const(doir.core.lowering.KeyEntry)[] keys) {
	if (keys.length > maxComptimeSpecKeys) return fp.pointer.notFound;
	foreach (i, ref existing; fp.dynarray.slice(session.slots)) {
		if (existing.routine == routine && keysEqual(existing.keys[0 .. existing.keyCount], keys))
			return i;
	}
	SlotEntry entry;
	entry.routine = routine;
	entry.keyCount = keys.length;
	foreach (i, item; keys) entry.keys[i] = item;
	immutable index = fp.dynarray.size(session.slots);
	if (!fp.dynarray.pushBack(session.slots, entry)) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(session.runtime.slots, cast(mizu.opcode.Opcode*) null)) return fp.pointer.notFound;
	return index;
}

private bool compileSlot(ref ComptimeSession session, size_t slotIndex) {
	if (slotIndex >= fp.dynarray.size(session.slots)) return false;
	if (session.slots[slotIndex].built) return true;
	auto evaluation = session.evaluation;
	// Isolate temporary detached lowered IR from the outer query's CreatedEntities and WriteLog.
	immutable savedCreateHook = evaluation.createHook;
	doir.core.evaluation.WriteLog* savedWrites = null;
	std.algorithm.mutation.swap(savedWrites, evaluation.writes);
	const(doir.core.lowering.LoweredFunction)* savedLowered = null;
	savedLowered = session.compilingLowered;
	evaluation.createHook = null;
	scope(exit) {
		evaluation.createHook = savedCreateHook;
		std.algorithm.mutation.swap(savedWrites, evaluation.writes);
		session.compilingLowered = savedLowered;
	}

	immutable routine = session.slots[slotIndex].routine;
	doir.core.lowering.KeyEntry[maxComptimeSpecKeys] specKeys = session.slots[slotIndex].keys;
	immutable keyCount = session.slots[slotIndex].keyCount;

	doir.core.lowering.LoweredFunction loweredIr;
	immutable lowered = doir.core.lowering.lowerFunction(*evaluation, routine, specKeys[0 .. keyCount], loweredIr, ecrs.registry.invalidEntity, null, doir.core.lowering.LowerMode.comptime);
	if (lowered != doir.core.lowering.Lowered.done) {
		doir.core.lowering.free(*evaluation.store, loweredIr);
		session.compilePending = lowered == doir.core.lowering.Lowered.pending;
		return false;
	}
	doir.core.regalloc.AllocationResult allocation;
	if (!doir.core.regalloc.allocate(*evaluation, loweredIr, session.profile, allocation, doir.core.regalloc.ComponentWrite.writeStore)) {
		doir.core.regalloc.free(allocation);
		doir.core.lowering.free(*evaluation.store, loweredIr);
		return false;
	}
	// Keep `loweredIr`, `allocation`, and `compiled` pinned on the stack while `resolveCalleeSlot` may grow `session.slots`.
	session.compilingLowered = &loweredIr;
	doir.core.backends.mizu.MizuFunction compiled;
	if (!doir.core.backends.mizu.compileFunction(*evaluation, loweredIr, allocation, session.profile, session.runtime, &resolveCalleeSlot, &session, compiled)) {
		doir.core.backends.mizu.free(compiled);
		doir.core.regalloc.free(allocation);
		doir.core.lowering.free(*evaluation.store, loweredIr);
		return false;
	}
	auto entry = &session.slots[slotIndex];
	entry.lowered = loweredIr;
	entry.allocation = allocation;
	entry.compiled = compiled;
	entry.built = true;
	session.runtime.slots[slotIndex] = doir.core.backends.mizu.entryOf(entry.compiled);
	return true;
}

// wrapper: `MizuRuntime.compileCallback` for lazy compilation of direct callees
private bool lazyCompileSlot(void* rawSession, size_t slotIndex) {
	auto session = cast(ComptimeSession*) rawSession;
	return session !is null && compileSlot(*session, slotIndex);
}

// wrapper: `doir.core.regalloc.SlotResolver` for `doir.core.backends.mizu.compileFunction`
private size_t resolveCalleeSlot(void* rawSession, ecrs.registry.EntityId callSite) {
	auto session = cast(ComptimeSession*) rawSession;
	if (session is null || session.compilingLowered is null)
		return fp.pointer.notFound;
	const current = session.compilingLowered;
	foreach (ref calleeRef; fp.dynarray.slice(current.callees)) {
		if (calleeRef.callSite != callSite) continue;
		const keySlice = fp.dynarray.slice(current.calleeKeys)[calleeRef.keyStart .. calleeRef.keyStart + calleeRef.keyCount];
		return registerSlot(*session, calleeRef.routine, keySlice);
	}
	return fp.pointer.notFound;
}


// --- statement hook dispatch -------------------------------------------------

// wrapper: `Evaluation.typeHook` resolving formal type parameters for `statementCallback`
private ecrs.registry.EntityId resolveSiteResultType(void* raw, ecrs.registry.EntityId type) {
	auto context = cast(ResultTypeContext*) raw;
	if (type != context.resultType && doir.core.types.shapeOf(*context.evaluation.store, type) == doir.core.types.Shape.none)
		return context.resultType;
	return type;
}

// wrapper: `MizuRuntime.statementCallback` dispatching `compiler.*` and `HostServices` calls with live Mizu operands
private bool dispatchStatementHook(void* rawSession, ecrs.registry.EntityId statement, const(ulong)* argBits, size_t argCount, ref ulong resultBits, ref bool isPending) @trusted {
	auto session = cast(ComptimeSession*) rawSession;
	if (session is null) return false;
	auto evaluation = session.evaluation;
	auto store = evaluation.store;

	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length != argCount || argCount > doir.core.backends.mizu.maxHookArguments) {
		session.hookFailed = true;
		return false;
	}

	doir.core.components.semantics.Comptime[doir.core.backends.mizu.maxHookArguments] arguments;
	foreach (i, operand; operands)
		arguments[i] = reconstructOperand(*evaluation, operand, argBits[i]);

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

	doir.core.components.semantics.Comptime folded;
	final switch (doir.core.folding.foldCallWith(*evaluation, realSite, callTarget, arguments[0 .. argCount], folded)) {
		case doir.core.folding.Folding.folded:
			if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
				isPending = true;
				session.hookPending = true;
				return false;
			}
			resultBits = folded.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) folded.entity : folded.bits;
			return true;
		case doir.core.folding.Folding.pending:
			isPending = true;
			session.hookPending = true;
			return false;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed:
			session.hookFailed = true;
			return false;
	}
}

private doir.core.components.semantics.Comptime reconstructOperand(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId operand, ulong bits) {
	auto store = evaluation.store;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand))
		return *constant;
	immutable type = declaredTypeOf(evaluation, operand);
	if (isEntityType(evaluation, type))
		return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
	if (isBytePointerType(evaluation, type))
		return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.bytes);
	immutable kind = kindOf(evaluation, type);
	immutable masked = kind == doir.core.components.semantics.ComptimeKind.float_ ? bits : bits & maskOf(evaluation, type);
	return doir.core.components.semantics.Comptime([type], masked, kind);
}


// --- argument binding and type helpers ---------------------------------------

private bool splitCallArguments(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, doir.core.lowering.KeyEntry[] specKeys, ref size_t specCount, ulong[] runtimeArgs, ref size_t runtimeArgCount) {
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
		if (mustSpecializeTopParam(evaluation, paramType)) {
			if (specCount >= specKeys.length) return false;
			specKeys[specCount++] = doir.core.lowering.KeyEntry([parameter], boundValue);
		} else {
			if (runtimeArgCount >= runtimeArgs.length) return false;
			runtimeArgs[runtimeArgCount++] = boundValue.kind == doir.core.components.semantics.ComptimeKind.entity ? cast(ulong) boundValue.entity : boundValue.bits;
		}
	}
	if (nextValue != values.length) return false;
	return bindDeducedParams(evaluation, call, fnType, formal, boundTypes[], specKeys, specCount);
}

private bool bindDeducedParams(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId fnType, const(ecrs.registry.EntityId)[] formal, const(ecrs.registry.EntityId)[] boundTypes, doir.core.lowering.KeyEntry[] specKeys, ref size_t specCount) {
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

private bool mustSpecializeTopParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId paramType) {
	if (paramType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, paramType) == doir.core.types.Shape.function_) return true;
	return (doir.core.types.flagsAt(evaluation, paramType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
}

private ReturnKind returnKindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine) {
	ecrs.registry.EntityId type = declaredTypeOf(evaluation, call);
	if (type == ecrs.registry.invalidEntity) {
		immutable routineType = declaredTypeOf(evaluation, routine);
		if (routineType != ecrs.registry.invalidEntity) {
			const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, routineType);
			if (returned !is null) type = doir.core.types.through(*evaluation.store, returned.type);
		}
	}
	if (type == ecrs.registry.invalidEntity) return ReturnKind.init;
	if (type == doir.core.resolution.builtinNamed(evaluation, "void"))
		return ReturnKind(type, ReturnCategory.void_);
	if (isEntityType(evaluation, type))
		return ReturnKind(type, ReturnCategory.entity);
	if (isBytePointerType(evaluation, type))
		return ReturnKind(type, ReturnCategory.bytes);
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.base)
		return ReturnKind.init;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition is null || definition.size == 0 || definition.size > 64)
		return ReturnKind.init;
	return ReturnKind(type, ReturnCategory.number);
}

private doir.core.host.HookResult writeReturnValue(ref doir.core.evaluation.Evaluation evaluation, ReturnKind returnKind, ulong rawResult, ref doir.core.components.semantics.Comptime result) {
	final switch (returnKind.category) {
		case ReturnCategory.unsupported:
			return doir.core.host.HookResult.pending;
		case ReturnCategory.void_:
			result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none);
			return doir.core.host.HookResult.done;
		case ReturnCategory.entity:
			result = doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) rawResult], 0, doir.core.components.semantics.ComptimeKind.entity);
			return doir.core.host.HookResult.done;
		case ReturnCategory.bytes:
			result = doir.core.components.semantics.Comptime([returnKind.type], rawResult, doir.core.components.semantics.ComptimeKind.bytes);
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
	immutable isNumber = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_;
	if (isNumber && value.entity != ecrs.registry.invalidEntity)
		return doir.core.types.through(*evaluation.store, value.entity);
	return fallback;
}

private bool isEntityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	char[128] builtinBuffer;
	char[256] stdBuffer;
	return type == doir.core.resolution.builtinNamed(evaluation, "type")
		|| doir.core.profile.builtinPath(evaluation, type, builtinBuffer) == "entity"
		|| doir.core.folding.stdPath(evaluation, type, stdBuffer) == "meta.entity";
}

private bool isBytePointerType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.pointer) return false;
	const pointerComp = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*evaluation.store, type);
	if (pointerComp is null) return false;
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

private doir.core.host.HookResult reportTrap(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, mizu.opcode.TrapCode code, double seconds) {
	if (code == mizu.opcode.TrapCode.timedOut) {
		auto message = fp.string.joined("IL-Steps: this comptime evaluation ran past its time limit, ", seconds, " s, so it was stopped");
		if (message.isNull) return refused(evaluation);
		scope(exit) fp.string.free(message.get);
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, fp.string.slice(message.get), timeoutHint);
		return doir.core.host.HookResult.failed;
	}
	const(char)[] message = "UB: this comptime evaluation did what is undefined at run time, which is an error at comptime";
	const(char)[] hint = "check the values this call is given";
	if (code == mizu.opcode.TrapCode.stackOverflow) {
		message = "IL-Memory: this comptime evaluation needs more stack than the comptime host has";
		hint = "use less stack at comptime, such as fewer or smaller `std.stack` cells";
	} else if (code == mizu.opcode.TrapCode.divisionByZero) message = "UB: this comptime evaluation divides by zero";
	else if (code == mizu.opcode.TrapCode.signedOverflow) message = "N-Overflow: this comptime evaluation's signed division overflows";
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
