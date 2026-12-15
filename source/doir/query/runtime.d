/// DOIR query runtime: re-exports generic runtime operations from `ecrs.query.runtime` and wires DOIR diagnostic storage, replay, and `Q-Cycle`/`IL-Chain` formatting through `ecrs.query.ReportHooks`.
module doir.query.runtime;

static import bc.platform;
static import bc.spinlock;
static import core.atomic;
static import diagnose;
static import doir.components.query;
static import doir.core.diagnostics;
static import doir.engine.locations;
import doir.query.types : QueryEngine;
static import ecrs.context;
static import ecrs.query.runtime;
public import ecrs.query.runtime : beginRevision, changedAt, Changes, changesSince, compact, createEntity, currentQuery, fail, hashComponent, markChanged, markReadersStale, OutputUniqueness, produce, read, recordOutput, removeOwnedComponent, renumber, runsNoQuery;
static import ecrs.query.types;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;


@nogc nothrow:


// --- diagnostics and report hooks --------------------------------------------

/// How to fix a `Q-Cycle` chain, the closing note of its report.
package(doir) enum cycleHint = "each query in the chain needs the next; break the loop by removing one of those dependencies, such as an import that leads back to its own file";

/// How to fix demands nested past the depth limit, the closing note of its report.
package(doir) enum depthHint = "nest these declarations or imports less deeply, or raise the engine's depth limit";

/// Report-replay callbacks registered on every DOIR `QueryEngine`, connecting `ecrs.query` to `doir.components.query.QueryDiagnostics` and `diagnose.Manager`.
package(doir.query) immutable ecrs.query.types.ReportHooks doirReportHooks = ecrs.query.types.ReportHooks(
	&attachDoirDiagnostics,
	&hasDoirDiagnostics,
	&clearDoirDiagnostics,
	&emitDoirDiagnostics,
	&recordDoirEngineError,
);

/// Copies `diagnostic` to `engine.diagnostics`, the hint annotating `subject`, or as the closing note if unlocated.
/// Refusal drops it and sets `engine.refused` without failing any query.
package(doir.query) bool sendToManager(ref QueryEngine engine, ref const doir.core.diagnostics.Diagnostic diagnostic) {
	if (engine.diagnostics is null) return true;
	assert(fp.string.size(diagnostic.message) > 0, "a diagnostic with no message");
	diagnose.Diagnostic output;
	output.kind = diagnostic.kind;
	output.code = doir.core.diagnostics.ruleCode(fp.string.slice(diagnostic.message));
	auto location = doir.engine.locations.locate(*engine.store, diagnostic.subject);
	if (!location.isNull) output.location = diagnose.Location(location.get);
	auto message = fp.string.clone(fp.string.slice(diagnostic.message));
	bool ok = !message.isNull;
	if (ok) output.message = message.get;
	if (ok && !diagnostic.hint.isNull) {
		auto hint = fp.string.clone(fp.string.slice(diagnostic.hint));
		if (hint.isNull) ok = false;
		else if (location.isNull) output.note = hint.get;
		else {
			auto annotation = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(null, location.get.start, location.get.end)), diagnose.Ansi.magenta, hint.get);
			ok = diagnose.pushAnnotationAtStart(output, annotation);
		}
	}
	foreach (ref entry; fp.dynarray.slice(diagnostic.annotations)) {
		if (!ok || location.isNull) break;
		auto where = doir.engine.locations.locate(*engine.store, entry.target);
		if (where.isNull) continue;
		auto text = fp.string.clone(fp.string.slice(entry.message));
		if (text.isNull) {
			ok = false;
			break;
		}
		auto annotationFile = where.get.file == location.get.file ? null : where.get.file;
		auto annotation = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(annotationFile, where.get.start, where.get.end)), diagnose.Ansi.magenta, text.get);
		ok = fp.dynarray.pushBack(output.annotations, annotation);
	}
	if (ok) {
		assert(location.isNull || diagnostic.hint.isNull || fp.dynarray.size(output.annotations) >= 1, "a located diagnostic that lost its hint's annotation");
		bc.spinlock.lockForWriting(engine.diagnosticsLock);
		immutable pushed = diagnose.push(*engine.diagnostics, output) !is null;
		bc.spinlock.unlockForWriting(engine.diagnosticsLock);
		if (pushed) return true;
	} else {
		diagnose.free(output);
	}
	core.atomic.atomicStore(bc.platform.asShared(engine.refused), true);
	return false;
}

/// Emits every diagnostic stored in `QueryDiagnostics` on `queryEntity` directly into `engine.diagnostics`.
/// Returns false on allocation refusal.
package(doir) bool emitQueryDiagnostics(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (queryEntity == ecrs.registry.invalidEntity || engine.diagnostics is null) return true;
	const stored = ecrs.context.findComponent!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity);
	if (stored is null) return true;
	foreach (ref diagnostic; fp.dynarray.slice(stored.items))
		if (!sendToManager(engine, diagnostic)) return false;
	return true;
}

/// Stores `diagnostic`, taken over, on the running query, or outside one reports and frees it.
/// A refusal frees it and fails the running queries.
package(doir.query) bool recordDiagnostic(ref QueryEngine engine, doir.core.diagnostics.Diagnostic diagnostic) {
	assert(!diagnostic.message.isNull, "recording a diagnostic with no message");
	immutable queryEntity = currentQuery(engine);
	if (queryEntity == ecrs.registry.invalidEntity) {
		immutable emitted = sendToManager(engine, diagnostic);
		doir.core.diagnostics.free(diagnostic);
		return emitted;
	}
	if (fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity).items, diagnostic)) return true;
	fail(engine);
	return false;
}

/// Reports a diagnostic about `subject` (`ecrs.registry.invalidEntity` for none), with `hint` saying how to fix it, drawn as an annotation at `subject`, and an annotation at each of the `related` entities.
/// A `subject` without a location gets the hint as its closing note instead (`AGENTS.md`, Diagnostics).
/// Inside a query it is stored on the running query entity and reported again whenever that memo is reused in a later revision, so a cached answer reports what a fresh one does; outside any query it goes straight to `engine.diagnostics`.
/// Returns false on a refused allocation, which loses the diagnostic and fails the running queries (`fail`).
///
/// Params:
///   engine = Target DOIR query engine.
///   subject = Entity the diagnostic pertains to, or `ecrs.registry.invalidEntity`.
///   kind = Diagnostic severity.
///   message = Diagnostic message text.
///   hint = Actionable hint or note text.
///   related = Optional secondary entity annotations.
///
/// Returns: True if recorded or emitted, false on allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.query;
/// static import fp.dynarray;
/// static import fp.string;
/// static import ecrs.context;
/// static import diagnose;
/// struct Warn {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow {
/// 		if (!report(engine, ecrs.registry.invalidEntity, diagnose.Kind.warning, "careful", "be less careless")) return 0;
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// engine.diagnostics = &manager;
/// assert(*query!Warn(engine, 1) == 1);
/// assert(fp.dynarray.size(manager.diagnostics) == 1);
/// assert(fp.string.slice(manager.diagnostics[0].note) == "be less careless");
/// ---
bool report(ref QueryEngine engine, ecrs.registry.EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	auto diagnostic = doir.core.diagnostics.create(subject, kind, message, hint, related);
	if (!diagnostic.isNull) return recordDiagnostic(engine, diagnostic.get);
	fail(engine);
	return false;
}


// --- helpers -----------------------------------------------------------------

// wrapper: ReportHooks.attachOwn callback attaching QueryDiagnostics to spare query entities
private bool attachDoirDiagnostics(ref ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow {
	return ecrs.context.addComponent!(doir.components.query.QueryDiagnostics)(store, queryEntity) !is null;
}

private bool hasDoirDiagnostics(ref const ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow {
	return fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(store, queryEntity).items) != 0;
}

private void clearDoirDiagnostics(ref ecrs.query.types.QueryEngine coreEngine, ecrs.registry.EntityId queryEntity) @nogc nothrow {
	auto diagnostics = &ecrs.context.getForWriting!(doir.components.query.QueryDiagnostics)(*coreEngine.store, queryEntity);
	foreach (ref diagnostic; fp.dynarray.slice(diagnostics.items)) doir.core.diagnostics.free(diagnostic);
	fp.dynarray.clear(diagnostics.items);
}

private void emitDoirDiagnostics(ref ecrs.query.types.QueryEngine coreEngine, ecrs.registry.EntityId queryEntity) @nogc nothrow {
	auto engine = &ecrs.query.types.hostEngine!QueryEngine(coreEngine);
	auto list = fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(*coreEngine.store, queryEntity).items);
	foreach (ref diagnostic; list) cast(void) sendToManager(*engine, diagnostic);
}

private bool recordDoirEngineError(ref ecrs.query.types.QueryEngine coreEngine, ecrs.query.types.EngineErrorKind kind, const(char)[] detail) @nogc nothrow {
	auto engine = &ecrs.query.types.hostEngine!QueryEngine(coreEngine);
	fp.string.String message;
	const(char)[] hintText;
	bool built = false;
	final switch (kind) {
		case ecrs.query.types.EngineErrorKind.cycle:
			built = fp.string.concatenate(message, "Q-Cycle: a query needs its own answer: ")
				&& fp.string.concatenate(message, detail);
			hintText = cycleHint;
			break;
		case ecrs.query.types.EngineErrorKind.runningEffect:
			built = fp.string.concatenate(message, "Q-Cycle: a read needs an effect of a query that is still running: ")
				&& fp.string.concatenate(message, detail);
			hintText = cycleHint;
			break;
		case ecrs.query.types.EngineErrorKind.depthLimit:
			auto formatted = fp.string.format("IL-Chain: queries nest deeper than the limit of %llu at ", cast(ulong) coreEngine.depthLimit);
			if (!formatted.isNull) {
				message = formatted.get;
				built = fp.string.concatenate(message, detail);
			}
			hintText = depthHint;
			break;
	}
	if (!built) {
		fp.string.free(message);
		return false;
	}
	auto copiedHint = fp.string.clone(hintText);
	if (copiedHint.isNull) {
		fp.string.free(message);
		return false;
	}
	return recordDiagnostic(*engine, doir.core.diagnostics.Diagnostic([ecrs.registry.invalidEntity], diagnose.Kind.error, message, copiedHint.get));
}
