/// The core's semantics: what a declaration means, worked out once, in lexical order (`roadmap.md` Phase 5, Principle 10).
/// `evaluate` is the entry point for one declaration; DOIR's queries call it and record its read log as their `Reads`.
/// The rules it applies, and the tags of the rules it decides in full, grow phase by phase; a question it cannot answer yet is left `pending`, neither accepted nor rejected.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// immutable x = doir.core.builders.pushDeclaration(root, doir.core.strings.StringId(1));
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(evaluate(evaluation, x, null));
/// ---
module doir.core.semantics;

static import doir.core.evaluation;
static import doir.core.resolution;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// The rule tags whose every case the core decides, for `tests/conformance.py --profile core`; a reject case for any other tag that the core passes is pending.
/// The parser decides `I-Language`, since no frontend is registered; resolution decides the rules of names, aliases and pastes.
static immutable string[] decidedTags = ["I-Language", "R-Unqual", "R-Qual", "R-Param", "R-Merge", "A-Res", "WF-Unique", "I-Paste"];

// What a declaration means; false if that cannot be worked out, reported.
private bool evaluateDeclaration(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	if (!doir.core.resolution.resolveDeclaration(evaluation, declaration, log)) return false;
	doir.core.evaluation.pending(evaluation, declaration, "the core resolves this declaration's names but does not yet evaluate it");
	return true;
}

/// Works out what `declaration` means, once: an answered declaration is answered at once, and one that failed fails again without a second report.
/// The entities it reads go into `log` unless it is null.
/// Returns false if it has no meaning, reported in `evaluation.diagnostics`, or if an allocation was refused, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.evaluation.ReadLog log;
/// scope(exit) doir.core.evaluation.free(log);
/// immutable e = ecrs.context.addEntity(store);
/// assert(evaluate(evaluation, e, &log) && log.entities[0] == e);
/// ---
bool evaluate(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	final switch (doir.core.evaluation.begin(evaluation, declaration, doir.core.evaluation.Question.value)) {
		case doir.core.evaluation.Begun.answered: return true;
		case doir.core.evaluation.Begun.failed: return false;
		case doir.core.evaluation.Begun.started: break;
	}
	immutable answered = doir.core.evaluation.read(evaluation, log, declaration) && evaluateDeclaration(evaluation, declaration, log);
	doir.core.evaluation.end(evaluation, declaration, doir.core.evaluation.Question.value, answered);
	return answered;
}
