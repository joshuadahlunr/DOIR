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

static import ecrs.context;

static import doir.core.bootstrap;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.types;
static import doir.core.typing;
static import doir.core.components.ast;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// The rule tags whose every case the core decides, for `tests/conformance.py --profile core`; a reject case for any other tag that the core passes is pending.
/// The parser decides `I-Language`, since no frontend is registered; resolution decides the rules of names, aliases and pastes.
static immutable string[] decidedTags = ["I-Language", "R-Unqual", "R-Qual", "R-Param", "R-Merge", "A-Res", "WF-Unique", "I-Paste", "Q-Cycle", "TF-Self", "V-Literal", "S-Assign", "S-Numeric", "TF-Construct", "D-Deduce", "D-Return", "D-Assert", "F-Default", "P-Core"];

// Whether `declaration` means no more than its resolved names and folded types say: a namespace, a type, an alias, a function type, a prototype or a field.
private bool decidedByResolution(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration) {
	auto store = evaluation.store;
	immutable flags = doir.core.types.flagsAt(evaluation, declaration, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Namespace) != 0 || ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, declaration)) return true;
	immutable shape = doir.core.types.shapeOf(*store, declaration);
	if (shape == doir.core.types.Shape.aggregate || shape == doir.core.types.Shape.function_) return !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration);
	if ((flags & doir.core.components.ast.Flags.Valueless) == 0) return false;
	// A valueless declaration of a function type is a prototype (I-Extern); one in a type definition, a field.
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	return (type !is null && doir.core.types.shapeOf(*store, type.type) == doir.core.types.Shape.function_)
		|| (parent !is null && doir.core.types.shapeOf(*store, parent.parent) == doir.core.types.Shape.aggregate);
}

// What a declaration means; false if that cannot be worked out, reported.
private bool evaluateDeclaration(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	if (!doir.core.resolution.resolveDeclaration(evaluation, declaration, log) || !doir.core.bootstrap.reserveBuiltinType(evaluation, declaration)) return false;
	if (!doir.core.profile.allowed(evaluation, declaration)) return false;
	final switch (doir.core.bootstrap.fold(evaluation, declaration, log)) {
		case doir.core.bootstrap.Folded.folded: return true;
		case doir.core.bootstrap.Folded.failed: return false;
		case doir.core.bootstrap.Folded.pending:
			doir.core.evaluation.pending(evaluation, declaration, "an argument of this bootstrap call is not a constant the core folds yet");
			return true;
		case doir.core.bootstrap.Folded.notBootstrap: break;
	}
	final switch (doir.core.typing.typeLiteral(evaluation, declaration)) {
		case doir.core.typing.Typed.typed: return true;
		case doir.core.typing.Typed.failed: return false;
		case doir.core.typing.Typed.pending:
			doir.core.evaluation.pending(evaluation, declaration, "the type of this literal is not resolved yet");
			return true;
		case doir.core.typing.Typed.notACall: break;
	}
	final switch (doir.core.typing.typeCall(evaluation, declaration, log)) {
		case doir.core.typing.Typed.typed:
			final switch (doir.core.folding.fold(evaluation, declaration)) {
				case doir.core.folding.Folding.folded: return true;
				case doir.core.folding.Folding.failed: return false;
				case doir.core.folding.Folding.notACall, doir.core.folding.Folding.pending:
					// A call that does not fold here is run by a comptime host or as code (roadmap.md Phases 7 and 8).
					doir.core.evaluation.pending(evaluation, declaration, "the call is typed, but running it needs a comptime host or code generation");
					return true;
			}
		case doir.core.typing.Typed.failed: return false;
		case doir.core.typing.Typed.pending:
			doir.core.evaluation.pending(evaluation, declaration, "the core cannot type this call yet");
			return true;
		case doir.core.typing.Typed.notACall: break;
	}
	if (!decidedByResolution(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "the core resolves this declaration but does not yet evaluate its value");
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
	// A type's layout is asked once it is answered, so one containing itself is a Q-Cycle of layouts, not of values (S-Field).
	if (answered && doir.core.types.shapeOf(*evaluation.store, declaration) == doir.core.types.Shape.aggregate) return !doir.core.types.layoutOf(evaluation, declaration).isNull;
	return answered;
}
