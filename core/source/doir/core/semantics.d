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
/// immutable declaration = doir.core.builders.pushDeclaration(root, doir.core.strings.StringId(1));
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(evaluate(evaluation, declaration, null));
/// ---
module doir.core.semantics;

static import diagnose;
static import doir.core.bootstrap;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.typing;
static import ecrs.context;
static import ecrs.registry;

@nogc nothrow:

/// The rule tags whose every case the core decides, for `tests/conformance.py --profile core`; a reject case for any other tag that the core passes is pending.
/// The parser decides `I-Language`, since no frontend is registered; resolution decides the rules of names, aliases and pastes.
static immutable string[] decidedTags = ["I-Language", "R-Unqual", "R-Qual", "R-Param", "R-Merge", "A-Res", "WF-Unique", "I-Paste", "I-Import", "I-Export", "I-ExportPath", "I-ExportNS", "M-Freeze", "Q-Cycle", "TF-Self", "V-Literal", "S-Assign", "S-Numeric", "TF-Construct", "D-Deduce", "D-Return", "D-Assert", "F-Default", "P-Core", "M-SymbolName", "TF-Overload", "FP-Address"];

// Whether `declaration` needs no further evaluation beyond resolution and typing (namespace, type, alias, prototype, field, parameter, or constructed pointer).
private bool decidedByResolution(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	immutable flags = doir.core.types.flagsAt(evaluation, declaration, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Namespace) != 0 || ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, declaration)) return true;
	immutable shape = doir.core.types.shapeOf(*store, declaration);
	// A pointer the core constructed (M-Ctor) is a type with no value to evaluate, as an aggregate or function type is.
	if (shape == doir.core.types.Shape.aggregate || shape == doir.core.types.Shape.function_ || shape == doir.core.types.Shape.pointer) return !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration);
	// A block's or function's value is itself; its lines are evaluated where it is spliced or per call (B-Inline, C-FnType).
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	if (declared !is null && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, declaration)) {
		immutable type = doir.core.types.through(*store, declared.type);
		if (type == doir.core.resolution.builtinNamed(evaluation, "block") || doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.function_) return true;
	}
	if ((flags & doir.core.components.ast.Flags.Valueless) == 0) return false;
	// A valueless declaration of a function type is a prototype (I-Extern); one in a type definition, a field; one in a function type, a parameter.
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	immutable enclosing = parent is null ? doir.core.types.Shape.none : doir.core.types.shapeOf(*store, parent.parent);
	return (type !is null && doir.core.types.shapeOf(*store, type.type) == doir.core.types.Shape.function_)
		|| enclosing == doir.core.types.Shape.aggregate || enclosing == doir.core.types.Shape.function_;
}

private enum ValueRefStatus : ubyte { notReference, done, failed }

// Evaluates a value-copy declaration `x : T = y` (`LookupValue`), propagating `Comptime` or `Runtime` and checking `S-Assign`.
private ValueRefStatus evaluateLookupValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	const refVal = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, declaration);
	if (refVal is null) return ValueRefStatus.notReference;
	if (doir.core.folding.isPerCall(evaluation, declaration)) return ValueRefStatus.done;
	immutable targetFound = doir.core.resolution.lookup(evaluation, declaration, refVal.name, log);
	if (targetFound.outcome == doir.core.resolution.Outcome.failed) return ValueRefStatus.failed;
	if (targetFound.outcome != doir.core.resolution.Outcome.found) {
		doir.core.evaluation.pending(evaluation, declaration, "this value reference names something not yet resolved");
		return ValueRefStatus.done;
	}
	immutable target = doir.core.types.demandThrough(evaluation, targetFound.entity);
	const destDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	const targetDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
	ecrs.registry.EntityId destType = destDecl is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, destDecl.type);
	immutable targetType = targetDecl is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, targetDecl.type);
	if (destType == ecrs.registry.invalidEntity && targetType != ecrs.registry.invalidEntity) {
		const written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
		if (written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
			if (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, declaration, doir.core.components.ast.TypeOf([targetType]))
				|| !doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, declaration)) {
				evaluation.refused = true;
				return ValueRefStatus.failed;
			}
			destType = targetType;
		}
	} else if (destType != ecrs.registry.invalidEntity && targetType != ecrs.registry.invalidEntity
		&& !doir.core.types.equivalent(evaluation, destType, targetType)) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "S-Assign: this binding's value does not match its declared type", "declare the binding with a matching type or convert the value explicitly");
		return ValueRefStatus.failed;
	}
	const folded = doir.core.folding.valueOf(evaluation, target);
	if (!folded.isNull) {
		doir.core.components.semantics.Comptime copied = folded.get;
		if ((copied.kind == doir.core.components.semantics.ComptimeKind.integer || copied.kind == doir.core.components.semantics.ComptimeKind.float_)
			&& destType != ecrs.registry.invalidEntity)
			copied = doir.core.components.semantics.Comptime([destType], copied.bits, copied.kind);
		if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, declaration, copied)
			|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, declaration)) {
			evaluation.refused = true;
			return ValueRefStatus.failed;
		}
		return ValueRefStatus.done;
	}
	if (evaluation.program != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, target)) {
		if (!ecrs.context.setComponent(*store, declaration, doir.core.components.semantics.Runtime.init)
			|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Runtime)(evaluation, declaration)) {
			evaluation.refused = true;
			return ValueRefStatus.failed;
		}
		return ValueRefStatus.done;
	}
	doir.core.evaluation.pending(evaluation, declaration, "the core resolves this value reference but does not yet know its value");
	return ValueRefStatus.done;
}

private bool foldTypedCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	final switch (doir.core.folding.fold(evaluation, declaration)) {
		case doir.core.folding.Folding.folded: return true;
		case doir.core.folding.Folding.failed: return false;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.pending:
			if (doir.core.folding.isPerCall(evaluation, declaration)) return true;
			if (doir.core.folding.isRuntimeCall(evaluation, declaration)) {
				if (ecrs.context.setComponent(*evaluation.store, declaration, doir.core.components.semantics.Runtime.init) && doir.core.evaluation.wrote!(doir.core.components.semantics.Runtime)(evaluation, declaration)) return true;
				evaluation.refused = true;
				return false;
			}
			doir.core.evaluation.pending(evaluation, declaration, "the call is typed, but running it needs a comptime host or code generation");
			return true;
	}
}

// What a declaration means; false if that cannot be worked out, reported.
private bool evaluateDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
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
		case doir.core.typing.Typed.perSpecialization:
			if (!doir.core.folding.isPerCall(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "this literal's type is a parameter of its function, typed per specialization");
			return true;
		case doir.core.typing.Typed.pending:
			doir.core.evaluation.pending(evaluation, declaration, "the type of this literal is not resolved yet");
			return true;
		case doir.core.typing.Typed.notACall: break;
	}
	final switch (doir.core.typing.typeCall(evaluation, declaration, log)) {
		case doir.core.typing.Typed.typed: return foldTypedCall(evaluation, declaration);
		case doir.core.typing.Typed.failed: return false;
		case doir.core.typing.Typed.perSpecialization:
			if (!doir.core.folding.isPerCall(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "this call is typed per specialization of its enclosing function");
			return true;
		case doir.core.typing.Typed.pending:
			doir.core.evaluation.pending(evaluation, declaration, "the core cannot type this call yet");
			return true;
		case doir.core.typing.Typed.notACall: break;
	}
	final switch (evaluateLookupValue(evaluation, declaration, log)) {
		case ValueRefStatus.done: return true;
		case ValueRefStatus.failed: return false;
		case ValueRefStatus.notReference: break;
	}
	if (!decidedByResolution(evaluation, declaration)) doir.core.evaluation.pending(evaluation, declaration, "the core resolves this declaration but does not yet evaluate its value");
	return true;
}

/// Works out what `declaration` means, once: an answered declaration is answered at once, and one that failed fails again without a second report.
/// The entities it reads go into `log` unless it is null.
/// Returns false if it has no meaning, reported in `evaluation.diagnostics`, or if an allocation was refused, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: True on success, or false on failure or allocation refusal.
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
/// immutable entity = ecrs.context.addEntity(store);
/// assert(evaluate(evaluation, entity, &log));
/// assert(log.entities[0] == entity);
/// ---
bool evaluate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	final switch (doir.core.evaluation.begin(evaluation, declaration, doir.core.evaluation.Question.value)) {
		case doir.core.evaluation.Begun.answered: return true;
		case doir.core.evaluation.Begun.failed: return false;
		case doir.core.evaluation.Begun.started: break;
	}
	immutable answered = doir.core.evaluation.read(evaluation, log, declaration) && evaluateDeclaration(evaluation, declaration, log);
	doir.core.evaluation.end(evaluation, declaration, doir.core.evaluation.Question.value, answered ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	// A type's layout is asked once it is answered, so one containing itself is a Q-Cycle of layouts, not of values (S-Field).
	if (answered && doir.core.types.shapeOf(*evaluation.store, declaration) == doir.core.types.Shape.aggregate) return !doir.core.types.layoutOf(evaluation, declaration).isNull;
	return answered;
}

@system unittest {
	static import doir.core.parse;
	static import doir.core.strings;
	static import fp.dynarray;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "w : u64 = 8\nu8 : type = compiler.base_type(w, w)\nx : u8 = 42\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nu64 : type\ncompiler : namespace = {\n\tbase_type : (s: u64, a: u64) -> type\n}\n").get.root;
	immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[1];
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "valid program produces no diagnostics");
}

@system unittest { // a pointer type the core constructs, and a parameter typing a call demands, are answered rather than left pending (M-Ctor, TF-FnType)
	static import doir.core.parse;
	static import doir.core.strings;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "p : type = compiler.pointer(word)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nword : type = {}\ncompiler : namespace = {\n\tpointer : (T: type) -> type\n\tkeep : (kept: type) -> type\n}\n").get.root;
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	immutable pointer = doir.core.types.through(store, ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0]);
	assert(doir.core.types.shapeOf(store, pointer) == doir.core.types.Shape.pointer, "p aliases the constructed pointer");
	assert(evaluate(evaluation, pointer, null), "the pointer evaluates");
	assert(evaluation.pendingAt == ecrs.registry.invalidEntity, "and nothing is pending");

	auto compiler = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[2];
	immutable keep = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, compiler).related[1];
	immutable keepType = doir.core.types.through(store, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, keep).type);
	immutable kept = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, keepType).related[0];
	assert(evaluate(evaluation, kept, null), "the parameter evaluates");
	assert(evaluation.pendingAt == ecrs.registry.invalidEntity, "a parameter is answered, as a field is");
}

@system unittest { // a program line calling a never-comptime function, or passing a runtime value, is runtime code, not pending; elsewhere it stays pending (C-Call, L-Entry)
	static import doir.core.components.semantics;
	static import doir.core.parse;
	static import doir.core.strings;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "w : u64 = 8\nu8 : type = compiler.base_type(w, w)\nf_t : type = (v: u8) -> u8\n_ : type = compiler.never_comptime(f_t)\nf : f_t\nk : (v: u8) -> u8\n"
		~ "x : u8 = 1\ny : u8 = f(x)\nz : u8 = k(y)\nc : u8 = k(x)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nu64 : type\ncompiler : namespace = {\n\tbase_type : (s: u64, a: u64) -> type\n\tnever_comptime : (T: type) -> type\n}\n").get.root;
	immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, builtin).related[1];
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.program = root;
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, builtin), "builtin level evaluates");
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => evaluate(state, declaration, null))(evaluation, root), "program level evaluates");
	auto lines = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related;
	assert(ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[7]), "a never-comptime callee runs as code");
	assert(ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[8]), "so does a call passing its runtime value");
	assert(!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, lines[9]), "a bodyless call of constants is not code");
	assert(evaluation.pendingAt == lines[9], "it waits for a comptime host");
}
