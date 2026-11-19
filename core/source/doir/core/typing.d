/// Typing a declaration's value (Part II §6, §8, §10): a literal fits the type its declaration writes (`V-Literal`), and a call agrees with what it calls.
///
/// A call's deduced parameters are never written at the call site; they are solved from the arguments and from the type the destination declares (`D-Deduce`), a `_` return being one more (`D-Return`), and one neither direction solves may be solved by the body's opening assertions (`D-Assert`).
/// A parameter whose type names an earlier `type` parameter takes that parameter's argument as its type, as `copy : (T: type, v: T) -> T` does.
/// Each argument must be of its parameter's type (`S-Struct`, `S-Numeric`), omitted trailing arguments come from their defaults (`F-Default`), the result must be of the destination's type (`S-Assign`), and an aggregate is constructed from one value per field (`TF-Construct`).
/// A `_` destination takes the call's type.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(typeCall(evaluation, ecrs.context.addEntity(store), null) == Typed.notACall);
/// ---
module doir.core.typing;

static import fp.dynarray;
static import fp.pointer;
static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;

static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.diagnostics;
static import doir.core.resolution;
static import doir.core.types;
static import doir.core.components.ast;
static import doir.core.components.types;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// How typing a value went.
enum Typed : ubyte {
	notACall, /// The declaration calls nothing, or `typeLiteral` was given no literal.
	typed, /// It agrees with its type.
	failed, /// It does not, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// It needs what the core does not decide yet, such as a pack (`F-Pack`).
}

// What `e` stands for, through every `Alias`.
private EntityId through(ref const ecrs.context.Context store, EntityId e) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, e);
		if (alias_ is null) return e;
		e = alias_.target;
	}
	return e;
}

// The resolved type of `e`, through aliases, or invalid if it has none yet; a deduced parameter, which stands for a type, is of type `type`.
private EntityId typeOf(ref doir.core.evaluation.Evaluation evaluation, EntityId e) {
	auto store = evaluation.store;
	doir.core.types.demand(evaluation, e);
	if (deduced(evaluation, e)) return doir.core.resolution.builtinNamed(evaluation, "type");
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, through(*store, e));
	if (type is null) type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, e);
	// A type a constructor made is declared nowhere, and is of type `type` all the same.
	if (type is null) return doir.core.types.shapeOf(*store, through(*store, e)) != doir.core.types.Shape.none ? doir.core.resolution.builtinNamed(evaluation, "type") : invalidEntity;
	// The type is evaluated before aliases are followed: a fold may make it one (A-Bind).
	doir.core.types.demand(evaluation, type.type);
	return through(*store, type.type);
}

// Whether `type` is a parameter of a function, deduced or a `type`: inside that function's body it stands for whatever a specialization binds (TF-Local).
private bool generic(ref doir.core.evaluation.Evaluation evaluation, EntityId type) {
	auto store = evaluation.store;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, type);
	if (parent is null || doir.core.types.shapeOf(*store, parent.parent) != doir.core.types.Shape.function_) return false;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, type);
	return written !is null && (deduced(evaluation, type) || through(*store, written.type) == doir.core.resolution.builtinNamed(evaluation, "type"));
}

// Appends a name for `e` to `into`: its spelling, or "this"; false on refusal.
private bool describe(ref const doir.core.evaluation.Evaluation evaluation, EntityId e, ref char* into) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, e);
	if (name is null || evaluation.strings is null) return fp.string.concatenate(into, "an unnamed type");
	return fp.string.concatenate(into, "`") && fp.string.concatenate(into, doir.core.strings.text(*evaluation.strings, name.value)) && fp.string.concatenate(into, "`");
}

// Reports `message` built from `parts`, each a fixed text or, where `entities[i]` is valid, a description of it.
private void reportBuilt(ref doir.core.evaluation.Evaluation evaluation, EntityId subject, const(string)[] parts, const(EntityId)[] entities, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	char* message = null;
	scope(exit) fp.string.free(message);
	foreach (i, part; parts)
		if (!(entities.length > i && entities[i] != invalidEntity ? describe(evaluation, entities[i], message) : fp.string.concatenate(message, part))) {
			evaluation.refused = true;
			return;
		}
	cast(void) doir.core.evaluation.report(evaluation, subject, diagnose.Kind.error, fp.string.slice(message), hint, related); // a refusal sets `refused`
}


// --- literals ----------------------------------------------------------------

/// How to fix a literal its declared type cannot hold (`V-Literal`).
enum literalHint = "declare the literal with a type that holds it: an integer type wide enough for an integer or character, a float type for a float, a pointer to an 8-bit type for a string";

/// How to fix a literal declared with `_` (`V-Literal`).
enum placeholderHint = "write the literal's type in place of `_`, as in `x : std.u8 = 1`; a literal takes the type its declaration writes";

// Whether integer bits `value` fit a type of `bits`: below 2^bits.
private bool fits(ulong value, ulong bits) {
	return bits >= 64 || value < (1UL << bits);
}

/// Checks that the literal `declaration` holds fits the type it is declared with (`V-Literal`): an integer or character an integer type of enough bits, a float a float type, a string a pointer to an 8-bit type.
/// Returns `Typed.notACall` if it holds no literal, `Typed.pending` if its type is not resolved yet, and `Typed.failed` for one that does not fit, reported.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(typeLiteral(evaluation, ecrs.context.addEntity(store)) == Typed.notACall);
/// ---
Typed typeLiteral(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration) {
	auto store = evaluation.store;
	auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, declaration);
	if (value is null || ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return Typed.notACall;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
	if (written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "V-Literal: a literal takes the type its declaration writes, and this one writes `_`", placeholderHint); // a refusal sets `refused`
		return Typed.failed;
	}
	immutable type = typeOf(evaluation, declaration);
	if (type == invalidEntity) return Typed.pending;
	// The layout first: reading it evaluates the type, folding a base type, before its shape is read.
	auto layout = doir.core.types.layoutOf(evaluation, type);
	if (layout.isNull) return Typed.pending;
	immutable shape = doir.core.types.shapeOf(*store, type);
	immutable flags = doir.core.types.flagsAt(evaluation, type, doir.core.positions.end);
	immutable float_ = (flags & doir.core.components.ast.Flags.Float) != 0;
	immutable signed = (flags & doir.core.components.ast.Flags.Signed) != 0;
	bool fit;
	final switch (value.kind) {
		case doir.core.components.ast.ConstantVal.Kind.integer: fit = shape == doir.core.types.Shape.base && !float_ && fits(value.integerValue, layout.get.size); break;
		case doir.core.components.ast.ConstantVal.Kind.negativeInteger: fit = shape == doir.core.types.Shape.base && !float_ && signed && fits(0 - value.integerValue - 1, layout.get.size == 0 ? 0 : layout.get.size - 1); break;
		case doir.core.components.ast.ConstantVal.Kind.float_: fit = shape == doir.core.types.Shape.base && float_; break;
		case doir.core.components.ast.ConstantVal.Kind.bytes:
			auto pointer = shape == doir.core.types.Shape.pointer ? ecrs.context.findComponent!(doir.core.components.types.Pointer)(*store, type) : null;
			auto pointee = pointer is null || pointer.length != 0 ? typeof(layout).init : doir.core.types.layoutOf(evaluation, pointer.pointee);
			fit = !pointee.isNull && pointee.get.size == 8;
			break;
	}
	if (fit) return Typed.typed;
	static immutable string[3] parts = ["V-Literal: this literal does not fit ", "", ", the type its declaration writes"];
	immutable EntityId[3] entities = [invalidEntity, type, invalidEntity];
	reportBuilt(evaluation, declaration, parts[], entities[], literalHint);
	return Typed.failed;
}


// --- calls -------------------------------------------------------------------

/// How to fix an argument of the wrong type (`S-Struct`).
enum argumentHint = "pass a value of the parameter's type, or convert it explicitly, with `std.numbers.widen`, `truncate` or `std.reinterpret_bits`";

/// How to fix a result the destination cannot receive (`S-Assign`).
enum resultHint = "declare the destination with the type the call returns, or convert the result explicitly";

/// How to fix a deduced type nothing solves (`D-Deduce`).
enum unsolvedHint = "give the destination a type in place of `_`, as in `x : std.u8 = ...`, or pass an argument that has the type";

/// How to fix a call with too many or too few arguments.
enum arityHint = "pass one argument per parameter that has no default, in order; deduced parameters are never written at a call";

/// The most parameters a call may bind, `IL-Pack`'s.
enum maxParameters = doir.core.limits.maxPack;

// What a call's parameters are bound to: a deduced one's solved type, or a `type` one's argument.
private struct Binding {
	EntityId parameter;
	EntityId value;
}

private struct Bindings {
	Binding[maxParameters] items;
	size_t length;
}

private EntityId boundTo(ref const Bindings bindings, EntityId parameter) {
	foreach (b; bindings.items[0 .. bindings.length])
		if (b.parameter == parameter) return b.value;
	return invalidEntity;
}

private bool bind(ref Bindings bindings, EntityId parameter, EntityId value) {
	if (bindings.length >= maxParameters) return false;
	bindings.items[bindings.length++] = Binding(parameter, value);
	return true;
}

// Whether parameter `p` is deduced: declared `deduced type` (D-Deduce).
private bool deduced(ref doir.core.evaluation.Evaluation evaluation, EntityId p) {
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, p);
	immutable builtin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	return type !is null && builtin != invalidEntity && through(*evaluation.store, type.type) == builtin;
}

// The type `written`, a parameter's or the return's, stands for under `bindings`: a parameter it names is replaced by what that is bound to; invalid if that is not bound yet.
private EntityId substitute(ref doir.core.evaluation.Evaluation evaluation, const(EntityId)[] parameters, ref const Bindings bindings, EntityId written) {
	foreach (p; parameters)
		if (p == written) return boundTo(bindings, p);
	return through(*evaluation.store, written);
}

// Reports that `argument`'s type `actual` is not `expected`, which `parameter` takes (S-Struct, noting S-Numeric).
private void reportArgument(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId argument, EntityId parameter, EntityId expected, EntityId actual) {
	enum numeric = doir.core.components.ast.Flags.Signed | doir.core.components.ast.Flags.Float;
	immutable differ = (doir.core.types.flagsAt(evaluation, expected, doir.core.positions.end) & numeric) != (doir.core.types.flagsAt(evaluation, actual, doir.core.positions.end) & numeric);
	static immutable string[6] parts = ["S-Struct: this passes ", "", ", not ", "", ", which its parameter takes", "; signedness and floats are part of a type's identity (S-Numeric)"];
	immutable EntityId[6] entities = [invalidEntity, actual, invalidEntity, expected, invalidEntity, invalidEntity];
	immutable doir.core.diagnostics.Related[2] related = [doir.core.diagnostics.Related([argument], "this argument has the other type"), doir.core.diagnostics.Related([parameter], "the parameter is declared here")];
	reportBuilt(evaluation, call, parts[0 .. differ ? 6 : 5], entities[0 .. differ ? 6 : 5], argumentHint, related[]);
}

// The arguments a call passes, with each omitted trailing one's default (F-Default); false if too many or too few, reported.
private bool argumentsOf(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId callee, const(EntityId)[] explicit, ref EntityId[maxParameters] arguments) {
	auto store = evaluation.store;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	bool fitted = passed.length <= explicit.length;
	foreach (i, p; explicit) {
		if (!fitted) break;
		immutable defaulted = ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, p) || ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(*store, p);
		if (i < passed.length) arguments[i] = passed[i];
		else if (defaulted) arguments[i] = p;
		else fitted = false;
	}
	if (fitted) return true;
	static immutable string[3] parts = ["this call passes the wrong number of arguments to ", "", ""];
	immutable EntityId[3] entities = [invalidEntity, callee, invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([callee], "it is declared here")];
	reportBuilt(evaluation, call, parts[], entities[], arityHint, related[]);
	return false;
}

// Binds or checks each explicit parameter against its argument; false on a mismatch, reported, and pending if an argument's type is not known yet.
private Typed bindArguments(ref doir.core.evaluation.Evaluation evaluation, EntityId call, const(EntityId)[] parameters, const(EntityId)[] explicit, const(EntityId)[] arguments, ref Bindings bindings) {
	auto store = evaluation.store;
	foreach (i, p; explicit) {
		immutable argument = arguments[i];
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, p);
		if (written is null) return Typed.pending;
		// A `type` parameter's argument is a value later parameter types may name.
		if (through(*store, written.type) == doir.core.resolution.builtinNamed(evaluation, "type") && argument != p)
			if (!bind(bindings, p, through(*store, argument))) return Typed.pending;
		immutable actual = argument == p ? invalidEntity : typeOf(evaluation, argument);
		if (argument == p) continue;
		// A value typed by a parameter of the enclosing function is typed per specialization (C-Specialize).
		if (actual == invalidEntity || generic(evaluation, actual)) return Typed.pending;
		immutable expected = substitute(evaluation, parameters, bindings, written.type);
		if (expected == invalidEntity) {
			foreach (q; parameters)
				if (q == written.type && !bind(bindings, q, actual)) return Typed.pending;
			continue;
		}
		if (!doir.core.types.equivalent(evaluation, expected, actual)) {
			reportArgument(evaluation, call, argument, p, expected, actual);
			return Typed.failed;
		}
	}
	return Typed.typed;
}

// Checks or takes the call's result type against its destination (S-Assign, D-Deduce, D-Return); false on a mismatch or an unsolved type, reported.
private Typed bindResult(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId callee, EntityId functionType, const(EntityId)[] parameters, ref Bindings bindings) {
	auto store = evaluation.store;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	immutable placeholder = written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
	immutable destination = placeholder ? invalidEntity : typeOf(evaluation, call);
	if (destination != invalidEntity && generic(evaluation, destination)) return Typed.pending;
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	auto lookupReturned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, functionType);
	immutable implicit = returned is null && lookupReturned !is null && doir.core.strings.text(*evaluation.strings, lookupReturned.name) == "_";
	if (returned is null && !implicit) return Typed.typed;
	EntityId result = implicit ? invalidEntity : substitute(evaluation, parameters, bindings, returned.type);
	if (result == invalidEntity) {
		result = destination;
		// A deduced return parameter is solved by the destination (D-Deduce).
		if (!implicit && destination != invalidEntity) cast(void) bind(bindings, returned.type, destination); // a full set of bindings is caught as unsolved below
	}
	if (result == invalidEntity && !implicit) {
		reportUnsolved(evaluation, call, callee, returned.type);
		return Typed.failed;
	}
	if (result == invalidEntity) {
		static immutable string[3] deducedParts = ["D-Deduce: the return type of ", "", " is solved by neither the arguments nor the destination, which is `_` (D-Return)"];
		immutable EntityId[3] entities = [invalidEntity, callee, invalidEntity];
		reportBuilt(evaluation, call, deducedParts[], entities[], unsolvedHint);
		return Typed.failed;
	}
	if (destination == invalidEntity) {
		if (ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([result]))) return Typed.typed;
		evaluation.refused = true;
		return Typed.failed;
	}
	if (doir.core.types.equivalent(evaluation, destination, result)) return Typed.typed;
	// A call that hands back a type binds its destination as another name for it (A-Bind).
	immutable handsBackType = result == doir.core.resolution.builtinNamed(evaluation, "type");
	static immutable string[6] parts = ["S-Assign: this call returns ", "", ", which a destination of ", "", " cannot receive", "; a type handed back makes its destination an alias of it, so the destination is `type` or `_` (A-Bind)"];
	immutable EntityId[6] entities = [invalidEntity, result, invalidEntity, destination, invalidEntity, invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([callee], "the callee's return type is declared here")];
	reportBuilt(evaluation, call, parts[0 .. handsBackType ? 6 : 5], entities[0 .. handsBackType ? 6 : 5], resultHint, related[]);
	return Typed.failed;
}

// Whether `e` is the function std's namespace `space` declares as `name`, such as `types.pointer`.
private bool isStd(ref doir.core.evaluation.Evaluation evaluation, EntityId e, const(char)[] space, const(char)[] name) {
	auto store = evaluation.store;
	auto spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, e);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, e);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != name) return false;
	auto inside = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	auto above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	if (inside is null || above is null || doir.core.strings.text(*evaluation.strings, inside.value) != space) return false;
	auto top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, above.parent);
	if (top is null || doir.core.strings.text(*evaluation.strings, top.value) != "std") return false;
	auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, above.parent);
	return root !is null && doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

// The callee and arguments `e`'s value calls, or a null callee if it calls nothing.
private EntityId calleeOf(ref doir.core.evaluation.Evaluation evaluation, EntityId e, ref const(EntityId)[] arguments) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, e);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, e);
	arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	return call is null ? invalidEntity : through(*store, call.callee);
}

// The pointee a type std's `constructor` built from holds: a pointer's, an array's or a function pointer's, by its `Pointer` and discriminator (M-Ctor); invalid for one it did not build, a distinct copy included (M-Distinct).
private EntityId builtFrom(ref doir.core.evaluation.Evaluation evaluation, EntityId type, const(char)[] constructor) {
	auto store = evaluation.store;
	auto pointer = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*store, type);
	auto definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, type);
	if (pointer is null || definition is null) return invalidEntity;
	immutable functionPointer = definition.unique == doir.core.components.ast.ReservedUnique.functionPointer;
	immutable structural = definition.unique == doir.core.components.ast.ReservedUnique.structural;
	if (constructor == "pointer" && structural && pointer.length == 0) return pointer.pointee;
	if (constructor == "array" && structural && pointer.length != 0) return pointer.pointee;
	if (constructor == "function_pointer" && functionPointer) return pointer.pointee;
	return invalidEntity;
}

// Solves deduced parameters from the leading assertions of `callee`'s body, `assert(is_same_type(P, g(T)), m)` with P solved and built by g (D-Assert), peeling constructors to the depth IL-Deduce allows.
private void solveByAssertions(ref doir.core.evaluation.Evaluation evaluation, EntityId callee, const(EntityId)[] parameters, ref Bindings bindings) {
	auto store = evaluation.store;
	auto body_ = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, callee);
	if (body_ is null) return;
	bool anyUnbound = false;
	foreach (p; parameters)
		if (deduced(evaluation, p) && boundTo(bindings, p) == invalidEntity) {
			anyUnbound = true;
			break;
		}
	if (!anyUnbound) return;
	foreach (peel; 0 .. doir.core.limits.maxDeduce) {
		bool progressed = false;
		foreach (e; fp.dynarray.slice(body_.related)) {
			// The opening's calls are read once they are resolved.
			doir.core.types.demand(evaluation, e);
			const(EntityId)[] arguments;
			immutable asserted = calleeOf(evaluation, e, arguments);
			if (asserted == invalidEntity) continue;
			if (!isStd(evaluation, asserted, "diagnostics", "assert")) {
				// The opening is the leading run of assertions and the bindings they name.
				if (isStd(evaluation, asserted, "types", "is_same_type") || isStd(evaluation, asserted, "types", "pointer") || isStd(evaluation, asserted, "types", "array") || isStd(evaluation, asserted, "types", "function_pointer")) continue;
				break;
			}
			if (arguments.length == 0) continue;
			const(EntityId)[] compared;
			if (!isStd(evaluation, calleeOf(evaluation, arguments[0], compared), "types", "is_same_type") || compared.length != 2) continue;
			immutable solved = substitute(evaluation, parameters, bindings, compared[0]);
			const(EntityId)[] built;
			immutable constructor = calleeOf(evaluation, compared[1], built);
			if (solved == invalidEntity || built.length == 0) continue;
			static immutable string[3] constructors = ["pointer", "array", "function_pointer"];
			foreach (name; constructors)
				if (isStd(evaluation, constructor, "types", name))
					foreach (p; parameters)
						if (p == built[0] && boundTo(bindings, p) == invalidEntity) {
							immutable from = builtFrom(evaluation, solved, name);
							if (from != invalidEntity && bind(bindings, p, through(*store, from))) progressed = true;
						}
		}
		if (!progressed) break;
	}
}

// Reports deduced parameter `p` of `callee` solved by nothing (D-Deduce), noting the opening assertions that could not solve it (D-Assert).
private void reportUnsolved(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId callee, EntityId p) {
	static immutable string[5] parts = ["D-Deduce: ", "", " of ", "", " is solved by neither the arguments nor the destination; an opening assertion solves it only from a type its constructor built (D-Assert)"];
	immutable EntityId[5] entities = [invalidEntity, p, invalidEntity, callee, invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([p], "the deduced parameter is declared here")];
	reportBuilt(evaluation, call, parts[], entities[], unsolvedHint, related[]);
}

// Types a call of function `callee`, of function type `functionType`.
private Typed typeFunctionCall(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId callee, EntityId functionType) {
	auto store = evaluation.store;
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType).related);
	if (parameters.length > maxParameters) return Typed.pending;
	EntityId[maxParameters] explicit;
	size_t count = 0;
	foreach (p; parameters) {
		doir.core.types.demand(evaluation, p);
		if (deduced(evaluation, p)) continue;
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, p);
		auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, p);
		if (type is null && written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "pack") return Typed.pending;
		explicit[count++] = p;
	}
	EntityId[maxParameters] arguments;
	if (!argumentsOf(evaluation, call, callee, explicit[0 .. count], arguments)) return Typed.failed;
	Bindings bindings;
	immutable argued = bindArguments(evaluation, call, parameters, explicit[0 .. count], arguments[0 .. count], bindings);
	if (argued != Typed.typed) return argued;
	solveByAssertions(evaluation, callee, parameters, bindings);
	immutable resulted = bindResult(evaluation, call, callee, functionType, parameters, bindings);
	if (resulted != Typed.typed) return resulted;
	foreach (p; parameters)
		if (deduced(evaluation, p) && boundTo(bindings, p) == invalidEntity) {
			reportUnsolved(evaluation, call, callee, p);
			return Typed.failed;
		}
	return Typed.typed;
}

// Types the construction of aggregate `type` from the call's arguments, one per field in order, or one for a union's first (TF-Construct).
private Typed typeConstruction(ref doir.core.evaluation.Evaluation evaluation, EntityId call, EntityId type) {
	auto store = evaluation.store;
	EntityId* fields = null;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, type, fields)) return Typed.failed;
	immutable union_ = (doir.core.types.flagsAt(evaluation, type, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	auto all = fp.dynarray.slice(fields);
	auto expected = union_ && all.length ? all[0 .. 1] : all;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length != expected.length) {
		static immutable string[3] parts = ["TF-Construct: ", "", " is constructed from one value per field, in order"];
		immutable EntityId[3] entities = [invalidEntity, type, invalidEntity];
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([type], "its fields are declared here")];
		reportBuilt(evaluation, call, parts[], entities[], "pass one value for each field, in the order the fields are declared; a union takes one for its first", related[]);
		return Typed.failed;
	}
	foreach (i, f; expected) {
		immutable want = typeOf(evaluation, f), got = typeOf(evaluation, passed[i]);
		if (want == invalidEntity || got == invalidEntity) return Typed.pending;
		if (!doir.core.types.equivalent(evaluation, want, got)) {
			reportArgument(evaluation, call, passed[i], f, want, got);
			return Typed.failed;
		}
	}
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	if (written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
		if (ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([type]))) return Typed.typed;
		evaluation.refused = true;
		return Typed.failed;
	}
	immutable destination = typeOf(evaluation, call);
	if (destination == invalidEntity || doir.core.types.equivalent(evaluation, destination, type)) return destination == invalidEntity ? Typed.pending : Typed.typed;
	static immutable string[5] parts = ["S-Assign: this constructs ", "", ", which a destination of ", "", " cannot receive"];
	immutable EntityId[5] entities = [invalidEntity, type, invalidEntity, destination, invalidEntity];
	reportBuilt(evaluation, call, parts[], entities[], resultHint);
	return Typed.failed;
}

/// Types the call `declaration` holds, its callee and arguments already resolved: a function call's arguments against its parameters and its result against the destination, deducing what is deduced, or an aggregate's construction against its fields.
/// A `_` destination is given the call's type.
/// Returns `Typed.notACall` for a declaration that calls nothing, `Typed.pending` for what the core does not type yet, such as a pack or a callee that is neither a function nor an aggregate, and `Typed.failed` for a call that does not agree, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(typeCall(evaluation, ecrs.context.addEntity(store), null) == Typed.notACall);
/// ---
Typed typeCall(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return Typed.notACall;
	if (evaluation.strings is null) return Typed.pending;
	immutable callee = through(*store, call.callee);
	if (!doir.core.evaluation.read(evaluation, log, callee)) return Typed.failed;
	doir.core.types.demand(evaluation, callee);
	if (doir.core.types.shapeOf(*store, callee) == doir.core.types.Shape.aggregate) return typeConstruction(evaluation, declaration, callee);
	immutable functionType = typeOf(evaluation, callee);
	if (functionType == invalidEntity) return Typed.pending;
	// A function type shared by name is resolved when it is evaluated, its parameters and return type with it.
	doir.core.types.demand(evaluation, functionType);
	if (doir.core.types.shapeOf(*store, functionType) != doir.core.types.Shape.function_) return Typed.pending;
	return typeFunctionCall(evaluation, declaration, callee, functionType);
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.semantics;

	// The builtin block's part the tests need.
	private enum builtinText = "type : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\ncompiler : namespace = {\n\tbase_type : type\n\tsigned_base_type : type\n\tfloat_base_type : type\n\tpointer : type\n}\n";

	// Integer and float types of several widths, a byte pointer, and std's few names D-Assert reads.
	private enum preludeText = "%1 : u64 = 1\n%8 : u64 = 8\n%16 : u64 = 16\n%32 : u64 = 32\n%64 : u64 = 64\nu1 : type = compiler.base_type(%1, %1)\nu8 : type = compiler.base_type(%8, %8)\nu16 : type = compiler.base_type(%16, %16)\nu32 : type = compiler.base_type(%32, %32)\nu64 : type = compiler.base_type(%64, %64)\n"
		~ "i8 : type = compiler.signed_base_type(%8, %8)\nf64 : type = compiler.float_base_type(%64, %64)\nbytes : type = compiler.pointer(u8)\n"
		~ "std : namespace = {\n\ttypes : namespace = {\n\t\tpointer : (in: type) -> type\n\t\tis_same_type : (a: type, b: type) -> u1\n\t}\n\tdiagnostics : namespace = {\n\t\tassert : (condition: u1, message: bytes) -> u1\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		EntityId root;
	}

	private void setUp(ref Fixture f, const(char)[] text) {
		f.store = ecrs.context.create();
		f.evaluation = doir.core.evaluation.Evaluation(&f.store, &f.strings, &f.positions);
		char* all = null;
		scope(exit) fp.string.free(all);
		assert(fp.string.concatenate(all, preludeText) && fp.string.concatenate(all, text));
		f.root = doir.core.parse.parse(f.store, f.strings, f.positions, fp.string.slice(all)).get.root;
		assert(doir.core.evaluation.addLevel(f.evaluation, f.root));
		assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, builtinText).get.root));
	}

	private void tearDown(ref Fixture f) {
		doir.core.evaluation.free(f.evaluation);
		doir.core.positions.free(f.positions);
		doir.core.strings.free(f.strings);
		ecrs.context.free(f.store);
	}

	// The declaration named `name` at the root.
	private EntityId named(ref Fixture f, const(char)[] name) {
		immutable id = doir.core.strings.find(f.strings, name);
		foreach (e; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related)) {
			auto n = ecrs.context.findComponent!(doir.core.components.ast.Name)(f.store, e);
			if (n !is null && n.value == id) return e;
		}
		assert(false, "no such declaration");
	}

	// Evaluates `name` and gives the one diagnostic it reported, or null if it reported none.
	private const(doir.core.diagnostics.Diagnostic)* evaluated(ref Fixture f, const(char)[] name) {
		immutable before = fp.dynarray.length(f.evaluation.diagnostics);
		cast(void) doir.core.semantics.evaluate(f.evaluation, named(f, name), null);
		immutable after = fp.dynarray.length(f.evaluation.diagnostics);
		assert(after <= before + 1, "a declaration reported more than once");
		return after == before ? null : &f.evaluation.diagnostics[before];
	}
}

unittest { // seeded: a literal fits a type exactly when a model of V-Literal says it does
	static import fp.algorithms;
	static immutable string[5] types = ["u1", "u8", "u16", "u32", "i8"];
	static immutable ulong[5] bits = [1, 8, 16, 32, 8];
	auto random = fp.algorithms.createRandom(0x11E7);
	char* text = null;
	scope(exit) fp.string.free(text);
	ulong[64] values;
	size_t[64] kinds;
	foreach (size_t i; 0 .. values.length) {
		kinds[i] = fp.algorithms.randomBelow(random, types.length);
		immutable width = fp.algorithms.randomBelow(random, 40);
		values[i] = fp.algorithms.nextRandom(random) & ((1UL << width) - 1);
		auto line = fp.string.format("v%zu : %s = %llu\n", i, types[kinds[i]].ptr, values[i]);
		assert(fp.string.concatenate(text, fp.string.slice(line.get)));
		fp.string.free(line.get);
	}
	Fixture f;
	setUp(f, fp.string.slice(text));
	scope(exit) tearDown(f);
	foreach (size_t i; 0 .. values.length) {
		auto line = fp.string.format("v%zu", i);
		scope(exit) fp.string.free(line.get);
		auto d = evaluated(f, fp.string.slice(line.get));
		immutable fits = values[i] < (1UL << bits[kinds[i]]);
		assert((d is null) == fits);
		if (d !is null) assert(fp.string.startsWith(fp.string.slice(d.message), "V-Literal: this literal does not fit `") && fp.string.slice(d.hint) == literalHint);
	}
}

unittest { // literals of other kinds: floats only into floats, strings into a pointer to an 8-bit type, and never `_`
	Fixture f;
	setUp(f, "half : f64 = 0.5\nhalfInt : u8 = 0.5\ntext : bytes = \"hi\"\ntextInt : u64 = \"hi\"\nnone : _ = 1\nchar : u8 = 'a'\n");
	scope(exit) tearDown(f);
	assert(evaluated(f, "half") is null && evaluated(f, "text") is null && evaluated(f, "char") is null);
	assert(evaluated(f, "halfInt") !is null && evaluated(f, "textInt") !is null);
	auto placeholder = evaluated(f, "none");
	assert(fp.string.startsWith(fp.string.slice(placeholder.message), "V-Literal: ") && fp.string.slice(placeholder.hint) == placeholderHint);
}

unittest { // calls: arguments, results, arity, construction, deduction, defaults
	Fixture f;
	setUp(f, "takesWide : (n: u64) -> u64\ntakesSigned : (n: i8) -> u8\nnarrow : u8 = 1\nsigned : i8 = 1\nwide : u64 = 1\n"
		~ "badArgument : u64 = takesWide(narrow)\nbadSign : u8 = takesSigned(narrow)\nbadResult : u8 = takesWide(wide)\ngoodResult : u8 = takesSigned(signed)\n"
		~ "tooMany : u8 = takesSigned(signed, signed)\npair : type = {\n\ta : u8\n\tb : u8\n}\nhalf : pair = pair(narrow)\nwhole : pair = pair(narrow, narrow)\n"
		~ "identity : (T: deduced type, v: T) -> T\nsame : u8 = identity(narrow)\nmismatch : u64 = identity(narrow)\nplaced : _ = identity(signed)\n"
		~ "make : (T: deduced type) -> T\nunsolved : _ = make()\nsolved : u8 = make()\nanything : () -> _\nnothing : _ = anything()\n"
		~ "defaulted : (a: u8, b: u8 = 2) -> u8\nomitted : u8 = defaulted(narrow)\n"
		~ "deref : (T: deduced type, Tptr: deduced type, p: Tptr) -> T = {\n\tbuilt : type = std.types.pointer(T)\n\tsame : u1 = std.types.is_same_type(Tptr, built)\n\tmessage : bytes = \"not a pointer to T\"\n\t_ : u1 = std.diagnostics.assert(same, message)\n}\nthrough : bytes = \"x\"\nloaded : _ = deref(through)\n");
	scope(exit) tearDown(f);
	auto argument = evaluated(f, "badArgument");
	assert(fp.string.slice(argument.message) == "S-Struct: this passes `u8`, not `u64`, which its parameter takes" && fp.string.slice(argument.hint) == argumentHint);
	assert(argument.annotations[0].target == named(f, "narrow") && fp.string.slice(argument.annotations[1].message) == "the parameter is declared here");
	assert(fp.string.slice(evaluated(f, "badSign").message) == "S-Struct: this passes `u8`, not `i8`, which its parameter takes; signedness and floats are part of a type's identity (S-Numeric)");
	auto result = evaluated(f, "badResult");
	assert(fp.string.slice(result.message) == "S-Assign: this call returns `u64`, which a destination of `u8` cannot receive" && fp.string.slice(result.hint) == resultHint);
	assert(evaluated(f, "goodResult") is null && fp.string.slice(evaluated(f, "tooMany").hint) == arityHint);
	auto construction = evaluated(f, "half");
	assert(fp.string.slice(construction.message) == "TF-Construct: `pair` is constructed from one value per field, in order" && construction.annotations[0].target == named(f, "pair"));
	assert(evaluated(f, "whole") is null && evaluated(f, "same") is null);
	assert(fp.string.startsWith(fp.string.slice(evaluated(f, "mismatch").message), "S-Assign: "), "a deduced return is the argument's type");
	assert(evaluated(f, "placed") is null && ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(f.store, named(f, "placed")).type == named(f, "i8"), "a `_` destination takes the call's type");
	auto unsolved = evaluated(f, "unsolved");
	assert(fp.string.startsWith(fp.string.slice(unsolved.message), "D-Deduce: `T` of `make` is solved by neither") && fp.string.slice(unsolved.hint) == unsolvedHint);
	assert(evaluated(f, "solved") is null, "the destination solves a deduced return");
	assert(fp.string.startsWith(fp.string.slice(evaluated(f, "nothing").message), "D-Deduce: the return type of `anything` is solved by neither the arguments nor the destination, which is `_` (D-Return)"));
	assert(evaluated(f, "omitted") is null, "an omitted trailing argument takes its default (F-Default)");
	assert(evaluated(f, "loaded") is null && ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(f.store, named(f, "loaded")).type == named(f, "u8"), "the opening assertion solves T from the pointer (D-Assert)");
}
