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

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.testing;

@nogc nothrow:

/// How typing a value went.
enum Typed : ubyte {
	notACall, /// The declaration calls nothing, or `typeLiteral` was given no literal.
	typed, /// It agrees with its type.
	failed, /// It does not, reported, or an allocation was refused (`Evaluation.refused`).
	perSpecialization, /// An operand or destination is typed by an enclosing function's type parameter (`TF-Local`, `C-Specialize`).
	pending, /// It needs what the core does not decide yet, such as a pack (`F-Pack`).
}

// What `e` stands for, through every `Alias`.
private ecrs.registry.EntityId through(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, entity);
		if (alias_ is null) return entity;
		entity = alias_.target;
	}
	return entity;
}

// Resolved type of `e` through aliases, or invalid if unset; deduced parameters have type `type`.
private ecrs.registry.EntityId typeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	if (evaluation.bindingTypeHook !is null) {
		immutable boundType = evaluation.bindingTypeHook(evaluation.bindingTypeContext, entity);
		if (boundType != ecrs.registry.invalidEntity) {
			ecrs.registry.EntityId resolvedBound = through(*store, boundType);
			if (evaluation.typeHook !is null) resolvedBound = through(*store, evaluation.typeHook(evaluation.typeContext, resolvedBound));
			return resolvedBound;
		}
	}
	doir.core.types.demand(evaluation, entity);
	if (deduced(evaluation, entity)) return doir.core.resolution.builtinNamed(evaluation, "type");
	// A namespace passed as a value, as to `compiler.levels.make`, is of type `namespace`, whether or not its own type has been resolved.
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, through(*store, entity));
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) return doir.core.resolution.builtinNamed(evaluation, "namespace");
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, through(*store, entity));
	if (type is null) type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	// A type a constructor made is declared nowhere, and is of type `type` all the same.
	if (type is null) return doir.core.types.shapeOf(*store, through(*store, entity)) != doir.core.types.Shape.none ? doir.core.resolution.builtinNamed(evaluation, "type") : ecrs.registry.invalidEntity;
	// The type is evaluated before aliases are followed: a fold may make it one (A-Bind).
	doir.core.types.demand(evaluation, type.type);
	ecrs.registry.EntityId resolved = through(*store, type.type);
	if (evaluation.typeHook !is null) resolved = through(*store, evaluation.typeHook(evaluation.typeContext, resolved));
	return resolved;
}

// Whether `type` is a parameter of a function, deduced or a `type`: inside that function's body it stands for whatever a specialization binds (TF-Local).
private bool generic(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	auto store = evaluation.store;
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, type);
	if (parent is null || doir.core.types.shapeOf(*store, parent.parent) != doir.core.types.Shape.function_) return false;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, type);
	return written !is null && (deduced(evaluation, type) || through(*store, written.type) == doir.core.resolution.builtinNamed(evaluation, "type"));
}

// Appends a name for `e` to `into`: its spelling, or "this"; false on refusal.
private bool describe(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref fp.string.String into) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entity);
	if (name is null || evaluation.strings is null) return fp.string.concatenate(into, "an unnamed type");
	return fp.string.concatenate(into, "`") && fp.string.concatenate(into, doir.core.strings.text(*evaluation.strings, name.value)) && fp.string.concatenate(into, "`");
}

// Reports `message` built from `parts`, each a fixed text or, where `entities[i]` is valid, a description of it.
private void reportBuilt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subject, const(string)[] parts, const(ecrs.registry.EntityId)[] entities, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	foreach (i, part; parts) {
		immutable hasEntity = entities.length > i && entities[i] != ecrs.registry.invalidEntity;
		if (!(hasEntity ? describe(evaluation, entities[i], message) : fp.string.concatenate(message, part))) {
			evaluation.refused = true;
			return;
		}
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
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///
/// Returns: The computed result.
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
Typed typeLiteral(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, declaration);
	if (value is null || ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return Typed.notACall;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
	if (written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "V-Literal: a literal takes the type its declaration writes, and this one writes `_`", placeholderHint); // a refusal sets `refused`
		return Typed.failed;
	}
	immutable type = typeOf(evaluation, declaration);
	if (type == ecrs.registry.invalidEntity) return Typed.pending;
	if (doir.core.types.isErrorType(*store, type)) {
		evaluation.poisoned = true;
		return Typed.typed;
	}
	if (generic(evaluation, type)) return Typed.perSpecialization;
	// The layout first: reading it evaluates the type, folding a base type, before its shape is read.
	auto layout = doir.core.types.layoutOf(evaluation, type);
	if (layout.isNull) return Typed.pending;
	immutable shape = doir.core.types.shapeOf(*store, type);
	immutable flags = doir.core.types.flagsAt(evaluation, type, doir.core.positions.end);
	immutable float_ = (flags & doir.core.components.ast.Flags.Float) != 0;
	immutable signed = (flags & doir.core.components.ast.Flags.Signed) != 0;
	bool fit;
	final switch (value.kind) {
		case doir.core.components.ast.ConstantVal.Kind.integer:
			fit = shape == doir.core.types.Shape.base && !float_ && fits(value.integerValue, layout.get.size);
			break;
		case doir.core.components.ast.ConstantVal.Kind.negativeInteger:
			fit = shape == doir.core.types.Shape.base && !float_ && signed && layout.get.size > 0 && fits(0 - value.integerValue - 1, layout.get.size - 1);
			break;
		case doir.core.components.ast.ConstantVal.Kind.wideInteger:
			fit = shape == doir.core.types.Shape.base && !float_ && layout.get.size >= 128;
			break;
		case doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger:
			fit = shape == doir.core.types.Shape.base && !float_ && signed && layout.get.size >= 128;
			break;
		case doir.core.components.ast.ConstantVal.Kind.float_:
			fit = shape == doir.core.types.Shape.base && float_;
			break;
		case doir.core.components.ast.ConstantVal.Kind.bytes:
			auto pointer = shape == doir.core.types.Shape.pointer ? ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, type) : null;
			immutable isBytePointer = pointer !is null && pointer.kind == doir.core.components.types.PointerKind.pointer;
			auto pointee = isBytePointer ? doir.core.types.layoutOf(evaluation, pointer.pointee) : typeof(layout).init;
			fit = !pointee.isNull && pointee.get.size == 8;
			break;
	}
	if (fit) return Typed.typed;
	static immutable string[3] parts = ["V-Literal: this literal does not fit ", "", ", the type its declaration writes"];
	immutable ecrs.registry.EntityId[3] entities = [ecrs.registry.invalidEntity, type, ecrs.registry.invalidEntity];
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
	ecrs.registry.EntityId parameter;
	ecrs.registry.EntityId value;
}

private struct Bindings {
	Binding[maxParameters] items;
	size_t length;
}

private ecrs.registry.EntityId boundTo(ref const Bindings bindings, ecrs.registry.EntityId parameter) {
	foreach (binding; bindings.items[0 .. bindings.length])
		if (binding.parameter == parameter) return binding.value;
	return ecrs.registry.invalidEntity;
}

private bool bind(ref Bindings bindings, ecrs.registry.EntityId parameter, ecrs.registry.EntityId value) {
	if (bindings.length >= maxParameters) return false;
	bindings.items[bindings.length++] = Binding(parameter, value);
	return true;
}

// Whether parameter `p` is deduced: declared `deduced type` (D-Deduce).
private bool deduced(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameter) {
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, parameter);
	immutable builtin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	return type !is null && builtin != ecrs.registry.invalidEntity && through(*evaluation.store, type.type) == builtin;
}

// Substitutes `bindings` into written parameter or return type `written`; invalid if a referenced parameter is unbound.
private ecrs.registry.EntityId substitute(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] parameters, ref const Bindings bindings, ecrs.registry.EntityId written) {
	foreach (parameter; parameters)
		if (parameter == written) return boundTo(bindings, parameter);
	ecrs.registry.EntityId resolved = through(*evaluation.store, written);
	if (evaluation.typeHook !is null) resolved = through(*evaluation.store, evaluation.typeHook(evaluation.typeContext, resolved));
	return resolved;
}

// Reports that `argument`'s type `actual` is not `expected`, which `parameter` takes (S-Struct, noting S-Numeric).
private void reportArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId argument, ecrs.registry.EntityId parameter, ecrs.registry.EntityId expected, ecrs.registry.EntityId actual) {
	enum numeric = doir.core.components.ast.Flags.Signed | doir.core.components.ast.Flags.Float | doir.core.components.ast.Flags.BFloat;
	immutable differ = (doir.core.types.flagsAt(evaluation, expected, doir.core.positions.end) & numeric) != (doir.core.types.flagsAt(evaluation, actual, doir.core.positions.end) & numeric);
	static immutable string[6] parts = ["S-Struct: this passes ", "", ", not ", "", ", which its parameter takes", "; signedness and floats are part of a type's identity (S-Numeric)"];
	immutable ecrs.registry.EntityId[6] entities = [ecrs.registry.invalidEntity, actual, ecrs.registry.invalidEntity, expected, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity];
	immutable doir.core.diagnostics.Related[2] related = [doir.core.diagnostics.Related([argument], "this argument has the other type"), doir.core.diagnostics.Related([parameter], "the parameter is declared here")];
	reportBuilt(evaluation, call, parts[0 .. differ ? 6 : 5], entities[0 .. differ ? 6 : 5], argumentHint, related[]);
}

// The arguments a call passes, with each omitted trailing one's default (F-Default); false if too many or too few, reported.
private bool argumentsOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] explicit, ref ecrs.registry.EntityId[maxParameters] arguments) {
	auto store = evaluation.store;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	bool fitted = passed.length <= explicit.length;
	foreach (i, parameter; explicit) {
		if (!fitted) break;
		immutable defaulted = ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, parameter) || ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(*store, parameter);
		if (i < passed.length) arguments[i] = passed[i];
		else if (defaulted) arguments[i] = parameter;
		else fitted = false;
	}
	if (fitted) return true;
	static immutable string[3] parts = ["this call passes the wrong number of arguments to ", "", ""];
	immutable ecrs.registry.EntityId[3] entities = [ecrs.registry.invalidEntity, callee, ecrs.registry.invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([callee], "it is declared here")];
	reportBuilt(evaluation, call, parts[], entities[], arityHint, related[]);
	return false;
}

// Binds or checks each explicit parameter against its argument; false on a mismatch, reported, and pending if an argument's type is not known yet.
private Typed bindArguments(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(ecrs.registry.EntityId)[] parameters, const(ecrs.registry.EntityId)[] explicit, const(ecrs.registry.EntityId)[] arguments, ref Bindings bindings) {
	auto store = evaluation.store;
	foreach (i, parameter; explicit) {
		immutable argument = arguments[i];
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written is null) return Typed.pending;
		// A `type` parameter's argument is a value later parameter types may name.
		if (through(*store, written.type) == doir.core.resolution.builtinNamed(evaluation, "type") && argument != parameter) {
			ecrs.registry.EntityId boundTypeArg = through(*store, argument);
			if (evaluation.typeHook !is null) boundTypeArg = through(*store, evaluation.typeHook(evaluation.typeContext, boundTypeArg));
			if (!bind(bindings, parameter, boundTypeArg)) return Typed.pending;
		}
		immutable actual = argument == parameter ? ecrs.registry.invalidEntity : typeOf(evaluation, argument);
		if (argument == parameter) continue;
		// A value typed by a parameter of the enclosing function is typed per specialization (C-Specialize).
		if (actual == ecrs.registry.invalidEntity) return Typed.pending;
		if (doir.core.types.isErrorType(*store, actual)) {
			evaluation.poisoned = true;
			if (substitute(evaluation, parameters, bindings, written.type) == ecrs.registry.invalidEntity) {
				foreach (queryEntity; parameters)
					if (queryEntity == written.type) cast(void) bind(bindings, queryEntity, actual);
			}
			continue;
		}
		if (generic(evaluation, actual)) return Typed.perSpecialization;
		immutable expected = substitute(evaluation, parameters, bindings, written.type);
		if (expected == ecrs.registry.invalidEntity) {
			foreach (queryEntity; parameters)
				if (queryEntity == written.type && !bind(bindings, queryEntity, actual)) return Typed.pending;
			continue;
		}
		if (!doir.core.types.equivalent(evaluation, expected, actual)) {
			reportArgument(evaluation, call, argument, parameter, expected, actual);
			return Typed.failed;
		}
	}
	return Typed.typed;
}

// Checks or takes the call's result type against its destination (S-Assign, D-Deduce, D-Return); false on a mismatch or an unsolved type, reported.
private Typed bindResult(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, ref Bindings bindings) {
	auto store = evaluation.store;
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	immutable placeholder = written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
	immutable destination = placeholder ? ecrs.registry.invalidEntity : typeOf(evaluation, call);
	if (destination != ecrs.registry.invalidEntity && generic(evaluation, destination)) return Typed.perSpecialization;
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	auto lookupReturned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, functionType);
	immutable implicit = returned is null && lookupReturned !is null && doir.core.strings.text(*evaluation.strings, lookupReturned.name) == "_";
	if (returned is null && !implicit) return Typed.typed;
	ecrs.registry.EntityId result = implicit ? ecrs.registry.invalidEntity : substitute(evaluation, parameters, bindings, returned.type);
	if (result == ecrs.registry.invalidEntity) {
		result = destination;
		// A deduced return parameter is solved by the destination (D-Deduce).
		if (!implicit && destination != ecrs.registry.invalidEntity) cast(void) bind(bindings, returned.type, destination); // a full set of bindings is caught as unsolved below
	}
	if (result == ecrs.registry.invalidEntity && !implicit) {
		reportUnsolved(evaluation, call, callee, returned.type);
		return Typed.failed;
	}
	if (result == ecrs.registry.invalidEntity) {
		static immutable string[3] deducedParts = ["D-Deduce: the return type of ", "", " is solved by neither the arguments nor the destination, which is `_` (D-Return)"];
		immutable ecrs.registry.EntityId[3] entities = [ecrs.registry.invalidEntity, callee, ecrs.registry.invalidEntity];
		reportBuilt(evaluation, call, deducedParts[], entities[], unsolvedHint);
		return Typed.failed;
	}
	if (destination == ecrs.registry.invalidEntity) {
		if (ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([result])) && doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, call)) return Typed.typed;
		evaluation.refused = true;
		return Typed.failed;
	}
	if (doir.core.types.equivalent(evaluation, destination, result)) return Typed.typed;
	// A call that hands back a type binds its destination as another name for it (A-Bind).
	immutable handsBackType = result == doir.core.resolution.builtinNamed(evaluation, "type");
	static immutable string[6] parts = ["S-Assign: this call returns ", "", ", which a destination of ", "", " cannot receive", "; a type handed back makes its destination an alias of it, so the destination is `type` or `_` (A-Bind)"];
	immutable ecrs.registry.EntityId[6] entities = [ecrs.registry.invalidEntity, result, ecrs.registry.invalidEntity, destination, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([callee], "the callee's return type is declared here")];
	reportBuilt(evaluation, call, parts[0 .. handsBackType ? 6 : 5], entities[0 .. handsBackType ? 6 : 5], resultHint, related[]);
	return Typed.failed;
}

// Whether `entity` is declared directly inside `std` as `name`, such as `std.comptime_to_runtime`.
private bool isStdMember(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] name) {
	auto store = evaluation.store;
	auto spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != name) return false;
	auto top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	if (top is null || doir.core.strings.text(*evaluation.strings, top.value) != "std") return false;
	auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return root !is null && doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

// Rejects `std.comptime_to_runtime` on a function (`C-FnType`), an always-comptime type (`C-Type`), or a raw string literal (`MEM-String`).
private Typed checkToRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length != 1 || !isStdMember(evaluation, callee, "comptime_to_runtime")) return Typed.typed;
	immutable target = through(*evaluation.store, arguments[0]);
	const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*evaluation.store, target);
	const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, target);
	if ((literal !is null && literal.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
		|| (folded !is null && folded.kind == doir.core.components.semantics.ComptimeKind.bytes)) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "MEM-String: a string literal is a compile-time byte sequence with no runtime address", "allocate it in static storage with `std.static.allocate_read_only` before calling `std.comptime_to_runtime`"); // a refusal sets `refused`
		return Typed.failed;
	}
	immutable valueType = typeOf(evaluation, arguments[0]);
	if (valueType == ecrs.registry.invalidEntity) return Typed.typed;
	if (doir.core.types.shapeOf(*evaluation.store, valueType) == doir.core.types.Shape.function_) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "C-FnType: a function is a comptime binding with no runtime form", "convert its address with `std.functions.address` instead"); // a refusal sets `refused`
		return Typed.failed;
	}
	if ((doir.core.types.flagsAt(evaluation, valueType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "C-Type: a value of an always-comptime type has no runtime form", "keep this value at comptime instead of calling `std.comptime_to_runtime`"); // a refusal sets `refused`
		return Typed.failed;
	}
	return Typed.typed;
}

private bool isLoadLibrary(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (isStdMember(evaluation, callee, "load_library")) return true;
	char[128] buffer;
	return doir.core.profile.builtinPath(evaluation, callee, buffer) == "load_library";
}

private bool isBytePointerType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	auto store = evaluation.store;
	const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, type);
	if (pointer is null || pointer.kind != doir.core.components.types.PointerKind.pointer) return false;
	immutable pointee = doir.core.types.demandThrough(evaluation, pointer.pointee);
	if (doir.core.types.shapeOf(*store, pointee) != doir.core.types.Shape.base) return false;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, pointee);
	if (definition is null || definition.size != 8) return false;
	immutable flags = doir.core.types.flagsAt(evaluation, pointee, doir.core.positions.end);
	return (flags & (doir.core.components.ast.Flags.Signed | doir.core.components.ast.Flags.Float)) == 0;
}

private Typed typeLoadLibraryCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters) {
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length == 0) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "FP-Library: `load_library` requires at least one candidate library path", "pass one or more comptime `std.null_terminated_string` or `compiler.byte_pointer` paths");
		return Typed.failed;
	}
	foreach (argument; passed) {
		immutable actual = typeOf(evaluation, argument);
		if (actual == ecrs.registry.invalidEntity) return Typed.pending;
		if (generic(evaluation, actual)) return Typed.perSpecialization;
		if (!isBytePointerType(evaluation, actual)) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([argument], "this argument is not a byte pointer")];
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "FP-Library: every path passed to `load_library` must be a `null_terminated_string` or `byte_pointer`", "pass comptime string literals typed as `std.null_terminated_string` or `compiler.byte_pointer`", related[]);
			return Typed.failed;
		}
	}
	Bindings bindings;
	return bindResult(evaluation, call, callee, functionType, parameters, bindings);
}

private bool isAssemblerRegisterPack(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	char[128] buffer;
	const path = doir.core.profile.builtinPath(evaluation, callee, buffer);
	return fp.string.startsWith(path, "assembler.") && fp.string.endsWith(path, "_registers");
}

private Typed typeAssemblerRegisterPackCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters) {
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	foreach (argument; passed) {
		immutable actual = typeOf(evaluation, argument);
		if (actual == ecrs.registry.invalidEntity) return Typed.pending;
		if (generic(evaluation, actual)) return Typed.perSpecialization;
		if (doir.core.types.shapeOf(*evaluation.store, actual) != doir.core.types.Shape.base) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([argument], "this argument is not a register value")];
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "REG-Phys: every argument passed to an assembler register list must be a `compiler.assembler.register`", "pass physical register constants of type `compiler.assembler.register`", related[]);
			return Typed.failed;
		}
	}
	Bindings bindings;
	return bindResult(evaluation, call, callee, functionType, parameters, bindings);
}

// Whether `e` is the function std's namespace `space` declares as `name`, such as `types.pointer`.
private bool isStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] space, const(char)[] name) {
	auto store = evaluation.store;
	auto spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != name) return false;
	auto inside = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	auto above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	if (inside is null || above is null || doir.core.strings.text(*evaluation.strings, inside.value) != space) return false;
	auto top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, above.parent);
	if (top is null || doir.core.strings.text(*evaluation.strings, top.value) != "std") return false;
	auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, above.parent);
	return root !is null && doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

private bool isStdMetaFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] name) {
	auto store = evaluation.store;
	const spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity);
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != name) return false;
	const functionsNs = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	const aboveFunctions = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	if (functionsNs is null || aboveFunctions is null || doir.core.strings.text(*evaluation.strings, functionsNs.value) != "functions") return false;
	const metaNs = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, aboveFunctions.parent);
	const aboveMeta = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, aboveFunctions.parent);
	if (metaNs is null || aboveMeta is null || doir.core.strings.text(*evaluation.strings, metaNs.value) != "meta") return false;
	const top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, aboveMeta.parent);
	const root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, aboveMeta.parent);
	return top !is null && root !is null && doir.core.strings.text(*evaluation.strings, top.value) == "std"
		&& doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

private enum BindArgumentsForm : ubyte { none, direct, metaEntity }

private BindArgumentsForm bindArgumentsFormOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (isStd(evaluation, callee, "functions", "bind_arguments")) return BindArgumentsForm.direct;
	if (isStdMetaFunction(evaluation, callee, "bind_arguments")) return BindArgumentsForm.metaEntity;
	return BindArgumentsForm.none;
}

private Typed typeBindArgumentsCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, BindArgumentsForm form) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	const passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length == 0) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "FP-Bind: `bind_arguments` requires a function as its first argument", "pass a function and zero or more comptime arguments to bind");
		return Typed.failed;
	}
	foreach (i, argument; passed) {
		if (i == 0 && form == BindArgumentsForm.direct && doir.core.modifiers.isOverloadSet(*evaluation.store, through(*evaluation.store, argument)))
			continue;
		immutable actual = typeOf(evaluation, argument);
		if (actual == ecrs.registry.invalidEntity) return Typed.pending;
		if (generic(evaluation, actual)) return Typed.perSpecialization;
	}
	if (form == BindArgumentsForm.metaEntity) {
		Bindings bindings;
		return bindResult(evaluation, call, callee, functionType, parameters, bindings);
	}
	return Typed.typed;
}

private Typed typeIndirectCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType) {
	auto store = evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType);
	if (inputs !is null) {
		immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
		immutable deducedBuiltin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
		immutable packBuiltin = doir.core.resolution.builtinNamed(evaluation, "pack");
		immutable blockBuiltin = doir.core.resolution.builtinNamed(evaluation, "block");
		immutable runtimeVariadic = doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType);
		const parameters = fp.dynarray.slice(inputs.related);
		foreach (index, parameter; parameters) {
			doir.core.types.demand(evaluation, parameter);
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
			if (written is null) return Typed.pending;
			immutable paramType = doir.core.types.demandThrough(evaluation, written.type);
			if (paramType == packBuiltin && runtimeVariadic && index + 1 == parameters.length)
				continue;
			immutable alwaysCt = doir.core.types.isComptimeParameter(evaluation, parameter, paramType);
			if (paramType == typeBuiltin || paramType == deducedBuiltin || paramType == packBuiltin || paramType == blockBuiltin || alwaysCt
				|| doir.core.types.shapeOf(*store, paramType) == doir.core.types.Shape.function_) {
				cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "FP-Call: an indirect call cannot take comptime, block, pack, or function parameters", "bind comptime parameters with `std.functions.bind_arguments` before taking the function's address");
				return Typed.failed;
			}
		}
	}
	return typeFunctionCall(evaluation, call, callee, functionType);
}

// The callee and arguments `e`'s value calls, or a null callee if it calls nothing.
private ecrs.registry.EntityId calleeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref const(ecrs.registry.EntityId)[] arguments) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	return call is null ? ecrs.registry.invalidEntity : through(*store, call.callee);
}

// Pointee of a pointer, array, function pointer, or vector built by `constructor` (`M-Ctor`, `SIMD-Vector`); invalid for distinct copies (`M-Distinct`).
private ecrs.registry.EntityId builtFrom(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type, const(char)[] constructor) {
	auto store = evaluation.store;
	auto pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, type);
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, type);
	if (pointer is null || definition is null) return ecrs.registry.invalidEntity;
	immutable functionPointer = definition.unique == doir.core.components.ast.ReservedUnique.functionPointer;
	immutable structural = definition.unique == doir.core.components.ast.ReservedUnique.structural;
	if (constructor == "pointer" && structural && pointer.kind == doir.core.components.types.PointerKind.pointer) return pointer.pointee;
	if (constructor == "array" && structural && pointer.kind == doir.core.components.types.PointerKind.array) return pointer.pointee;
	if (constructor == "function_pointer" && functionPointer && pointer.kind == doir.core.components.types.PointerKind.functionPointer) return pointer.pointee;
	if (constructor == "vector" && structural && pointer.kind == doir.core.components.types.PointerKind.vector) return pointer.pointee;
	return ecrs.registry.invalidEntity;
}

// Reports whether `candidate` is a function whose declared return type resolves to `type` (a user type former).
private bool isTypeFormerCallee(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId candidate) {
	if (candidate == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, candidate);
	if (declared is null) return false;
	immutable fnType = through(*store, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return false;
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	return returned !is null && through(*store, returned.type) == doir.core.resolution.builtinNamed(evaluation, "type");
}

// Peels one builtin constructor or user type-former pattern `pattern` against concrete `solved` type (`D-Assert`), bounded by `IL-Deduce`.
// bounded: `doir.core.limits.maxDeduce`
private bool peelTypePattern(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] parameters, ref Bindings bindings, ecrs.registry.EntityId solved, ecrs.registry.EntityId pattern, size_t depth) {
	if (solved == ecrs.registry.invalidEntity || pattern == ecrs.registry.invalidEntity || depth >= doir.core.limits.maxDeduce)
		return false;
	auto store = evaluation.store;
	foreach (parameter; parameters)
		if (parameter == pattern && boundTo(bindings, parameter) == ecrs.registry.invalidEntity)
			return bind(bindings, parameter, through(*store, solved));
	const(ecrs.registry.EntityId)[] built;
	immutable constructor = calleeOf(evaluation, pattern, built);
	if (constructor == ecrs.registry.invalidEntity || built.length == 0) return false;
	bool progressed = false;
	static immutable string[4] constructors = ["pointer", "array", "function_pointer", "vector"];
	foreach (name; constructors)
		if (isStd(evaluation, constructor, "types", name)) {
			immutable from = builtFrom(evaluation, solved, name);
			if (from != ecrs.registry.invalidEntity && peelTypePattern(evaluation, parameters, bindings, through(*store, from), built[0], depth + 1))
				progressed = true;
			return progressed;
		}
	if (const formerResults = ecrs.context.findComponent!(doir.core.types.FormerResults)(*store, constructor)) {
		immutable solvedCanonical = through(*store, solved);
		foreach (ref entry; fp.dynarray.slice(formerResults.entries)) {
			const held = fp.dynarray.slice(entry.related);
			if (held.length != built.length + 1) continue;
			if (through(*store, held[0]) != solvedCanonical && !doir.core.types.equivalent(evaluation, held[0], solvedCanonical))
				continue;
			foreach (index, argPattern; built)
				if (peelTypePattern(evaluation, parameters, bindings, through(*store, held[1 + index]), argPattern, depth + 1))
					progressed = true;
			break;
		}
	}
	return progressed;
}

// Solves deduced parameters from leading `assert(is_same_type(P, g(T)), m)` assertions (D-Assert) up to `IL-Deduce` depth.
private void solveByAssertions(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] parameters, ref Bindings bindings) {
	auto store = evaluation.store;
	auto body_ = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, callee);
	if (body_ is null) return;
	bool anyUnbound = false;
	foreach (parameter; parameters)
		if (deduced(evaluation, parameter) && boundTo(bindings, parameter) == ecrs.registry.invalidEntity) {
			anyUnbound = true;
			break;
		}
	if (!anyUnbound) return;
	foreach (peel; 0 .. doir.core.limits.maxDeduce) {
		bool progressed = false;
		foreach (entity; fp.dynarray.slice(body_.related)) {
			// The opening's calls are read once they are resolved.
			doir.core.types.demand(evaluation, entity);
			const(ecrs.registry.EntityId)[] arguments;
			immutable asserted = calleeOf(evaluation, entity, arguments);
			if (asserted == ecrs.registry.invalidEntity) continue;
			if (!isStd(evaluation, asserted, "diagnostics", "assert")) {
				// The opening is the leading run of assertions and the bindings they name.
				if (isStd(evaluation, asserted, "types", "is_same_type") || isStd(evaluation, asserted, "types", "pointer")
					|| isStd(evaluation, asserted, "types", "array") || isStd(evaluation, asserted, "types", "function_pointer")
					|| isStd(evaluation, asserted, "types", "vector") || isTypeFormerCallee(evaluation, asserted))
					continue;
				break;
			}
			if (arguments.length == 0) continue;
			const(ecrs.registry.EntityId)[] compared;
			if (!isStd(evaluation, calleeOf(evaluation, arguments[0], compared), "types", "is_same_type") || compared.length != 2) continue;
			immutable solved = substitute(evaluation, parameters, bindings, compared[0]);
			if (solved != ecrs.registry.invalidEntity && peelTypePattern(evaluation, parameters, bindings, solved, compared[1], 0))
				progressed = true;
		}
		if (!progressed) break;
	}
}

// Reports deduced parameter `p` of `callee` solved by nothing (D-Deduce), noting the opening assertions that could not solve it (D-Assert).
private void reportUnsolved(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId parameter) {
	static immutable string[5] parts = ["D-Deduce: ", "", " of ", "", " is solved by neither the arguments nor the destination; an opening assertion solves it only from a type its constructor built (D-Assert)"];
	immutable ecrs.registry.EntityId[5] entities = [ecrs.registry.invalidEntity, parameter, ecrs.registry.invalidEntity, callee, ecrs.registry.invalidEntity];
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([parameter], "the deduced parameter is declared here")];
	reportBuilt(evaluation, call, parts[], entities[], unsolvedHint, related[]);
}

// Types a call to a bodyless external C variadic prototype whose final parameter is `pack` (`F-Pack`, SysV C variadics).
private Typed typeExternalVariadicCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, const(ecrs.registry.EntityId)[] explicit) {
	auto store = evaluation.store;
	immutable explicitCount = explicit.length;
	immutable fixedCount = explicitCount > 0 ? explicitCount - 1 : 0;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	const passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length < fixedCount) {
		ecrs.registry.EntityId[maxParameters] fixedArgs;
		if (!argumentsOf(evaluation, call, callee, explicit[0 .. fixedCount], fixedArgs)) return Typed.failed;
		return Typed.failed;
	}
	Bindings bindings;
	if (fixedCount > 0) {
		immutable argued = bindArguments(evaluation, call, parameters, explicit[0 .. fixedCount], passed[0 .. fixedCount], bindings);
		if (argued != Typed.typed) return argued;
	}
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	immutable blockBuiltin = doir.core.resolution.builtinNamed(evaluation, "block");
	immutable nsBuiltin = doir.core.resolution.builtinNamed(evaluation, "namespace");
	immutable packBuiltin = doir.core.resolution.builtinNamed(evaluation, "pack");
	immutable voidBuiltin = doir.core.resolution.builtinNamed(evaluation, "void");
	foreach (argument; passed[fixedCount .. $]) {
		immutable actual = typeOf(evaluation, argument);
		if (actual == ecrs.registry.invalidEntity) return Typed.pending;
		if (doir.core.types.isErrorType(*store, actual)) {
			evaluation.poisoned = true;
			continue;
		}
		if (generic(evaluation, actual)) return Typed.perSpecialization;
		immutable alwaysCt = (doir.core.types.flagsAt(evaluation, actual, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
		if (actual == typeBuiltin || actual == deducedBuiltin || actual == blockBuiltin || actual == nsBuiltin || actual == packBuiltin || actual == voidBuiltin
			|| alwaysCt || doir.core.types.shapeOf(*store, actual) == doir.core.types.Shape.function_) {
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "F-Pack: external variadic call argument must be a runtime value", "pass scalar, pointer, or aggregate values to C variadic functions");
			return Typed.failed;
		}
	}
	solveByAssertions(evaluation, callee, parameters, bindings);
	immutable resulted = bindResult(evaluation, call, callee, functionType, parameters, bindings);
	if (resulted != Typed.typed) return resulted;
	foreach (parameter; parameters)
		if (deduced(evaluation, parameter) && boundTo(bindings, parameter) == ecrs.registry.invalidEntity) {
			reportUnsolved(evaluation, call, callee, parameter);
			return Typed.failed;
		}
	return Typed.typed;
}

private bool isJumpTableCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto store = evaluation.store;
	if (evaluation.strings is null) return false;
	const spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, callee);
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, callee);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != "jump_table") return false;
	const top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	const root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	return top !is null && root !is null && doir.core.strings.text(*evaluation.strings, top.value) == "std"
		&& doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

// Types a call to `std.jump_table(index, default_target, targets...)` (`B-Label`, `F-Pack`, `IL-Pack`).
private Typed typeJumpTableCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, const(ecrs.registry.EntityId)[] explicit) {
	auto store = evaluation.store;
	if (explicit.length < 3) return Typed.pending;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	const passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length < 2) {
		ecrs.registry.EntityId[maxParameters] fixedArgs;
		cast(void) argumentsOf(evaluation, call, callee, explicit[0 .. 2], fixedArgs);
		return Typed.failed;
	}
	if (passed.length > doir.core.limits.maxPack) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "IL-Pack: `std.jump_table` exceeds maximum argument count", "pass at most 254 target labels (256 total arguments) or partition with `std/jump_table.doir`");
		return Typed.failed;
	}
	Bindings bindings;
	immutable argued = bindArguments(evaluation, call, parameters, explicit[0 .. 2], passed[0 .. 2], bindings);
	if (argued != Typed.typed) return argued;
	immutable labelType = typeOf(evaluation, explicit[1]);
	if (labelType == ecrs.registry.invalidEntity) return Typed.pending;
	immutable packBuiltin = doir.core.resolution.builtinNamed(evaluation, "pack");
	immutable forwardPack = passed.length == 3 && packBuiltin != ecrs.registry.invalidEntity && typeOf(evaluation, passed[2]) == packBuiltin;
	if (!forwardPack) {
		foreach (argument; passed[2 .. $]) {
			immutable actual = typeOf(evaluation, argument);
			if (actual == ecrs.registry.invalidEntity) return Typed.pending;
			if (doir.core.types.isErrorType(*store, actual)) {
				evaluation.poisoned = true;
				continue;
			}
			if (generic(evaluation, actual)) return Typed.perSpecialization;
			if (!doir.core.types.equivalent(evaluation, labelType, actual)) {
				reportArgument(evaluation, call, argument, explicit[1], labelType, actual);
				return Typed.failed;
			}
		}
	}
	return bindResult(evaluation, call, callee, functionType, parameters, bindings);
}

private bool isExternalVariadicPrototype(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType) {
	if (doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType)) return true;
	if (doir.core.evaluation.hasBody(*evaluation.store, callee)) return false;
	char[128] builtinBuf;
	if (doir.core.profile.builtinPath(evaluation, callee, builtinBuf).length != 0) return false;
	immutable flags = doir.core.types.flagsAt(evaluation, functionType, doir.core.positions.end);
	return (flags & (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) == 0;
}

// Whether `call` spreads values into `last`, a trailing pack: extra arguments, or one non-pack in its place, which the core does not type yet (F-Pack).
private bool spreadsIntoPack(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId last, size_t count) {
	auto store = evaluation.store;
	immutable pack = doir.core.resolution.builtinNamed(evaluation, "pack");
	const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, last);
	if (pack == ecrs.registry.invalidEntity || written is null || through(*store, written.type) != pack) return false;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length != count) return passed.length > count;
	return typeOf(evaluation, passed[$ - 1]) != pack;
}

// Types a call of function `callee`, of function type `functionType`.
private Typed typeFunctionCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, ecrs.registry.EntityId functionType) {
	auto store = evaluation.store;
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType).related);
	if (parameters.length > maxParameters) return Typed.pending;
	ecrs.registry.EntityId[maxParameters] explicit;
	size_t count = 0;
	foreach (parameter; parameters) {
		doir.core.types.demand(evaluation, parameter);
		if (deduced(evaluation, parameter)) continue;
		const type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, parameter);
		if (type is null && written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "pack") return Typed.pending;
		explicit[count++] = parameter;
	}
	// Values spread into a trailing pack are typed for `load_library` (`FP-Library`); other pack spreads wait for `F-Pack`.
	if (count > 0 && isLoadLibrary(evaluation, callee)) {
		auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
		auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
		immutable pack = doir.core.resolution.builtinNamed(evaluation, "pack");
		if (passed.length != 1 || typeOf(evaluation, passed[0]) != pack)
			return typeLoadLibraryCall(evaluation, call, callee, functionType, parameters);
	}
	if (count > 0 && isAssemblerRegisterPack(evaluation, callee)) {
		auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
		auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
		immutable pack = doir.core.resolution.builtinNamed(evaluation, "pack");
		if (passed.length != 1 || typeOf(evaluation, passed[0]) != pack)
			return typeAssemblerRegisterPackCall(evaluation, call, callee, functionType, parameters);
	}
	immutable bindForm = bindArgumentsFormOf(evaluation, callee);
	if (bindForm != BindArgumentsForm.none)
		return typeBindArgumentsCall(evaluation, call, callee, functionType, parameters, bindForm);
	if (count > 0 && isJumpTableCall(evaluation, callee))
		return typeJumpTableCall(evaluation, call, callee, functionType, parameters, explicit[0 .. count]);
	if (count > 0 && isPackParameter(evaluation, explicit[count - 1]) && isExternalVariadicPrototype(evaluation, callee, functionType)) {
		const passedInputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
		const passedSlice = passedInputs is null ? null : fp.dynarray.slice(passedInputs.related);
		immutable packBuiltin = doir.core.resolution.builtinNamed(evaluation, "pack");
		immutable forwardPack = passedSlice.length == count && typeOf(evaluation, passedSlice[$ - 1]) == packBuiltin;
		if (!forwardPack)
			return typeExternalVariadicCall(evaluation, call, callee, functionType, parameters, explicit[0 .. count]);
	}
	if (count > 0 && spreadsIntoPack(evaluation, call, explicit[count - 1], count)) return Typed.pending;
	ecrs.registry.EntityId[maxParameters] arguments;
	if (!argumentsOf(evaluation, call, callee, explicit[0 .. count], arguments)) return Typed.failed;
	Bindings bindings;
	immutable argued = bindArguments(evaluation, call, parameters, explicit[0 .. count], arguments[0 .. count], bindings);
	if (argued != Typed.typed) return argued;
	solveByAssertions(evaluation, callee, parameters, bindings);
	immutable resulted = bindResult(evaluation, call, callee, functionType, parameters, bindings);
	if (resulted != Typed.typed) return resulted;
	foreach (parameter; parameters)
		if (deduced(evaluation, parameter) && boundTo(bindings, parameter) == ecrs.registry.invalidEntity) {
			reportUnsolved(evaluation, call, callee, parameter);
			return Typed.failed;
		}
	return checkToRuntime(evaluation, call, callee, arguments[0 .. count]);
}

// Types the construction of aggregate `type` from the call's arguments, one per field in order, or one for a union's first (TF-Construct).
private Typed typeConstruction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId type) {
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, type, fields)) return Typed.failed;
	immutable union_ = (doir.core.types.flagsAt(evaluation, type, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	auto all = fp.dynarray.slice(fields);
	immutable singleUnionField = union_ && all.length > 0;
	auto expected = singleUnionField ? all[0 .. 1] : all;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, call);
	auto passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (passed.length != expected.length) {
		static immutable string[3] parts = ["TF-Construct: ", "", " is constructed from one value per field, in order"];
		immutable ecrs.registry.EntityId[3] entities = [ecrs.registry.invalidEntity, type, ecrs.registry.invalidEntity];
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([type], "its fields are declared here")];
		reportBuilt(evaluation, call, parts[], entities[], "pass one value for each field, in the order the fields are declared; a union takes one for its first", related[]);
		return Typed.failed;
	}
	foreach (i, fixture; expected) {
		immutable want = typeOf(evaluation, fixture), got = typeOf(evaluation, passed[i]);
		if (want == ecrs.registry.invalidEntity || got == ecrs.registry.invalidEntity) return Typed.pending;
		if (!doir.core.types.equivalent(evaluation, want, got)) {
			reportArgument(evaluation, call, passed[i], fixture, want, got);
			return Typed.failed;
		}
	}
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	if (written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
		if (ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([type])) && doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, call)) return Typed.typed;
		evaluation.refused = true;
		return Typed.failed;
	}
	immutable destination = typeOf(evaluation, call);
	if (destination == ecrs.registry.invalidEntity || doir.core.types.equivalent(evaluation, destination, type)) return destination == ecrs.registry.invalidEntity ? Typed.pending : Typed.typed;
	static immutable string[5] parts = ["S-Assign: this constructs ", "", ", which a destination of ", "", " cannot receive"];
	immutable ecrs.registry.EntityId[5] entities = [ecrs.registry.invalidEntity, type, ecrs.registry.invalidEntity, destination, ecrs.registry.invalidEntity];
	reportBuilt(evaluation, call, parts[], entities[], resultHint);
	return Typed.failed;
}

private enum CandidateFit : ubyte { none, exact, generic, perSpecialization, pending }

private bool hasDefaultValue(ref const ecrs.context.Context store, ecrs.registry.EntityId parameter) {
	return ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, parameter)
		|| ecrs.context.hasComponent!(doir.core.components.ast.LookupValue)(store, parameter);
}

private bool isPackParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameter) {
	auto store = evaluation.store;
	immutable pack = doir.core.resolution.builtinNamed(evaluation, "pack");
	if (const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter))
		return pack != ecrs.registry.invalidEntity && through(*store, written.type) == pack;
	if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, parameter))
		return evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, lookup.name) == "pack";
	return false;
}

private bool namesAnyParameter(const(ecrs.registry.EntityId)[] parameters, ecrs.registry.EntityId writtenType) {
	foreach (parameter; parameters)
		if (parameter == writtenType) return true;
	return false;
}

private CandidateFit matchOverloadCandidate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId member, const(ecrs.registry.EntityId)[] passed) {
	auto store = evaluation.store;
	immutable functionType = typeOf(evaluation, member);
	if (functionType == ecrs.registry.invalidEntity) return CandidateFit.pending;
	doir.core.types.demand(evaluation, functionType);
	if (doir.core.types.shapeOf(*store, functionType) != doir.core.types.Shape.function_) return CandidateFit.none;
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType).related);
	if (parameters.length > maxParameters) return CandidateFit.pending;
	ecrs.registry.EntityId[maxParameters] explicit;
	size_t count = 0;
	foreach (parameter; parameters) {
		doir.core.types.demand(evaluation, parameter);
		if (!deduced(evaluation, parameter)) explicit[count++] = parameter;
	}
	immutable hasPack = count > 0 && isPackParameter(evaluation, explicit[count - 1]);
	immutable fixedCount = hasPack ? count - 1 : count;
	if (!hasPack && passed.length > fixedCount) return CandidateFit.none;
	foreach (i; passed.length .. fixedCount)
		if (!hasDefaultValue(*store, explicit[i])) return CandidateFit.none;
	Bindings bindings;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	bool isExact = !hasPack;
	foreach (i; 0 .. fixedCount) {
		if (i >= passed.length) continue;
		immutable parameter = explicit[i], argument = passed[i];
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written is null) return CandidateFit.pending;
		if (namesAnyParameter(parameters, written.type)) isExact = false;
		if (through(*store, written.type) == typeBuiltin && !bind(bindings, parameter, through(*store, argument)))
			return CandidateFit.pending;
		immutable actual = typeOf(evaluation, argument);
		if (actual == ecrs.registry.invalidEntity) return CandidateFit.pending;
		if (generic(evaluation, actual)) return CandidateFit.perSpecialization;
		immutable expected = substitute(evaluation, parameters, bindings, written.type);
		if (expected == ecrs.registry.invalidEntity) {
			if (!namesAnyParameter(parameters, written.type) || !bind(bindings, written.type, actual))
				return CandidateFit.none;
			continue;
		}
		if (!doir.core.types.equivalent(evaluation, expected, actual)) return CandidateFit.none;
	}
	return isExact ? CandidateFit.exact : CandidateFit.generic;
}

private void reportOverloadTie(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(ecrs.registry.EntityId)[] winners, bool exactTier) {
	doir.core.diagnostics.Related[8] related;
	size_t count = 0;
	foreach (member; winners)
		if (count < related.length) related[count++] = doir.core.diagnostics.Related([member], "viable member declared here");
	const message = exactTier
		? "TF-Overload: ambiguous call to overload set: multiple exact members match these arguments"
		: "TF-Overload: ambiguous call to overload set: multiple generic members match these arguments";
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, "add a more specific exact overload or call one of the members directly", related[0 .. count]);
}

/// Selects the unique winning member of overload set `setEntity` for `call` at lexical position `at` (`TF-Overload`).
/// Reports `TF-Overload` when zero members match or when multiple members tie in the winning tier.
///
/// Params:
///   evaluation = Core evaluation owning the store and diagnostics.
///   call = Call declaration targeting the overload set.
///   setEntity = Overload set entity.
///   at = Lexical position of `call`.
///
/// Returns: Selected member function entity and resolution status.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.positions;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(selectOverload(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store), doir.core.positions.end).status == doir.core.evaluation.OverloadStatus.failed);
/// ---
doir.core.evaluation.OverloadSelection selectOverload(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId setEntity, doir.core.positions.Position at) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) exact;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) genericMatches;
	scope(exit) {
		fp.dynarray.free(members);
		fp.dynarray.free(exact);
		fp.dynarray.free(genericMatches);
	}
	if (!doir.core.modifiers.overloadsAt(evaluation, setEntity, at, members))
		return doir.core.evaluation.OverloadSelection.init;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	const passed = inputs is null ? null : fp.dynarray.slice(inputs.related);
	foreach (member; fp.dynarray.slice(members)) {
		final switch (matchOverloadCandidate(evaluation, member, passed)) {
			case CandidateFit.none: break;
			case CandidateFit.perSpecialization: return doir.core.evaluation.OverloadSelection(ecrs.registry.invalidEntity, doir.core.evaluation.OverloadStatus.perSpecialization);
			case CandidateFit.pending: return doir.core.evaluation.OverloadSelection(ecrs.registry.invalidEntity, doir.core.evaluation.OverloadStatus.pending);
			case CandidateFit.exact:
				if (!fp.dynarray.pushBack(exact, member)) { evaluation.refused = true; return doir.core.evaluation.OverloadSelection.init; }
				break;
			case CandidateFit.generic:
				if (!fp.dynarray.pushBack(genericMatches, member)) { evaluation.refused = true; return doir.core.evaluation.OverloadSelection.init; }
				break;
		}
	}
	if (fp.dynarray.size(exact) == 1)
		return doir.core.evaluation.OverloadSelection(exact[0], doir.core.evaluation.OverloadStatus.resolved);
	if (fp.dynarray.size(exact) > 1) {
		reportOverloadTie(evaluation, call, fp.dynarray.slice(exact), true);
		return doir.core.evaluation.OverloadSelection.init;
	}
	if (fp.dynarray.size(genericMatches) == 1)
		return doir.core.evaluation.OverloadSelection(genericMatches[0], doir.core.evaluation.OverloadStatus.resolved);
	if (fp.dynarray.size(genericMatches) > 1) {
		reportOverloadTie(evaluation, call, fp.dynarray.slice(genericMatches), false);
		return doir.core.evaluation.OverloadSelection.init;
	}
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "TF-Overload: no member of this overload set matches the call's arguments", "add a matching member to the overload set above this call");
	return doir.core.evaluation.OverloadSelection.init;
}

/// Types the call `declaration` holds, its callee and arguments already resolved: a function call's arguments against its parameters and its result against the destination, deducing what is deduced, or an aggregate's construction against its fields.
/// A `_` destination is given the call's type; an overload-set callee resolves its winning member at the call's lexical position (`TF-Overload`).
/// Returns `Typed.notACall` for a declaration that calls nothing, `Typed.pending` for what the core does not type yet, such as a pack or a callee that is neither a function nor an aggregate, and `Typed.failed` for a call that does not agree, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: The computed result.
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
Typed typeCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return Typed.notACall;
	if (evaluation.strings is null) return Typed.pending;
	ecrs.registry.EntityId callee = through(*store, call.callee);
	if (!doir.core.evaluation.read(evaluation, log, callee)) return Typed.failed;
	doir.core.types.demand(evaluation, callee);
	callee = through(*store, callee);
	if (doir.core.modifiers.isOverloadSet(*store, callee)) {
		const pos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, declaration);
		immutable at = pos is null ? doir.core.positions.end : pos.at;
		immutable picked = evaluation.demand.resolveOverload !is null
			? evaluation.demand.resolveOverload(evaluation.demand.context, declaration, callee, at)
			: selectOverload(evaluation, declaration, callee, at);
		final switch (picked.status) {
			case doir.core.evaluation.OverloadStatus.failed: return Typed.failed;
			case doir.core.evaluation.OverloadStatus.perSpecialization: return Typed.perSpecialization;
			case doir.core.evaluation.OverloadStatus.pending: return Typed.pending;
			case doir.core.evaluation.OverloadStatus.resolved: break;
		}
		if (!ecrs.context.setComponent!(doir.core.components.ast.Call)(*store, declaration, doir.core.components.ast.Call([picked.chosen]))
			|| !doir.core.evaluation.read(evaluation, log, picked.chosen)) {
			evaluation.refused = true;
			return Typed.failed;
		}
		callee = picked.chosen;
	}
	if (doir.core.types.isErrorType(*store, callee))
		return poisonCallResult(evaluation, declaration, callee);
	if (doir.core.types.shapeOf(*store, callee) == doir.core.types.Shape.aggregate) return typeConstruction(evaluation, declaration, callee);
	immutable functionType = typeOf(evaluation, callee);
	if (functionType == ecrs.registry.invalidEntity) return Typed.pending;
	if (doir.core.types.isErrorType(*store, functionType))
		return poisonCallResult(evaluation, declaration, functionType);
	// A function type shared by name is resolved when it is evaluated, its parameters and return type with it.
	doir.core.types.demand(evaluation, functionType);
	immutable calleeShape = doir.core.types.shapeOf(*store, functionType);
	if (calleeShape == doir.core.types.Shape.pointer) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, functionType);
		if (pointer !is null && pointer.kind == doir.core.components.types.PointerKind.functionPointer) {
			immutable pointeeType = doir.core.types.demandThrough(evaluation, pointer.pointee);
			if (doir.core.types.shapeOf(*store, pointeeType) == doir.core.types.Shape.function_)
				return typeIndirectCall(evaluation, declaration, callee, pointeeType);
		}
	}
	if (calleeShape != doir.core.types.Shape.function_) return Typed.pending;
	return typeFunctionCall(evaluation, declaration, callee, functionType);
}

private Typed poisonCallResult(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId errorType) {
	evaluation.poisoned = true;
	auto store = evaluation.store;
	const written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	if (written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_") {
		if (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([errorType]))
			|| !doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeOf, doir.core.components.ast.LookupTypeOf)(evaluation, call)) {
			evaluation.refused = true;
			return Typed.failed;
		}
	}
	return Typed.typed;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.semantics;

	// The builtin block's part the tests need.
	private enum builtinText = "type : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\n_ : type = {}\ncompiler : namespace = {\n\tbase_type : type\n\tsigned_base_type : type\n\tfloat_base_type : type\n\tpointer : type\n}\n";

	// Integer and float types of several widths, a byte pointer, and std's few names D-Assert reads.
	private enum preludeText = "%1 : u64 = 1\n%8 : u64 = 8\n%16 : u64 = 16\n%32 : u64 = 32\n%64 : u64 = 64\nu1 : type = compiler.base_type(%1, %1)\nu8 : type = compiler.base_type(%8, %8)\nu16 : type = compiler.base_type(%16, %16)\nu32 : type = compiler.base_type(%32, %32)\nu64 : type = compiler.base_type(%64, %64)\n"
		~ "i8 : type = compiler.signed_base_type(%8, %8)\nf64 : type = compiler.float_base_type(%64, %64)\nbytes : type = compiler.pointer(u8)\n"
		~ "std : namespace = {\n\treturn : (T: deduced type, v: T) -> T\n\ttypes : namespace = {\n\t\tpointer : (in: type) -> type\n\t\tis_same_type : (a: type, b: type) -> u1\n\t}\n\tdiagnostics : namespace = {\n\t\tassert : (condition: u1, message: bytes) -> u1\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId root;
	}

	private void setUp(ref Fixture fixture, const(char)[] text) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fp.string.String all;
		scope(exit) fp.string.free(all);
		assert(fp.string.concatenate(all, preludeText), "fp.string.concatenate(all, preludeText)");
		assert(fp.string.concatenate(all, text), "fp.string.concatenate(all, text)");

		fixture.root = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, fp.string.slice(all)).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "doir.core.evaluation.addLevel(f.evaluation, f.root)");

		assert(doir.core.evaluation.addLevel(fixture.evaluation, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, builtinText).get.root), "doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.p...");

	}

	private void tearDown(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	// The declaration named `name` at the root.
	private ecrs.registry.EntityId named(ref Fixture fixture, const(char)[] name) {
		immutable id = doir.core.strings.find(fixture.strings, name);
		foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related)) {
			const declEntity = ecrs.context.findComponent!(doir.core.components.ast.Name)(fixture.store, entity);
			if (declEntity !is null && declEntity.value == id) return entity;
		}
		assert(false, "no such declaration");
	}

	// Evaluates `name` and gives the one diagnostic it reported, or null if it reported none.
	private const(doir.core.diagnostics.Diagnostic)* evaluated(ref Fixture fixture, const(char)[] name) {
		immutable before = fp.dynarray.size(fixture.evaluation.diagnostics);
		cast(void) doir.core.semantics.evaluate(fixture.evaluation, named(fixture, name), null);
		immutable after = fp.dynarray.size(fixture.evaluation.diagnostics);
		assert(after <= before + 1, "a declaration reported more than once");
		return after == before ? null : &fixture.evaluation.diagnostics[before];
	}
}

@system unittest { // seeded: a literal fits a type exactly when a model of V-Literal says it does
	static import fp.algorithms;
	static immutable string[5] types = ["u1", "u8", "u16", "u32", "i8"];
	static immutable ulong[5] bits = [1, 8, 16, 32, 8];
	auto random = fp.algorithms.createRandom(0x11E7);
	fp.string.String text;
	scope(exit) fp.string.free(text);
	ulong[64] values;
	size_t[64] kinds;
	foreach (size_t i; 0 .. values.length) {
		kinds[i] = fp.algorithms.randomBelow(random, types.length);
		immutable width = fp.algorithms.randomBelow(random, 40);
		values[i] = fp.algorithms.nextRandom(random) & ((1UL << width) - 1);
		auto line = fp.string.format("v%zu : %s = %llu\n", i, types[kinds[i]].ptr, values[i]);
		assert(fp.string.concatenate(text, fp.string.slice(line.get)), "fp.string.concatenate(text, fp.string.slice(line.get))");

		fp.string.free(line.get);
	}
	Fixture fixture;
	setUp(fixture, fp.string.slice(text));
	scope(exit) tearDown(fixture);
	foreach (size_t i; 0 .. values.length) {
		auto line = fp.string.format("v%zu", i);
		scope(exit) fp.string.free(line.get);
		auto diagnostic = evaluated(fixture, fp.string.slice(line.get));
		immutable fits = values[i] < (1UL << bits[kinds[i]]);
		assert((diagnostic is null) == fits, "(d is null) == fits");

		if (diagnostic !is null) {
			assert(fp.string.startsWith(fp.string.slice(diagnostic.message), "V-Literal: this literal does not fit `"), "literal error message");
			assert(fp.string.slice(diagnostic.hint) == literalHint, "literal error hint");
		}
	}
}

@system unittest { // literals of other kinds: floats only into floats, strings into a pointer to an 8-bit type, and never `_`
	Fixture fixture;
	setUp(fixture, "half : f64 = 0.5\nhalfInt : u8 = 0.5\ntext : bytes = \"hi\"\ntextInt : u64 = \"hi\"\nnone : _ = 1\nchar : u8 = 'a'\n");
	scope(exit) tearDown(fixture);
	assert(evaluated(fixture, "half") is null, "evaluated(f, \"half\") is null");
	assert(evaluated(fixture, "text") is null, "evaluated(f, \"text\") is null");
	assert(evaluated(fixture, "char") is null, "evaluated(f, \"char\") is null");

	assert(evaluated(fixture, "halfInt") !is null, "evaluated(f, \"halfInt\") !is null");
	assert(evaluated(fixture, "textInt") !is null, "evaluated(f, \"textInt\") !is null");

	auto placeholder = evaluated(fixture, "none");
	assert(fp.string.startsWith(fp.string.slice(placeholder.message), "V-Literal: "), "fp.string.startsWith(fp.string.slice(placeholder.message), \"...");
	assert(fp.string.slice(placeholder.hint) == placeholderHint, "fp.string.slice(placeholder.hint) == placeholderHint");

}

@system unittest { // calls: arguments, results, arity, construction, deduction, defaults
	Fixture fixture;
	setUp(fixture, "takesWide : (n: u64) -> u64\ntakesSigned : (n: i8) -> u8\nnarrow : u8 = 1\nsigned : i8 = 1\nwide : u64 = 1\n"
		~ "badArgument : u64 = takesWide(narrow)\nbadSign : u8 = takesSigned(narrow)\nbadResult : u8 = takesWide(wide)\ngoodResult : u8 = takesSigned(signed)\n"
		~ "tooMany : u8 = takesSigned(signed, signed)\npair : type = {\n\ta : u8\n\tb : u8\n}\nhalf : pair = pair(narrow)\nwhole : pair = pair(narrow, narrow)\n"
		~ "identity : (T: deduced type, v: T) -> T\nsame : u8 = identity(narrow)\nmismatch : u64 = identity(narrow)\nplaced : _ = identity(signed)\n"
		~ "make : (T: deduced type) -> T\nunsolved : _ = make()\nsolved : u8 = make()\nanything : () -> _\nnothing : _ = anything()\n"
		~ "defaulted : (a: u8, b: u8 = 2) -> u8\nomitted : u8 = defaulted(narrow)\n"
		~ "deref : (T: deduced type, Tptr: deduced type, p: Tptr) -> T = {\n\tbuilt : type = std.types.pointer(T)\n\tsame : u1 = std.types.is_same_type(Tptr, built)\n\tmessage : bytes = \"not a pointer to T\"\n\t_ : u1 = std.diagnostics.assert(same, message)\n}\nthrough : bytes = \"x\"\nloaded : _ = deref(through)\n");
	scope(exit) tearDown(fixture);
	auto argument = evaluated(fixture, "badArgument");
	assert(fp.string.slice(argument.message) == "S-Struct: this passes `u8`, not `u64`, which its parameter takes", "fp.string.slice(argument.message) == \"S-Struct: this passes ...");
	assert(fp.string.slice(argument.hint) == argumentHint, "fp.string.slice(argument.hint) == argumentHint");

	assert(argument.annotations[0].target == named(fixture, "narrow"), "argument.annotations[0].target == named(f, \"narrow\")");
	assert(fp.string.slice(argument.annotations[1].message) == "the parameter is declared here", "fp.string.slice(argument.annotations[1].message) == \"the par...");

	assert(fp.string.slice(evaluated(fixture, "badSign").message) == "S-Struct: this passes `u8`, not `i8`, which its parameter takes; signedness and floats are part of a type's identity (S-Numeric)", "fp.string.slice(evaluated(f, \"badSign\").message) == \"S-Str...");

	auto result = evaluated(fixture, "badResult");
	assert(fp.string.slice(result.message) == "S-Assign: this call returns `u64`, which a destination of `u8` cannot receive", "fp.string.slice(result.message) == \"S-Assign: this call retu...");
	assert(fp.string.slice(result.hint) == resultHint, "fp.string.slice(result.hint) == resultHint");

	assert(evaluated(fixture, "goodResult") is null, "evaluated(f, \"goodResult\") is null");
	assert(fp.string.slice(evaluated(fixture, "tooMany").hint) == arityHint, "fp.string.slice(evaluated(f, \"tooMany\").hint) == arityHint");

	auto construction = evaluated(fixture, "half");
	assert(fp.string.slice(construction.message) == "TF-Construct: `pair` is constructed from one value per field, in order", "fp.string.slice(construction.message) == \"TF-Construct: `pai...");
	assert(construction.annotations[0].target == named(fixture, "pair"), "construction.annotations[0].target == named(f, \"pair\")");

	assert(evaluated(fixture, "whole") is null, "evaluated(f, \"whole\") is null");
	assert(evaluated(fixture, "same") is null, "evaluated(f, \"same\") is null");

	assert(fp.string.startsWith(fp.string.slice(evaluated(fixture, "mismatch").message), "S-Assign: "), "a deduced return is the argument's type");
	assert(evaluated(fixture, "placed") is null, "a `_` destination takes the call's type");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, named(fixture, "placed")).type == named(fixture, "i8"), "a `_` destination takes the call's type");

	auto unsolved = evaluated(fixture, "unsolved");
	assert(fp.string.startsWith(fp.string.slice(unsolved.message), "D-Deduce: `T` of `make` is solved by neither"), "fp.string.startsWith(fp.string.slice(unsolved.message), \"D-D...");
	assert(fp.string.slice(unsolved.hint) == unsolvedHint, "fp.string.slice(unsolved.hint) == unsolvedHint");

	assert(evaluated(fixture, "solved") is null, "the destination solves a deduced return");
	assert(fp.string.startsWith(fp.string.slice(evaluated(fixture, "nothing").message), "D-Deduce: the return type of `anything` is solved by neither the arguments nor the destination, which is `_` (D-Return)"), "fp.string.startsWith(fp.string.slice(evaluated(f, \"nothing\"...");

	assert(evaluated(fixture, "omitted") is null, "an omitted trailing argument takes its default (F-Default)");
	assert(evaluated(fixture, "loaded") is null, "the opening assertion solves T from the pointer (D-Assert)");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, named(fixture, "loaded")).type == named(fixture, "u8"), "the opening assertion solves T from the pointer (D-Assert)");
}

@system unittest { // D-Assert: opening assertions invert arbitrary user type formers via FormerResults, including nested patterns
	Fixture fixture;
	setUp(fixture,
		"make_pair : (A: type, B: type) -> type = {\n"
		~ "\tpair : type = {\n\t\tfirst : A\n\t\tsecond : B\n\t}\n"
		~ "\t_ : _ = std.return(pair)\n}\n"
		~ "pair_t : type = make_pair(u8, u64)\n"
		~ "pair_ptr_t : type = compiler.pointer(pair_t)\n"
		~ "first_of : (A: deduced type, B: deduced type, P: deduced type, v: P) -> A = {\n"
		~ "\tpat : type = make_pair(A, B)\n"
		~ "\tsame : u1 = std.types.is_same_type(P, pat)\n"
		~ "\tmsg : bytes = \"expected make_pair(A, B)\"\n"
		~ "\t_ : u1 = std.diagnostics.assert(same, msg)\n}\n"
		~ "second_of_ptr : (A: deduced type, B: deduced type, P: deduced type, v: P) -> B = {\n"
		~ "\tinner : type = make_pair(A, B)\n"
		~ "\touter : type = std.types.pointer(inner)\n"
		~ "\tsame : u1 = std.types.is_same_type(P, outer)\n"
		~ "\tmsg : bytes = \"expected pointer(make_pair(A, B))\"\n"
		~ "\t_ : u1 = std.diagnostics.assert(same, msg)\n}\n"
		~ "p : pair_t\n"
		~ "pp : pair_ptr_t\n"
		~ "got_first : _ = first_of(p)\n"
		~ "got_second : _ = second_of_ptr(pp)\n");
	scope(exit) tearDown(fixture);
	assert(evaluated(fixture, "pair_t") is null, "pair_t evaluates");
	assert(evaluated(fixture, "pair_ptr_t") is null, "pair_ptr_t evaluates");
	assert(evaluated(fixture, "got_first") is null, "D-Assert deduces A and B from user type former make_pair");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, named(fixture, "got_first")).type == named(fixture, "u8"), "got_first has deduced type u8");
	assert(evaluated(fixture, "got_second") is null, "D-Assert deduces nested pointer(make_pair(A, B))");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, named(fixture, "got_second")).type == named(fixture, "u64"), "got_second has deduced type u64");
}
