/// The `HostServices` table (`H-Services`, `H-ABI`): one C-compatible entry per host hook of `reference/host.doir`, looked up by its name and the table's revision, never by position, so Mizu (Phase 7) and the JIT (Phase 10) reach every hook's one implementation.
///
/// An entry takes the written arguments of a call as comptime values, an entity crossing as the binding it names (`MEM-Escape`), and gives one back; it runs where `site`, the declaration being folded, is, so its effects are positioned there (`C-Order`).
/// The entries over the store and its types are implemented here; looking up any other name `doir.core.host_names` lists gives none, and a call of it waits for a comptime host.
///
/// Examples:
/// ---
/// assert(find(table, "meta.types.is_same_type", doir.core.host_names.hostRevision) !is null);
/// assert(find(table, "meta.types.is_same_type", doir.core.host_names.hostRevision + 1) is null);
/// ---
module doir.core.host;

static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;

static import doir.core.host_names;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.modifiers;
static import doir.core.primitives;
static import doir.core.types;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;
public import doir.core.components.semantics : Comptime, ComptimeKind;

@nogc nothrow:


// --- the table ---------------------------------------------------------------

/// How a hook went.
enum HookResult : int {
	done, /// `result` is the call's value.
	failed, /// The call is ill-formed, reported at `site`, or an allocation was refused.
	pending, /// It needs what the core does not do yet.
}

/// A hook: `host` is the `doir.core.evaluation.Evaluation` folding the call, `site` the declaration it is folded for, `call` the declaration holding the call, `prototype` the hook's declaration, and `arguments` the call's written arguments.
alias Hook = extern(C) HookResult function(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) @nogc nothrow;

/// One entry of the table: a hook's name, its path below `std`, and its implementation.
struct Entry {
	string name; /// As `doir.core.host_names.hookNames` spells it.
	Hook hook; /// The implementation.
}

/// The table: the revision of `reference/host.doir` it implements, and its entries.
struct HostServices {
	uint revision; /// Which revision of `reference/host.doir` it is (`H-ABI`).
	const(Entry)[] entries; /// Its entries, in no particular order.
}

/// The hook named `name` that `services` provides for `revision`, or null if it provides none: a name it does not implement, or a revision it is not (`H-ABI`).
///
/// Examples:
/// ---
/// assert(find(table, "import", doir.core.host_names.hostRevision) is null, "the core reads no imports yet (roadmap.md Phase 7)");
/// ---
Hook find(ref const HostServices services, const(char)[] name, uint revision) {
	if (revision != services.revision) return null;
	foreach (ref entry; services.entries)
		if (entry.name == name) return entry.hook;
	return null;
}


// --- helpers -----------------------------------------------------------------

private ref doir.core.evaluation.Evaluation evaluationOf(void* host) @trusted {
	assert(host !is null, "doir.core.host: a hook called with no evaluation");
	return *cast(doir.core.evaluation.Evaluation*) host;
}


// Where a read made for `site` happens: its position, or `end` for one with none (C-Order, M-Lexical).
private doir.core.positions.Position positionOf(ref doir.core.evaluation.Evaluation evaluation, EntityId site) {
	auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, site);
	return key is null ? doir.core.positions.end : key.at;
}

// The type argument `i` names, evaluated and through its aliases; invalid if it is no type, which is reported at `site` (M-Ctor).
private EntityId typeArgument(ref doir.core.evaluation.Evaluation evaluation, EntityId site, const(Comptime)[] arguments, size_t i) {
	if (i < arguments.length && arguments[i].kind == ComptimeKind.entity) {
		immutable t = doir.core.types.demandThrough(evaluation, arguments[i].entity);
		if (doir.core.types.shapeOf(*evaluation.store, t) != doir.core.types.Shape.none) return t;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Ctor: a type is expected here, and this is a value", "pass a type, a name bound to one, or a type former's result"); // a refusal sets `refused`
	return invalidEntity;
}

private HookResult answer(Comptime* result, Comptime value) @trusted {
	*result = value;
	return HookResult.done;
}

private const(Comptime)[] argumentsOf(const(Comptime)* arguments, size_t count) @trusted {
	return arguments is null ? null : arguments[0 .. count];
}


// --- reflection --------------------------------------------------------------

// meta.entity_of and meta.from_entity: a binding's entity is the binding, and an entity stands for the binding it names.
private extern(C) HookResult identity(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != ComptimeKind.entity) return HookResult.pending;
	return answer(result, given[0]);
}

// meta.type_of: the type a binding is declared with.
private extern(C) HookResult typeOfHook(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != ComptimeKind.entity) return HookResult.pending;
	doir.core.types.demand(*evaluation, given[0].entity);
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, given[0].entity);
	return type is null ? HookResult.pending : answer(result, Comptime([type.type], 0, ComptimeKind.entity));
}


// --- type constructors -------------------------------------------------------

// meta.types.pointer, array and function_pointer: the type built from the argument, one per argument (M-Ctor, TF-Memo).
private HookResult construct(void* host, EntityId site, EntityId prototype, const(Comptime)[] given, bool array, size_t unique, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	immutable t = typeArgument(*evaluation, site, given, 0);
	if (t == invalidEntity) return HookResult.failed;
	enum ulong pointerBits = size_t.sizeof * 8;
	if (!array) {
		immutable made = doir.core.types.constructed(*evaluation, prototype, site, t, 0, unique, doir.core.types.Layout(pointerBits, pointerBits));
		return made == invalidEntity ? HookResult.failed : answer(result, Comptime([made], 0, ComptimeKind.entity));
	}
	if (given.length != 2 || given[1].kind != ComptimeKind.integer || given[1].bits == 0) return HookResult.pending;
	auto element = doir.core.types.layoutOf(*evaluation, t);
	if (element.isNull) return HookResult.failed;
	immutable elementStride = doir.core.types.stride(element.get);
	if (elementStride > 0 && given[1].bits > size_t.max / elementStride) return HookResult.failed;
	immutable layout = doir.core.types.Layout(given[1].bits * elementStride, doir.core.types.storedAlignment(element.get));
	immutable made = doir.core.types.constructed(*evaluation, prototype, site, t, given[1].bits, unique, layout);
	return made == invalidEntity ? HookResult.failed : answer(result, Comptime([made], 0, ComptimeKind.entity));
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult constructHook(bool array, size_t unique)(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	return construct(host, site, prototype, argumentsOf(arguments, count), array, unique, result);
}

// meta.types.distinct_copy: a new type with the argument's layout, pointee, flags and fields, and a fresh discriminator (M-Distinct).
private extern(C) HookResult distinctCopy(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	immutable t = typeArgument(*evaluation, site, argumentsOf(arguments, count), 0);
	if (t == invalidEntity) return HookResult.failed;
	auto layout = doir.core.types.layoutOf(*evaluation, t);
	if (layout.isNull) return HookResult.failed;
	immutable shape = doir.core.types.shapeOf(*store, t);
	if (shape == doir.core.types.Shape.aggregate || shape == doir.core.types.Shape.function_) return HookResult.pending;
	immutable copy = ecrs.context.addEntity(*store);
	immutable unique = doir.core.types.freshUnique(*evaluation);
	bool made = copy != invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, copy, doir.core.components.ast.TypeDefinition(cast(size_t) layout.get.size, cast(size_t) layout.get.alignment, unique))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, copy, doir.core.components.semantics.MadeFor([site]));
	if (auto pointer = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*store, t))
		made = made && ecrs.context.setComponent!(doir.core.components.types.Pointer)(*store, copy, *pointer);
	immutable flags = doir.core.types.flagsAt(*evaluation, t, positionOf(*evaluation, site));
	made = made && (flags == 0 || ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, copy, doir.core.components.ast.Flags(flags)));
	if (made) return answer(result, Comptime([copy], 0, ComptimeKind.entity));
	if (copy != invalidEntity) ecrs.context.removeEntity(*store, copy);
	evaluation.refused = true;
	return HookResult.failed;
}


// --- modifiers ---------------------------------------------------------------

// A flag modifier, applied from `site` (M-Flag); the result is what it modified.
private HookResult modify(void* host, EntityId site, const(Comptime)[] given, uint flag, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	immutable t = typeArgument(*evaluation, site, given, 0);
	if (t == invalidEntity) return HookResult.failed;
	return doir.core.modifiers.apply(*evaluation, site, t, flag) ? answer(result, Comptime([t], 0, ComptimeKind.entity)) : HookResult.failed;
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult modifyHook(uint flag)(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	return modify(host, site, argumentsOf(arguments, count), flag, result);
}


// --- type queries ------------------------------------------------------------

/// What a type query of `meta.types` asks.
private enum Query : ubyte { size, alignment, stride, isType, isPointer, isArray, hasFields, isUnion, isPacked, pointee, length, fieldCount, isInteger, isFloat, isSigned, isUnsigned }

// Answers `query` about the argument, read at `site` (M-Lexical).
private HookResult ask(void* host, EntityId site, const(Comptime)[] given, Query query, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	if (query == Query.isType) {
		if (given.length != 1 || given[0].kind != ComptimeKind.entity) return HookResult.pending;
		immutable resolved = doir.core.types.demandThrough(*evaluation, given[0].entity);
		return answer(result, Comptime([invalidEntity], doir.core.types.shapeOf(*store, resolved) != doir.core.types.Shape.none, ComptimeKind.integer));
	}
	immutable t = typeArgument(*evaluation, site, given, 0);
	if (t == invalidEntity) return HookResult.failed;
	immutable at = positionOf(*evaluation, site);
	immutable shape = doir.core.types.shapeOf(*store, t);
	immutable flags = doir.core.types.flagsAt(*evaluation, t, at);
	auto pointer = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*store, t);
	immutable numeric = shape == doir.core.types.Shape.base;
	final switch (query) {
		case Query.size, Query.alignment, Query.stride:
			auto layout = doir.core.types.layoutOf(*evaluation, t, at);
			if (layout.isNull) return HookResult.failed;
			return answer(result, Comptime([invalidEntity], query == Query.size ? layout.get.size : query == Query.alignment ? layout.get.alignment : doir.core.types.stride(layout.get), ComptimeKind.integer));
		case Query.isType: assert(false, "doir.core.host: answered above");
		case Query.isPointer: return answer(result, Comptime([invalidEntity], pointer !is null && pointer.length == 0, ComptimeKind.integer));
		case Query.isArray: return answer(result, Comptime([invalidEntity], pointer !is null && pointer.length != 0, ComptimeKind.integer));
		case Query.hasFields: return answer(result, Comptime([invalidEntity], shape == doir.core.types.Shape.aggregate, ComptimeKind.integer));
		case Query.isUnion: return answer(result, Comptime([invalidEntity], (flags & doir.core.components.ast.Flags.Union) != 0, ComptimeKind.integer));
		case Query.isPacked: return answer(result, Comptime([invalidEntity], (flags & doir.core.components.ast.Flags.Packed) != 0, ComptimeKind.integer));
		case Query.pointee: return pointer is null ? HookResult.pending : answer(result, Comptime([pointer.pointee], 0, ComptimeKind.entity));
		case Query.length: return pointer is null ? HookResult.pending : answer(result, Comptime([invalidEntity], pointer.length, ComptimeKind.integer));
		case Query.fieldCount:
			EntityId* fields = null;
			scope(exit) fp.dynarray.free(fields);
			if (!doir.core.types.fieldsOf(*evaluation, t, fields)) return HookResult.failed;
			return answer(result, Comptime([invalidEntity], fp.dynarray.length(fields), ComptimeKind.integer));
		case Query.isInteger: return answer(result, Comptime([invalidEntity], numeric && (flags & doir.core.components.ast.Flags.Float) == 0, ComptimeKind.integer));
		case Query.isFloat: return answer(result, Comptime([invalidEntity], numeric && (flags & doir.core.components.ast.Flags.Float) != 0, ComptimeKind.integer));
		case Query.isSigned: return answer(result, Comptime([invalidEntity], numeric && (flags & doir.core.components.ast.Flags.Signed) != 0, ComptimeKind.integer));
		case Query.isUnsigned: return answer(result, Comptime([invalidEntity], numeric && (flags & (doir.core.components.ast.Flags.Signed | doir.core.components.ast.Flags.Float)) == 0, ComptimeKind.integer));
	}
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult askHook(Query query)(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	return ask(host, site, argumentsOf(arguments, count), query, result);
}

// meta.types.is_same_type: whether two types are one under S-Struct.
private extern(C) HookResult isSameType(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	immutable a = typeArgument(*evaluation, site, given, 0);
	if (a == invalidEntity) return HookResult.failed;
	immutable b = typeArgument(*evaluation, site, given, 1);
	if (b == invalidEntity) return HookResult.failed;
	immutable same = doir.core.types.equivalent(*evaluation, a, b);
	if (evaluation.refused) return HookResult.failed;
	return answer(result, Comptime([invalidEntity], same, ComptimeKind.integer));
}

// meta.types.field_offset_bits: a field's offset in its aggregate, read at `site` (S-Field).
private extern(C) HookResult fieldOffset(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	immutable t = typeArgument(*evaluation, site, given, 0);
	if (t == invalidEntity || given.length != 2 || given[1].kind != ComptimeKind.entity) return t == invalidEntity ? HookResult.failed : HookResult.pending;
	EntityId* fields = null;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*evaluation, t, fields)) return HookResult.failed;
	immutable index = fp.algorithms.find(fp.dynarray.slice(fields), given[1].entity);
	if (index == fp.pointer.notFound) return HookResult.pending;
	ulong[doir.core.limits.maxChain] offsets;
	if (fp.dynarray.length(fields) > offsets.length) return HookResult.pending;
	if (!doir.core.types.offsetsOf(*evaluation, t, offsets[0 .. fp.dynarray.length(fields)], positionOf(*evaluation, site))) return HookResult.failed;
	return answer(result, Comptime([invalidEntity], offsets[index], ComptimeKind.integer));
}


// --- diagnostics -------------------------------------------------------------

/// How to fix an assertion that fails at comptime (`DG-Assert`).
enum assertionHint = "the condition is false when it is checked at comptime; correct the condition, or what it reads";

// diagnostics.assert: a comptime condition of 0 is a compile error naming the message, 1 nothing (DG-Assert).
private extern(C) HookResult assertHook(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != ComptimeKind.integer || given[1].kind != ComptimeKind.bytes || evaluation.strings is null) return HookResult.pending;
	if (given[0].bits != 0) return answer(result, Comptime([invalidEntity], 0, ComptimeKind.none));
	const message = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) given[1].bits));
	char* text = null;
	scope(exit) fp.string.free(text);
	if (!fp.string.concatenate(text, "DG-Assert: ") || !fp.string.concatenate(text, message)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, fp.string.slice(text), assertionHint); // a refusal sets `refused`
	return HookResult.failed;
}



// --- machine primitives ------------------------------------------------------

/// How to fix an operation undefined at comptime (`N-Undefined`, `C-Interpret`).
enum undefinedHint = "check the operands before the operation; dividing by zero and shifting by at least the width are undefined, and a comptime evaluation that meets one does not compile";

// Which operands a primitive takes.
private enum Family : ubyte { integer, float_, overflow }

// The number type of `t`: its width and whether it is signed or a float; invalid width 0 if it is no base type.
private doir.core.primitives.Number numberOf(ref doir.core.evaluation.Evaluation evaluation, EntityId t) {
	auto layout = doir.core.types.layoutOf(evaluation, t);
	if (layout.isNull || doir.core.types.shapeOf(*evaluation.store, t) != doir.core.types.Shape.base || layout.get.size == 0 || layout.get.size > 64) return doir.core.primitives.Number.init;
	immutable flags = doir.core.types.flagsAt(evaluation, t, doir.core.positions.end);
	return doir.core.primitives.Number(layout.get.size, (flags & doir.core.components.ast.Flags.Signed) != 0, (flags & doir.core.components.ast.Flags.Float) != 0);
}

// The type `prototype` returns, through its aliases: what a comparison's 0 or 1 is.
private EntityId returnTypeOf(ref doir.core.evaluation.Evaluation evaluation, EntityId prototype) {
	auto store = evaluation.store;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, prototype);
	if (type is null) return invalidEntity;
	immutable functionType = doir.core.types.demandThrough(evaluation, type.type);
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	if (returned is null) return invalidEntity;
	return doir.core.types.demandThrough(evaluation, returned.type);
}

// Runs `operation` on the call's operands, of the type the first carries (C-Interpret); an undefined one is reported at `site`.
private HookResult primitive(void* host, EntityId site, EntityId prototype, const(Comptime)[] given, doir.core.primitives.Operation operation, Family family, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length == 0 || given.length > 2) return HookResult.pending;
	foreach (ref g; given)
		if ((g.kind != ComptimeKind.integer && g.kind != ComptimeKind.float_) || g.entity == invalidEntity) return HookResult.pending;
	immutable type = given[0].entity;
	immutable number = numberOf(*evaluation, type);
	if (number.width == 0 || (family == Family.float_) != number.float_) return HookResult.pending;
	immutable b = given.length == 2 ? given[1].bits : 0;
	immutable answer = family == Family.overflow ? doir.core.primitives.wouldOverflow(operation, number, given[0].bits, b) : doir.core.primitives.evaluate(operation, number, given[0].bits, b);
	final switch (answer.status) {
		case doir.core.primitives.Status.unsupported: return HookResult.pending;
		case doir.core.primitives.Status.undefined:
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint); // a refusal sets `refused`
			return HookResult.failed;
		case doir.core.primitives.Status.defined: break;
	}
	immutable compares = family == Family.overflow || (operation >= doir.core.primitives.Operation.isEqual && operation <= doir.core.primitives.Operation.isPositive);
	immutable resultType = compares ? returnTypeOf(*evaluation, prototype) : type;
	if (resultType == invalidEntity) return HookResult.pending;
	*result = Comptime([resultType], answer.bits, number.float_ && !compares ? ComptimeKind.float_ : ComptimeKind.integer);
	return HookResult.done;
}

// numbers.widen, truncate and float_convert: the operand as the type the call's destination declares (N-Convert, N-FloatConvert).
private HookResult conversion(void* host, EntityId site, EntityId call, const(Comptime)[] given, bool float_, Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	if (given.length != 1 || (given[0].kind != ComptimeKind.integer && given[0].kind != ComptimeKind.float_) || given[0].entity == invalidEntity) return HookResult.pending;
	auto destination = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, call);
	if (destination is null) return HookResult.pending;
	immutable to = doir.core.types.demandThrough(*evaluation, destination.type);
	immutable from = numberOf(*evaluation, given[0].entity), into = numberOf(*evaluation, to);
	if (from.width == 0 || into.width == 0 || (!float_ && (from.float_ || into.float_))) return HookResult.pending;
	immutable answer = doir.core.primitives.convert(from, into, given[0].bits);
	if (answer.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
	if (answer.status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-FloatConvert: this comptime conversion gives a value the destination's type cannot hold", "convert a value that fits the destination's type, or widen the destination"); // a refusal sets `refused`
		return HookResult.failed;
	}
	*result = Comptime([to], answer.bits, into.float_ ? ComptimeKind.float_ : ComptimeKind.integer);
	return HookResult.done;
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult convertHook(bool float_)(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	return conversion(host, site, call, argumentsOf(arguments, count), float_, result);
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult primitiveHook(doir.core.primitives.Operation operation, Family family)(void* host, EntityId site, EntityId call, EntityId prototype, const(Comptime)* arguments, size_t count, Comptime* result) {
	return primitive(host, site, prototype, argumentsOf(arguments, count), operation, family, result);
}

/// The core's table: the hooks over the store and its types and the machine primitives' comptime bodies (`C-Interpret`), at the revision of `reference/host.doir` it implements.
static immutable Entry[] entries = [
	Entry("meta.entity_of", &identity), Entry("meta.from_entity", &identity), Entry("meta.type_of", &typeOfHook),
	Entry("meta.types.is_type", &askHook!(Query.isType)),
	Entry("meta.types.array", &constructHook!(true, doir.core.components.ast.ReservedUnique.structural)),
	Entry("meta.types.pointer", &constructHook!(false, doir.core.components.ast.ReservedUnique.structural)),
	Entry("meta.types.function_pointer", &constructHook!(false, doir.core.components.ast.ReservedUnique.functionPointer)),
	Entry("meta.types.always_comptime", &modifyHook!(doir.core.components.ast.Flags.AlwaysComptime)),
	Entry("meta.types.never_comptime", &modifyHook!(doir.core.components.ast.Flags.NeverComptime)),
	Entry("meta.types.share_body_across_values", &modifyHook!(doir.core.components.ast.Flags.SharedBody)),
	Entry("meta.types.union", &modifyHook!(doir.core.components.ast.Flags.Union)),
	Entry("meta.types.packed", &modifyHook!(doir.core.components.ast.Flags.Packed)),
	Entry("meta.types.distinct_copy", &distinctCopy),
	Entry("meta.types.size_bits", &askHook!(Query.size)), Entry("meta.types.align_bits", &askHook!(Query.alignment)), Entry("meta.types.stride_bits", &askHook!(Query.stride)),
	Entry("meta.types.is_same_type", &isSameType), Entry("meta.types.is_pointer", &askHook!(Query.isPointer)), Entry("meta.types.is_array", &askHook!(Query.isArray)), Entry("meta.types.has_fields", &askHook!(Query.hasFields)),
	Entry("meta.types.is_union", &askHook!(Query.isUnion)), Entry("meta.types.is_packed", &askHook!(Query.isPacked)), Entry("meta.types.pointed_to_type", &askHook!(Query.pointee)), Entry("meta.types.element", &askHook!(Query.pointee)),
	Entry("meta.types.array_length", &askHook!(Query.length)), Entry("meta.types.field_count", &askHook!(Query.fieldCount)), Entry("meta.types.field_offset_bits", &fieldOffset),
	Entry("meta.numbers.is_integer", &askHook!(Query.isInteger)), Entry("meta.numbers.is_float", &askHook!(Query.isFloat)), Entry("meta.numbers.is_signed", &askHook!(Query.isSigned)), Entry("meta.numbers.is_unsigned", &askHook!(Query.isUnsigned)),
	Entry("meta.functions.always_inline", &modifyHook!(doir.core.components.ast.Flags.Inline)),
	Entry("meta.functions.never_inline", &modifyHook!(doir.core.components.ast.Flags.NeverInline)),
	Entry("meta.functions.always_inline_recursively", &modifyHook!(doir.core.components.ast.Flags.Flatten)),
	Entry("pointers.read_only", &modifyHook!(doir.core.components.ast.Flags.ReadOnly)),
	Entry("diagnostics.assert", &assertHook),
	Entry("numbers.widen", &convertHook!false), Entry("numbers.truncate", &convertHook!false), Entry("numbers.float_convert", &convertHook!true),
	Entry("integer.is_equal", &primitiveHook!(doir.core.primitives.Operation.isEqual, Family.integer)),
	Entry("float.is_equal", &primitiveHook!(doir.core.primitives.Operation.isEqual, Family.float_)),
	Entry("integer.is_not_equal", &primitiveHook!(doir.core.primitives.Operation.isNotEqual, Family.integer)),
	Entry("float.is_not_equal", &primitiveHook!(doir.core.primitives.Operation.isNotEqual, Family.float_)),
	Entry("integer.is_less", &primitiveHook!(doir.core.primitives.Operation.isLess, Family.integer)),
	Entry("float.is_less", &primitiveHook!(doir.core.primitives.Operation.isLess, Family.float_)),
	Entry("integer.is_less_equal", &primitiveHook!(doir.core.primitives.Operation.isLessEqual, Family.integer)),
	Entry("float.is_less_equal", &primitiveHook!(doir.core.primitives.Operation.isLessEqual, Family.float_)),
	Entry("integer.is_greater", &primitiveHook!(doir.core.primitives.Operation.isGreater, Family.integer)),
	Entry("float.is_greater", &primitiveHook!(doir.core.primitives.Operation.isGreater, Family.float_)),
	Entry("integer.is_greater_equal", &primitiveHook!(doir.core.primitives.Operation.isGreaterEqual, Family.integer)),
	Entry("float.is_greater_equal", &primitiveHook!(doir.core.primitives.Operation.isGreaterEqual, Family.float_)),
	Entry("integer.add", &primitiveHook!(doir.core.primitives.Operation.add, Family.integer)),
	Entry("float.add", &primitiveHook!(doir.core.primitives.Operation.add, Family.float_)),
	Entry("integer.subtract", &primitiveHook!(doir.core.primitives.Operation.subtract, Family.integer)),
	Entry("float.subtract", &primitiveHook!(doir.core.primitives.Operation.subtract, Family.float_)),
	Entry("integer.divide", &primitiveHook!(doir.core.primitives.Operation.divide, Family.integer)),
	Entry("float.divide", &primitiveHook!(doir.core.primitives.Operation.divide, Family.float_)),
	Entry("integer.multiply", &primitiveHook!(doir.core.primitives.Operation.multiply, Family.integer)),
	Entry("float.multiply", &primitiveHook!(doir.core.primitives.Operation.multiply, Family.float_)),
	Entry("integer.remainder", &primitiveHook!(doir.core.primitives.Operation.remainder, Family.integer)),
	Entry("float.remainder", &primitiveHook!(doir.core.primitives.Operation.remainder, Family.float_)),
	Entry("integer.negate", &primitiveHook!(doir.core.primitives.Operation.negate, Family.integer)),
	Entry("float.negate", &primitiveHook!(doir.core.primitives.Operation.negate, Family.float_)),
	Entry("integer.max", &primitiveHook!(doir.core.primitives.Operation.max, Family.integer)),
	Entry("float.max", &primitiveHook!(doir.core.primitives.Operation.max, Family.float_)),
	Entry("integer.min", &primitiveHook!(doir.core.primitives.Operation.min, Family.integer)),
	Entry("float.min", &primitiveHook!(doir.core.primitives.Operation.min, Family.float_)),
	Entry("integer.is_negative", &primitiveHook!(doir.core.primitives.Operation.isNegative, Family.integer)),
	Entry("float.is_negative", &primitiveHook!(doir.core.primitives.Operation.isNegative, Family.float_)),
	Entry("integer.is_positive", &primitiveHook!(doir.core.primitives.Operation.isPositive, Family.integer)),
	Entry("float.is_positive", &primitiveHook!(doir.core.primitives.Operation.isPositive, Family.float_)),
	Entry("bitwise_xor", &primitiveHook!(doir.core.primitives.Operation.bitwiseXor, Family.integer)),
	Entry("bitwise_or", &primitiveHook!(doir.core.primitives.Operation.bitwiseOr, Family.integer)),
	Entry("bitwise_and", &primitiveHook!(doir.core.primitives.Operation.bitwiseAnd, Family.integer)),
	Entry("bitwise_not", &primitiveHook!(doir.core.primitives.Operation.bitwiseNot, Family.integer)),
	Entry("shift_left", &primitiveHook!(doir.core.primitives.Operation.shiftLeft, Family.integer)),
	Entry("shift_right", &primitiveHook!(doir.core.primitives.Operation.shiftRight, Family.integer)),
	Entry("logical_not", &primitiveHook!(doir.core.primitives.Operation.logicalNot, Family.integer)),
	Entry("logical_and", &primitiveHook!(doir.core.primitives.Operation.logicalAnd, Family.integer)),
	Entry("logical_or", &primitiveHook!(doir.core.primitives.Operation.logicalOr, Family.integer)),
	Entry("would_overflow.add", &primitiveHook!(doir.core.primitives.Operation.add, Family.overflow)),
	Entry("would_overflow.subtract", &primitiveHook!(doir.core.primitives.Operation.subtract, Family.overflow)),
	Entry("would_overflow.multiply", &primitiveHook!(doir.core.primitives.Operation.multiply, Family.overflow)),
	Entry("would_overflow.divide", &primitiveHook!(doir.core.primitives.Operation.divide, Family.overflow)),
	Entry("would_overflow.remainder", &primitiveHook!(doir.core.primitives.Operation.remainder, Family.overflow)),
	Entry("would_overflow.shift_left", &primitiveHook!(doir.core.primitives.Operation.shiftLeft, Family.overflow)),
	Entry("would_overflow.negate", &primitiveHook!(doir.core.primitives.Operation.negate, Family.overflow)),
];

/// The table `doir.core.folding` calls through.
static immutable HostServices table = HostServices(doir.core.host_names.hostRevision, entries);


unittest { // every entry is named in reference/host.doir, once (H-Services)
	foreach (i, ref entry; entries) {
		bool listed = false;
		foreach (name; doir.core.host_names.hookNames) listed |= name == entry.name;
		assert(listed, "an entry reference/host.doir does not list");
		foreach (ref other; entries[0 .. i]) assert(other.name != entry.name, "an entry named twice");
	}
}
