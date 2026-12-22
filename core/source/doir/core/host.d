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

static import diagnose;
static import doir.core.attributes;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host_memory;
static import doir.core.host_names;
static import doir.core.host_reflection;
static import doir.core.imports;
static import doir.core.ir_builder;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- the table ---------------------------------------------------------------

/// How a hook went.
enum HookResult : int {
	done, /// `result` is the call's value.
	failed, /// The call is ill-formed, reported at `site`, or an allocation was refused.
	pending, /// It needs what the core does not do yet.
}

/// A hook: `host` is the `doir.core.evaluation.Evaluation` folding the call, `site` the declaration it is folded for, `call` the declaration holding the call, `prototype` the hook's declaration, and `arguments` the call's written arguments.
alias Hook = extern(C) HookResult function(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @nogc nothrow;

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
/// Params:
///   services = The host services table.
///   name = The interned identifier name.
///   revision = The expected host ABI revision.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// assert(find(table, "import", doir.core.host_names.hostRevision) !is null);
/// assert(find(table, "missing_hook_name", doir.core.host_names.hostRevision) is null);
/// ---
Hook find(ref const HostServices services, const(char)[] name, uint revision) {
	if (revision != services.revision) return null;
	foreach (ref entry; services.entries)
		if (entry.name == name) return entry.hook;
	return null;
}


// --- helpers -----------------------------------------------------------------

private ref doir.core.evaluation.Evaluation evaluationOf(void* host) @trusted {
	assert(host !is null, "a hook called with no evaluation");
	return *cast(doir.core.evaluation.Evaluation*) host;
}


// Where a read made for `site` happens: its position, or `end` for one with none (C-Order, M-Lexical).
private doir.core.positions.Position positionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, site);
	return key is null ? doir.core.positions.end : key.at;
}

// The type argument `i` names, evaluated and through its aliases; invalid if it is no type, which is reported at `site` (M-Ctor).
private ecrs.registry.EntityId typeArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] arguments, size_t i) {
	if (i < arguments.length && arguments[i].kind == doir.core.components.semantics.ComptimeKind.entity) {
		immutable typeEntity = doir.core.types.demandThrough(evaluation, arguments[i].entity);
		if (doir.core.types.shapeOf(*evaluation.store, typeEntity) != doir.core.types.Shape.none) return typeEntity;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Ctor: a type is expected here, and this is a value", "pass a type, a name bound to one, or a type former's result"); // a refusal sets `refused`
	return ecrs.registry.invalidEntity;
}

private HookResult answer(doir.core.components.semantics.Comptime* result, doir.core.components.semantics.Comptime value) @trusted {
	*result = value;
	return HookResult.done;
}

private const(doir.core.components.semantics.Comptime)[] argumentsOf(const(doir.core.components.semantics.Comptime)* arguments, size_t count) @trusted {
	return arguments is null ? null : arguments[0 .. count];
}


// --- reflection --------------------------------------------------------------

// meta.entity_of: a binding's entity is the binding.
private extern(C) HookResult identity(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return HookResult.pending;
	return answer(result, given[0]);
}

// meta.from_entity: unwraps scalar comptime value entities (such as `meta.numbers.min_value`), or returns the binding entity itself.
private extern(C) HookResult fromEntityHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return HookResult.pending;
	if (const folded = doir.core.components.lowering.findPerTarget!(doir.core.components.semantics.Comptime)(*evaluation.store, given[0].entity, evaluation.activeTarget)) {
		if (folded.kind == doir.core.components.semantics.ComptimeKind.integer
			|| folded.kind == doir.core.components.semantics.ComptimeKind.float_
			|| folded.kind == doir.core.components.semantics.ComptimeKind.bytes
			|| folded.kind == doir.core.components.semantics.ComptimeKind.pointer
			|| folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer
			|| folded.kind == doir.core.components.semantics.ComptimeKind.vector
			|| doir.core.components.semantics.isWideNumberKind(folded.kind))
			return answer(result, *folded);
	}
	return answer(result, given[0]);
}


// --- type constructors -------------------------------------------------------

// meta.types.pointer, array and function_pointer: the type built from the argument, one per argument (M-Ctor, TF-Memo).
private HookResult construct(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, bool array, size_t unique, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return HookResult.failed;
	immutable ulong pointerBits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
	if (!array) {
		immutable kind = unique == doir.core.components.ast.ReservedUnique.functionPointer
			? doir.core.components.types.PointerKind.functionPointer
			: doir.core.components.types.PointerKind.pointer;
		immutable made = doir.core.types.constructed(*evaluation, prototype, site, typeEntity, 0, unique, doir.core.types.Layout(pointerBits, pointerBits), kind);
		return made == ecrs.registry.invalidEntity ? HookResult.failed : answer(result, doir.core.components.semantics.Comptime([made], 0, doir.core.components.semantics.ComptimeKind.entity));
	}
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return HookResult.pending;
	auto element = doir.core.types.layoutOf(*evaluation, typeEntity);
	if (element.isNull) return HookResult.failed;
	immutable elementStride = doir.core.types.stride(element.get);
	if (elementStride > 0 && given[1].bits > size_t.max / elementStride) return HookResult.failed;
	immutable layout = doir.core.types.Layout(given[1].bits * elementStride, doir.core.types.storedAlignment(element.get));
	immutable made = doir.core.types.constructed(*evaluation, prototype, site, typeEntity, given[1].bits, unique, layout, doir.core.components.types.PointerKind.array);
	return made == ecrs.registry.invalidEntity ? HookResult.failed : answer(result, doir.core.components.semantics.Comptime([made], 0, doir.core.components.semantics.ComptimeKind.entity));
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult constructHook(bool array, size_t unique)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return construct(host, site, prototype, argumentsOf(arguments, count), array, unique, result);
}

// Clones the fields of aggregate `source` onto distinct aggregate copy `copy` (`M-Distinct`).
private bool cloneAggregateFields(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId source, ecrs.registry.EntityId copy) {
	auto store = evaluation.store;
	const srcBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, source);
	if (srcBlock is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) srcFields;
	scope(exit) fp.dynarray.free(srcFields);
	foreach (item; fp.dynarray.slice(srcBlock.related))
		if (!fp.dynarray.pushBack(srcFields, item)) return false;
	if (ecrs.context.ensureComponent!(doir.core.components.ast.Block)(*store, copy) is null) return false;
	foreach (srcField; fp.dynarray.slice(srcFields)) {
		doir.core.types.demand(evaluation, srcField);
		immutable clonedField = doir.core.evaluation.createEntity(evaluation, site);
		if (clonedField == ecrs.registry.invalidEntity) return false;
		bool fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, clonedField, doir.core.components.ast.Parent([copy]))
			&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, clonedField, doir.core.components.semantics.MadeFor([site]))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, clonedField)
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, clonedField);
		if (fieldOk)
			if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, srcField))
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, clonedField, *name)
					&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, clonedField);
		if (fieldOk)
			if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, srcField))
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, clonedField, *flags)
					&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, clonedField);
		if (fieldOk)
			if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, srcField)) {
				immutable resolvedType = doir.core.types.demandThrough(evaluation, typed.type);
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, clonedField, doir.core.components.ast.TypeOf([resolvedType]))
					&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, clonedField);
			}
		auto copyBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, copy);
		if (!fieldOk || copyBlock is null || !fp.dynarray.pushBack(copyBlock.related, clonedField)) return false;
	}
	return doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, copy);
}

// meta.types.distinct_copy: a new type with the argument's layout, pointee, flags and fields, and a fresh discriminator (M-Distinct).
private extern(C) HookResult distinctCopy(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	immutable typeEntity = typeArgument(*evaluation, site, argumentsOf(arguments, count), 0);
	if (typeEntity == ecrs.registry.invalidEntity) return HookResult.failed;
	auto layout = doir.core.types.layoutOf(*evaluation, typeEntity);
	if (layout.isNull) return HookResult.failed;
	immutable shape = doir.core.types.shapeOf(*store, typeEntity);
	if (shape == doir.core.types.Shape.function_) return HookResult.pending;
	immutable copy = doir.core.evaluation.createEntity(*evaluation, site);
	immutable unique = doir.core.types.freshUnique(*evaluation);
	bool made = copy != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, copy, doir.core.components.ast.TypeDefinition(cast(size_t) layout.get.size, cast(size_t) layout.get.alignment, unique))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, copy, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeDefinition)(*evaluation, copy)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*evaluation, copy);
	if (made && shape == doir.core.types.Shape.aggregate)
		made = cloneAggregateFields(*evaluation, site, typeEntity, copy);
	if (made)
		if (auto pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, typeEntity))
			made = ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(*store, copy, *pointer) && doir.core.evaluation.wrote!(doir.core.components.types.PointerInformation)(*evaluation, copy);
	immutable flags = doir.core.types.flagsAt(*evaluation, typeEntity, positionOf(*evaluation, site));
	made = made && (flags == 0 || (ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, copy, doir.core.components.ast.Flags(flags)) && doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(*evaluation, copy)));
	immutable explicitAlign = doir.core.types.explicitAlignmentAt(*evaluation, typeEntity, positionOf(*evaluation, site));
	if (made && explicitAlign > 0 && (shape == doir.core.types.Shape.pointer || shape == doir.core.types.Shape.aggregate))
		made = doir.core.modifiers.applyAlignment(*evaluation, site, copy, explicitAlign);
	if (made) return answer(result, doir.core.components.semantics.Comptime([copy], 0, doir.core.components.semantics.ComptimeKind.entity));
	if (copy != ecrs.registry.invalidEntity && evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, copy);
	evaluation.refused = true;
	return HookResult.failed;
}

// meta.types.set_alignment_bits: raises a type's minimum alignment in bits (`S-Field`, `M-Freeze`).
private extern(C) HookResult setAlignmentBitsHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	if (!doir.core.modifiers.applyAlignment(*evaluation, site, target, given[1].bits))
		return HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
}


// --- modifiers ---------------------------------------------------------------

// meta.functions.create_overload_set: creates a fresh empty overload set (`TF-Overload`).
private extern(C) HookResult createOverloadSetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (count != 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "TF-Overload: std.functions.create_overload_set takes no arguments", "call std.functions.create_overload_set() with no arguments");
		return HookResult.failed;
	}
	immutable fresh = doir.core.modifiers.createOverloadSet(*evaluation, site);
	return fresh == ecrs.registry.invalidEntity ? HookResult.failed : answer(result, doir.core.components.semantics.Comptime([fresh], 0, doir.core.components.semantics.ComptimeKind.entity));
}

// meta.functions.add_overload: appends a member function to an overload set in place (`TF-Overload`).
private extern(C) HookResult addOverloadHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "TF-Overload: std.functions.add_overload expects an overload set and a function", "pass an overload set created by create_overload_set and a function declaration");
		return HookResult.failed;
	}
	if (!doir.core.modifiers.addOverload(*evaluation, site, given[0].entity, given[1].entity))
		return HookResult.failed;
	immutable targetSet = doir.core.types.through(*evaluation.store, given[0].entity);
	return answer(result, doir.core.components.semantics.Comptime([targetSet], 0, doir.core.components.semantics.ComptimeKind.entity));
}

private bool isGenericFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId functionType) {
	auto store = evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType);
	if (inputs is null) return false;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	immutable packBuiltin = doir.core.resolution.builtinNamed(evaluation, "pack");
	immutable runtimeVariadic = doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType);
	const parameters = fp.dynarray.slice(inputs.related);
	foreach (index, parameter; parameters) {
		const paramType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (paramType is null) continue;
		immutable resolved = doir.core.types.through(*store, paramType.type);
		if (resolved == packBuiltin && runtimeVariadic && index + 1 == parameters.length)
			continue;
		if (resolved == typeBuiltin || resolved == deducedBuiltin || resolved == packBuiltin)
			return true;
	}
	return false;
}

// functions.address: takes the runtime code address of a concrete function (`FP-Address`, `FP-Type`).
private extern(C) HookResult functionAddressHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	auto given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "FP-Address: std.functions.address expects a function declaration", "pass a function name, not a value");
		return HookResult.failed;
	}
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	if (doir.core.modifiers.isOverloadSet(*store, target)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "TF-Overload: an overload set is a name, not a function, so it has no address", "pass one of the overload set's member functions to std.functions.address instead");
		return HookResult.failed;
	}
	if (!isFunctionDeclaration(*evaluation, target)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "FP-Address: std.functions.address takes a function declaration, not a value", "pass a declared function to std.functions.address");
		return HookResult.failed;
	}
	immutable fnType = doir.core.types.demandThrough(*evaluation, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(*store, target).type);
	if (isGenericFunctionType(*evaluation, fnType)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "FP-Address: cannot take the address of a generic function directly", "bind its comptime parameters first or pass a concrete function");
		return HookResult.failed;
	}
	const destDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, call);
	if (destDecl !is null) {
		immutable destType = doir.core.types.demandThrough(*evaluation, destDecl.type);
		const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, destType);
		const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, destType);
		immutable isFnPtr = ptr !is null && ptr.kind == doir.core.components.types.PointerKind.functionPointer && def !is null && def.unique == doir.core.components.ast.ReservedUnique.functionPointer;
		if (!isFnPtr) {
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "FP-Type: std.functions.address requires a std.types.function_pointer destination type", "declare the destination with std.types.function_pointer(...)");
			return HookResult.failed;
		}
		immutable ptrPointee = doir.core.types.through(*store, ptr.pointee);
		if (!doir.core.types.equivalentIgnoringAbi(*evaluation, ptrPointee, fnType)) {
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "FP-Type: function signature does not match the destination function_pointer type", "use a function_pointer whose signature matches the target function");
			return HookResult.failed;
		}
		if (doir.core.attributes.effectiveAbiOf(*store, ptrPointee) != doir.core.attributes.effectiveAbiOf(*store, target)) {
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "ABI-Ptr: function ABI does not match the destination function_pointer type", "annotate the function_pointer's function type with `std.functions.set_abi` to match the target function");
			return HookResult.failed;
		}
	}
	return answer(result, doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.staticPointer));
}

private enum BindArgumentsMode : ubyte { direct, metaEntity }

// bounded: `doir.core.limits.maxNesting`, checked at entry
private void demandBlockTree(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockEntity, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, blockEntity);
	if (block is null) return;
	immutable count = fp.dynarray.size(block.related);
	foreach (i; 0 .. count) {
		immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, blockEntity).related[i];
		doir.core.types.demand(evaluation, child);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, child))
			demandBlockTree(evaluation, child, depth + 1);
	}
}

private ecrs.registry.EntityId substituteBoundEntity(const(doir.core.ir_builder.ClonePair)[] map, ecrs.registry.EntityId entity) {
	foreach (pair; map)
		if (pair.source == entity) return pair.clone;
	return entity;
}

private bool comptimeArgsMatch(const(doir.core.components.semantics.Comptime)[] left, const(doir.core.components.semantics.Comptime)[] right) {
	if (left.length != right.length) return false;
	foreach (i, ref item; left)
		if (item.kind != right[i].kind || item.bits != right[i].bits || item.entity != right[i].entity)
			return false;
	return true;
}

private ecrs.registry.EntityId findBoundSpecialization(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId sourceFn, const(doir.core.components.semantics.Comptime)[] boundArgs) {
	auto store = evaluation.store;
	foreach (levelRoot; fp.dynarray.slice(evaluation.levels)) {
		const table = ecrs.context.findComponent!(doir.core.components.types.BoundSpecializations)(*store, levelRoot);
		if (table is null) continue;
		foreach (ref entry; fp.dynarray.slice(table.items))
			if (entry.source == sourceFn && comptimeArgsMatch(fp.dynarray.slice(entry.arguments), boundArgs))
				return entry.specialized;
	}
	return ecrs.registry.invalidEntity;
}

private bool recordBoundSpecialization(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceFn, ecrs.registry.EntityId specializedFn, const(doir.core.components.semantics.Comptime)[] boundArgs) {
	auto store = evaluation.store;
	ecrs.registry.EntityId owner = doir.core.modifiers.rootOf(*store, site);
	if (owner == ecrs.registry.invalidEntity) owner = evaluation.program;
	if (owner == ecrs.registry.invalidEntity && fp.dynarray.size(evaluation.levels) > 0)
		owner = evaluation.levels[0];
	if (owner == ecrs.registry.invalidEntity) return true;
	auto table = ecrs.context.ensureComponent!(doir.core.components.types.BoundSpecializations)(*store, owner);
	if (table is null) {
		evaluation.refused = true;
		return false;
	}
	doir.core.components.types.BoundSpecializationEntry entry = doir.core.components.types.BoundSpecializationEntry([sourceFn, specializedFn]);
	foreach (item; boundArgs) {
		if (!fp.dynarray.pushBack(entry.arguments, item)) {
			entry.finalize();
			evaluation.refused = true;
			return false;
		}
	}
	if (!fp.dynarray.pushBack(table.items, entry)) {
		evaluation.refused = true;
		return false;
	}
	if (!doir.core.evaluation.wrote!(doir.core.components.types.BoundSpecializations)(evaluation, owner)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private bool unpackBindArguments(ref doir.core.evaluation.Evaluation evaluation, const(doir.core.components.semantics.Comptime)[] given, ref fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) outArgs) {
	auto store = evaluation.store;
	if (given.length == 2 && given[1].kind == doir.core.components.semantics.ComptimeKind.entity && given[1].entity != ecrs.registry.invalidEntity) {
		if (const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*store, given[1].entity)) {
			foreach (item; fp.dynarray.slice(pack.items))
				if (!fp.dynarray.pushBack(outArgs, item.value)) {
					evaluation.refused = true;
					return false;
				}
			return true;
		}
	}
	foreach (item; given[1 .. $])
		if (!fp.dynarray.pushBack(outArgs, item)) {
			evaluation.refused = true;
			return false;
		}
	return true;
}

private ecrs.registry.EntityId boundValueTypeOf(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value) {
	auto store = evaluation.store;
	alias Kind = doir.core.components.semantics.ComptimeKind;
	if (value.kind == Kind.integer || value.kind == Kind.float_ || value.kind == Kind.pointer || value.kind == Kind.vector || doir.core.components.semantics.isWideNumberKind(value.kind))
		return value.entity == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, value.entity);
	if (value.kind == Kind.entity && value.entity != ecrs.registry.invalidEntity) {
		immutable resolved = doir.core.types.demandThrough(evaluation, value.entity);
		if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, resolved))
			return doir.core.types.demandThrough(evaluation, typed.type);
	}
	return ecrs.registry.invalidEntity;
}

private void unwrapMetaBoundValue(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.components.semantics.Comptime value) {
	if (value.kind != doir.core.components.semantics.ComptimeKind.entity || value.entity == ecrs.registry.invalidEntity) return;
	auto store = evaluation.store;
	immutable target = doir.core.types.demandThrough(evaluation, value.entity);
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, target)) {
		value = *folded;
		return;
	}
	if (const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, target)) {
		const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
		immutable valType = typed is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, typed.type);
		if (literal.kind == doir.core.components.ast.ConstantVal.Kind.integer || literal.kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger)
			value = doir.core.components.semantics.Comptime([valType], literal.integerValue, doir.core.components.semantics.ComptimeKind.integer);
		else if (literal.kind == doir.core.components.ast.ConstantVal.Kind.wideInteger || literal.kind == doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger)
			value = doir.core.components.semantics.Comptime([valType], literal.bytesValue.value, doir.core.components.semantics.ComptimeKind.wideInteger);
		else if (literal.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
			value = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], literal.bytesValue.value, doir.core.components.semantics.ComptimeKind.bytes);
	}
}

private HookResult validateBoundArguments(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] formalParams, doir.core.components.semantics.Comptime[] boundArgs, ref fp.dynarray.DynamicArray!(doir.core.ir_builder.ClonePair) substMap, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) expectedTypes) {
	auto store = evaluation.store;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	foreach (i; 0 .. boundArgs.length) {
		immutable parameter = formalParams[i];
		doir.core.types.demand(evaluation, parameter);
		const paramTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (paramTypeComp is null) return HookResult.pending;
		immutable substituted = substituteBoundEntity(fp.dynarray.slice(substMap), doir.core.types.through(*store, paramTypeComp.type));
		immutable paramType = doir.core.types.demandThrough(evaluation, substituted);
		if (!fp.dynarray.pushBack(expectedTypes, paramType)) { evaluation.refused = true; return HookResult.failed; }
		if (paramType == typeBuiltin || paramType == deducedBuiltin) {
			if (boundArgs[i].kind != doir.core.components.semantics.ComptimeKind.entity) {
				cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: type parameter must be bound to a type", "pass a type for this parameter");
				return HookResult.failed;
			}
			immutable resolvedType = doir.core.types.demandThrough(evaluation, boundArgs[i].entity);
			if (doir.core.types.shapeOf(*store, resolvedType) == doir.core.types.Shape.none) {
				cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: argument for type parameter is not a type", "pass a declared type to bind this parameter");
				return HookResult.failed;
			}
			boundArgs[i].entity = resolvedType;
			if (!fp.dynarray.pushBack(substMap, doir.core.ir_builder.ClonePair(parameter, resolvedType))) { evaluation.refused = true; return HookResult.failed; }
			continue;
		}
		if (doir.core.types.shapeOf(*store, paramType) == doir.core.types.Shape.function_) {
			if (boundArgs[i].kind != doir.core.components.semantics.ComptimeKind.entity || !isFunctionDeclaration(evaluation, boundArgs[i].entity)) {
				cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: function parameter must be bound to a function declaration", "pass a function declaration to bind this parameter");
				return HookResult.failed;
			}
			immutable resolvedFn = doir.core.types.demandThrough(evaluation, boundArgs[i].entity);
			immutable argFnType = doir.core.types.demandThrough(evaluation, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(*store, resolvedFn).type);
			if (!doir.core.types.equivalent(evaluation, paramType, argFnType)) {
				cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: bound function signature does not match parameter type", "pass a function matching the parameter's signature");
				return HookResult.failed;
			}
			boundArgs[i].entity = resolvedFn;
			if (!fp.dynarray.pushBack(substMap, doir.core.ir_builder.ClonePair(parameter, resolvedFn))) { evaluation.refused = true; return HookResult.failed; }
			continue;
		}
		unwrapMetaBoundValue(evaluation, boundArgs[i]);
		immutable actualType = boundValueTypeOf(evaluation, boundArgs[i]);
		if (actualType != ecrs.registry.invalidEntity && !doir.core.types.equivalent(evaluation, paramType, actualType)) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: bound argument type does not match parameter type", "pass a comptime value whose type matches the parameter");
			return HookResult.failed;
		}
	}
	return HookResult.done;
}

private bool createBoundValueHolders(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] formalParams, const(doir.core.components.semantics.Comptime)[] boundArgs, const(ecrs.registry.EntityId)[] expectedTypes, ref fp.dynarray.DynamicArray!(doir.core.ir_builder.ClonePair) substMap) {
	auto store = evaluation.store;
	foreach (i; 0 .. boundArgs.length) {
		immutable parameter = formalParams[i];
		if (substituteBoundEntity(fp.dynarray.slice(substMap), parameter) != parameter) continue;
		immutable holder = doir.core.evaluation.createEntity(evaluation, site);
		if (holder == ecrs.registry.invalidEntity) { evaluation.refused = true; return false; }
		immutable expectedType = expectedTypes[i];
		immutable alwaysCt = doir.core.types.isComptimeParameter(evaluation, parameter, expectedType);
		bool ok = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, holder, doir.core.components.ast.TypeOf([expectedType]))
			&& ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, holder, boundArgs[i])
			&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, holder, doir.core.components.semantics.MadeFor([site]))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, holder)
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, holder)
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, holder);
		if (ok && !alwaysCt) {
			ok = ecrs.context.setComponent!(doir.core.components.types.BoundParameter)(*store, holder, doir.core.components.types.BoundParameter.init)
				&& doir.core.evaluation.wrote!(doir.core.components.types.BoundParameter)(evaluation, holder);
		}
		if (!ok || !fp.dynarray.pushBack(substMap, doir.core.ir_builder.ClonePair(parameter, holder))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private ecrs.registry.EntityId synthesizeBoundFnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceFnType, const(ecrs.registry.EntityId)[] remainingParams, ref fp.dynarray.DynamicArray!(doir.core.ir_builder.ClonePair) substMap) {
	auto store = evaluation.store;
	immutable fnType = doir.core.evaluation.createEntity(evaluation, site);
	if (fnType == ecrs.registry.invalidEntity) { evaluation.refused = true; return ecrs.registry.invalidEntity; }
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	if (ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType) is null
		|| !ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, fnType, doir.core.components.ast.TypeDefinition(doir.core.components.ast.ReservedUnique.structural))
		|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, fnType, doir.core.components.ast.TypeOf([typeBuiltin]))
		|| !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, fnType, doir.core.components.semantics.MadeFor([site]))
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.TypeDefinition)(evaluation, fnType)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, fnType)
		|| !doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, fnType)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	foreach (oldParam; remainingParams) {
		doir.core.types.demand(evaluation, oldParam);
		immutable newParam = doir.core.evaluation.createEntity(evaluation, site);
		if (newParam == ecrs.registry.invalidEntity) { evaluation.refused = true; return ecrs.registry.invalidEntity; }
		bool ok = ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, newParam, doir.core.components.ast.Parent([fnType]))
			&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, newParam, doir.core.components.semantics.MadeFor([site]))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, newParam)
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, newParam);
		if (ok) {
			if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, oldParam))
				ok = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, newParam, *named) && doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, newParam);
		}
		if (ok) {
			if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, oldParam)) {
				immutable mappedType = substituteBoundEntity(fp.dynarray.slice(substMap), doir.core.types.through(*store, typed.type));
				ok = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, newParam, doir.core.components.ast.TypeOf([mappedType])) && doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, newParam);
			}
		}
		if (ok) {
			if (const defVal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, oldParam))
				ok = ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(*store, newParam, *defVal) && doir.core.evaluation.wrote!(doir.core.components.ast.ConstantVal)(evaluation, newParam);
		}
		if (ok) {
			if (const defLookup = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, oldParam))
				ok = ecrs.context.setComponent!(doir.core.components.ast.LookupValue)(*store, newParam, *defLookup) && doir.core.evaluation.wrote!(doir.core.components.ast.LookupValue)(evaluation, newParam);
		}
		if (ok) {
			if (const paramFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, oldParam))
				ok = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, newParam, *paramFlags) && doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, newParam);
		}
		if (!ok || !fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.FunctionInputs)(*store, fnType).related, newParam)
			|| !fp.dynarray.pushBack(substMap, doir.core.ir_builder.ClonePair(oldParam, newParam))) {
			evaluation.refused = true;
			return ecrs.registry.invalidEntity;
		}
	}
	bool tailOk = doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, fnType);
	if (tailOk) {
		if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, sourceFnType)) {
			immutable mappedRet = substituteBoundEntity(fp.dynarray.slice(substMap), doir.core.types.through(*store, returned.type));
			tailOk = ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType, doir.core.components.ast.FunctionReturn([mappedRet]))
				&& doir.core.evaluation.wrote!(doir.core.components.ast.FunctionReturn)(evaluation, fnType);
		} else if (const lookupRet = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, sourceFnType)) {
			tailOk = ecrs.context.setComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, fnType, *lookupRet)
				&& doir.core.evaluation.wrote!(doir.core.components.ast.LookupFunctionReturn)(evaluation, fnType);
		}
	}
	immutable srcFlags = doir.core.types.flagsAt(evaluation, sourceFnType, positionOf(evaluation, site));
	if (tailOk && srcFlags != 0)
		tailOk = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, fnType, doir.core.components.ast.Flags(srcFlags))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, fnType);
	if (!tailOk) { evaluation.refused = true; return ecrs.registry.invalidEntity; }
	return fnType;
}

private HookResult validateBindDestination(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId specializedFn, BindArgumentsMode mode) {
	if (mode == BindArgumentsMode.metaEntity) return HookResult.done;
	auto store = evaluation.store;
	const fnTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, specializedFn);
	if (fnTypeComp is null) return HookResult.failed;
	immutable specFnType = doir.core.types.demandThrough(evaluation, fnTypeComp.type);
	const written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, call);
	immutable placeholder = written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
	if (placeholder) {
		if (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, call, doir.core.components.ast.TypeOf([specFnType]))
			|| !doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, call)) {
			evaluation.refused = true;
			return HookResult.failed;
		}
		return HookResult.done;
	}
	if (const destComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, call)) {
		immutable destType = doir.core.types.demandThrough(evaluation, destComp.type);
		if (!doir.core.types.equivalent(evaluation, destType, specFnType)) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "S-Assign: bind_arguments specialization signature does not match destination function type", "declare the destination with the remaining unbound parameter signature or `_`");
			return HookResult.failed;
		}
	}
	return HookResult.done;
}

private ecrs.registry.EntityId createBoundSpecialization(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ecrs.registry.EntityId sourceFn,
	ecrs.registry.EntityId specFnType,
	const(doir.core.ir_builder.ClonePair)[] substMap,
	const(doir.core.components.semantics.Comptime)[] argSlice,
) {
	auto store = evaluation.store;
	immutable sourceAbi = doir.core.attributes.effectiveAbiOf(*store, sourceFn);
	if (sourceAbi != ecrs.registry.invalidEntity) {
		if (!ecrs.context.setComponent!(doir.core.components.types.AbiOverride)(*store, specFnType, doir.core.components.types.AbiOverride([sourceAbi]))
			|| !doir.core.evaluation.wrote!(doir.core.components.types.AbiOverride)(evaluation, specFnType)) {
			evaluation.refused = true;
			return ecrs.registry.invalidEntity;
		}
	}
	immutable specializedFn = doir.core.evaluation.createEntity(evaluation, site);
	if (specializedFn == ecrs.registry.invalidEntity) { evaluation.refused = true; return ecrs.registry.invalidEntity; }
	bool ok = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, specializedFn, doir.core.components.ast.TypeOf([specFnType]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, specializedFn, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, specializedFn)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, specializedFn);
	if (ok) {
		if (const directAbi = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(*store, sourceFn))
			ok = ecrs.context.setComponent!(doir.core.components.types.AbiOverride)(*store, specializedFn, *directAbi)
				&& doir.core.evaluation.wrote!(doir.core.components.types.AbiOverride)(evaluation, specializedFn);
	}
	if (ok) {
		if (const parentComp = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, sourceFn))
			ok = ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, specializedFn, *parentComp) && doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, specializedFn);
	}
	if (ok) {
		if (const flagsComp = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, sourceFn)) {
			immutable stripped = flagsComp.flags & ~doir.core.components.ast.Flags.Export;
			if (stripped != 0)
				ok = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, specializedFn, doir.core.components.ast.Flags(stripped))
					&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, specializedFn);
		}
	}
	if (!ok || !doir.core.ir_builder.cloneDetachedBlock(evaluation, site, sourceFn, specializedFn, substMap)
		|| !recordBoundSpecialization(evaluation, site, sourceFn, specializedFn, argSlice))
		return ecrs.registry.invalidEntity;
	return specializedFn;
}

private HookResult bindArgumentsImpl(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, BindArgumentsMode mode, doir.core.components.semantics.Comptime* result) {
	auto store = evaluation.store;
	if (given.length == 0 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: `bind_arguments` expects a function declaration", "pass a function name as the first argument");
		return HookResult.failed;
	}
	immutable sourceFn = doir.core.types.demandThrough(evaluation, given[0].entity);
	if (doir.core.modifiers.isOverloadSet(*store, sourceFn)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Overload: cannot bind arguments on an overload set", "select a concrete member function before calling `bind_arguments`");
		return HookResult.failed;
	}
	if (!isFunctionDeclaration(evaluation, sourceFn) || !doir.core.evaluation.ensureBodyHydrated(evaluation, sourceFn) || !doir.core.evaluation.hasBody(*store, sourceFn)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: `bind_arguments` requires a function with a body", "pass a defined function to `bind_arguments`");
		return HookResult.failed;
	}
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) boundArgs;
	fp.dynarray.DynamicArray!(doir.core.ir_builder.ClonePair) substMap;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) expectedTypes;
	scope(exit) { fp.dynarray.free(boundArgs); fp.dynarray.free(substMap); fp.dynarray.free(expectedTypes); }
	if (!unpackBindArguments(evaluation, given, boundArgs)) return HookResult.failed;
	immutable sourceFnType = doir.core.types.demandThrough(evaluation, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(*store, sourceFn).type);
	const formalInputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, sourceFnType);
	const formalParams = formalInputs is null ? null : fp.dynarray.slice(formalInputs.related);
	auto argSlice = fp.dynarray.slice(boundArgs);
	if (argSlice.length > formalParams.length) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Bind: `bind_arguments` passed more arguments than the function declares parameters", "bind at most the number of parameters on the source function");
		return HookResult.failed;
	}
	if (argSlice.length == 0) {
		immutable checked = validateBindDestination(evaluation, site, call, sourceFn, mode);
		return checked != HookResult.done ? checked : answer(result, doir.core.components.semantics.Comptime([sourceFn], 0, doir.core.components.semantics.ComptimeKind.entity));
	}
	immutable valid = validateBoundArguments(evaluation, site, formalParams, argSlice, substMap, expectedTypes);
	if (valid != HookResult.done) return valid;
	immutable existing = findBoundSpecialization(evaluation, sourceFn, argSlice);
	if (existing != ecrs.registry.invalidEntity) {
		immutable checked = validateBindDestination(evaluation, site, call, existing, mode);
		return checked != HookResult.done ? checked : answer(result, doir.core.components.semantics.Comptime([existing], 0, doir.core.components.semantics.ComptimeKind.entity));
	}
	demandBlockTree(evaluation, sourceFn, 0);
	if (!createBoundValueHolders(evaluation, site, formalParams, argSlice, fp.dynarray.slice(expectedTypes), substMap)) return HookResult.failed;
	immutable specFnType = synthesizeBoundFnType(evaluation, site, sourceFnType, formalParams[argSlice.length .. $], substMap);
	if (specFnType == ecrs.registry.invalidEntity) return HookResult.failed;
	immutable specializedFn = createBoundSpecialization(evaluation, site, sourceFn, specFnType, fp.dynarray.slice(substMap), argSlice);
	if (specializedFn == ecrs.registry.invalidEntity) return HookResult.failed;
	immutable checked = validateBindDestination(evaluation, site, call, specializedFn, mode);
	return checked != HookResult.done ? checked : answer(result, doir.core.components.semantics.Comptime([specializedFn], 0, doir.core.components.semantics.ComptimeKind.entity));
}

// wrapper: C-ABI table entry for `functions.bind_arguments` and `meta.functions.bind_arguments`
private extern(C) HookResult bindArgumentsHook(BindArgumentsMode mode)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return bindArgumentsImpl(evaluationOf(host), site, call, argumentsOf(arguments, count), mode, result);
}

// meta.targets.compile_for: records that `declaration` is live on `target` (`T-Live`).
private extern(C) HookResult compileForHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "T-Live: std.targets.compile_for expects a declaration and a target level", "pass a declaration and a target level such as `targets.mizu`");
		return HookResult.failed;
	}
	if (!doir.core.modifiers.applyTarget(*evaluation, site, given[0].entity, given[1].entity))
		return HookResult.failed;
	return answer(result, given[0]);
}


// --- type queries ------------------------------------------------------------

// meta.types.is_same_type: whether two types are one under S-Struct.
private extern(C) HookResult isSameType(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	immutable firstType = typeArgument(*evaluation, site, given, 0);
	if (firstType == ecrs.registry.invalidEntity) return HookResult.failed;
	immutable secondType = typeArgument(*evaluation, site, given, 1);
	if (secondType == ecrs.registry.invalidEntity) return HookResult.failed;
	immutable same = doir.core.types.equivalent(*evaluation, firstType, secondType);
	if (evaluation.refused) return HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], same, doir.core.components.semantics.ComptimeKind.integer));
}


// --- diagnostics -------------------------------------------------------------

/// How to fix an assertion that fails at comptime (`DG-Assert`).
enum assertionHint = "the condition is false when it is checked at comptime; correct the condition, or what it reads";

// diagnostics.assert: a comptime condition of 0 is a compile error naming the message, 1 nothing (DG-Assert).
private extern(C) HookResult assertHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].kind != doir.core.components.semantics.ComptimeKind.bytes || evaluation.strings is null) return HookResult.pending;
	if (given[0].bits != 0) return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none));
	const message = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) given[1].bits));
	fp.string.String text;
	scope(exit) fp.string.free(text);
	if (!fp.string.concatenate(text, "DG-Assert: ") || !fp.string.concatenate(text, message)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, fp.string.slice(text), assertionHint); // a refusal sets `refused`
	return HookResult.failed;
}



// --- dynamic libraries, symbols, and static storage --------------------------

/// Records a dynamic library handle from one or more candidate `null_terminated_string` paths (`FP-Library`), memoized per path list; serves both `std.load_library` and `compiler.load_library`.
///
/// Params:
///   evaluation = Core evaluation owning the entity store and string table.
///   site = Call declaration requesting the library.
///   given = Comptime candidate path arguments (`ComptimeKind.bytes`).
///   result = Receives `ComptimeKind.entity` naming the library entity.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on invalid path or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable pathId = doir.core.strings.intern(strings, "libc.so.6");
/// immutable doir.core.components.semantics.Comptime[1] arguments = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], pathId.value, doir.core.components.semantics.ComptimeKind.bytes)];
/// doir.core.components.semantics.Comptime output;
/// assert(loadLibrary(evaluation, ecrs.context.addEntity(store), arguments[], output) == HookResult.done);
/// ---
HookResult loadLibrary(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (evaluation.strings is null) return HookResult.pending;
	if (given.length == 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Library: `load_library` requires at least one candidate library path", "pass one or more non-empty comptime string literals");
		return HookResult.failed;
	}
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) paths;
	bool ownsPaths = true;
	scope(exit) if (ownsPaths) fp.dynarray.free(paths);
	foreach (ref item; given) {
		if (item.kind != doir.core.components.semantics.ComptimeKind.bytes) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Library: every path passed to `load_library` must be a comptime string", "pass string literals typed as `std.null_terminated_string` or `compiler.byte_pointer`");
			return HookResult.failed;
		}
		immutable id = doir.core.strings.StringId(cast(uint) item.bits);
		if (doir.core.strings.text(*evaluation.strings, id).length == 0) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Library: library path must not be empty", "pass a non-empty dynamic library name or path");
			return HookResult.failed;
		}
		if (!fp.dynarray.pushBack(paths, id)) {
			evaluation.refused = true;
			return HookResult.failed;
		}
	}
	immutable existing = findMatchingLibrary(*evaluation.store, fp.dynarray.slice(paths));
	if (existing != ecrs.registry.invalidEntity) {
		result = doir.core.components.semantics.Comptime([existing], 0, doir.core.components.semantics.ComptimeKind.entity);
		return HookResult.done;
	}
	auto store = evaluation.store;
	immutable libEntity = doir.core.evaluation.createEntity(evaluation, site);
	bool made = libEntity != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.types.Library)(*store, libEntity, doir.core.components.types.Library([site], paths));
	if (made) ownsPaths = false;
	made = made
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, libEntity, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.types.Library)(evaluation, libEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, libEntity);
	if (made) {
		result = doir.core.components.semantics.Comptime([libEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return HookResult.done;
	}
	if (libEntity != ecrs.registry.invalidEntity && evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, libEntity);
	evaluation.refused = true;
	return HookResult.failed;
}

/// Binds a bodyless function prototype to a dynamic library in place (`FP-Load`); serves `compiler.load_from_library` and `std.meta.functions.load_from_library`.
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   site = Call declaration binding the prototype.
///   given = `[library, function]` entity arguments.
///   result = Receives `ComptimeKind.entity` naming the prototype.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on invalid target, body, conflict, freeze, or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime output;
/// assert(loadFromLibrary(evaluation, ecrs.context.addEntity(store), null, output) == HookResult.failed);
/// ---
HookResult loadFromLibrary(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Load: `load_from_library` expects a library and a function prototype", "pass the library from `load_library` and a bodyless function declaration");
		return HookResult.failed;
	}
	auto store = evaluation.store;
	ecrs.registry.EntityId libEntity = doir.core.types.through(*store, given[0].entity);
	if (!ecrs.context.hasComponent!(doir.core.components.types.Library)(*store, libEntity))
		if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, libEntity))
			if (folded.kind == doir.core.components.semantics.ComptimeKind.entity) libEntity = doir.core.types.through(*store, folded.entity);
	if (!ecrs.context.hasComponent!(doir.core.components.types.Library)(*store, libEntity)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Load: first argument is not a dynamic library", "pass a handle returned by `load_library`");
		return HookResult.failed;
	}
	immutable targetEntity = doir.core.types.demandThrough(evaluation, given[1].entity);
	immutable bool isFn = isFunctionDeclaration(evaluation, targetEntity);
	immutable bool isExternData = !isFn && doir.core.types.isExternDataDeclaration(*store, targetEntity);
	if (!isFn && !isExternData) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Load: only a function prototype or external global data declaration can be loaded from a library", "pass a bodyless function prototype or valueless external pointer declaration");
		return HookResult.failed;
	}
	if (isFn && doir.core.evaluation.hasBody(*store, targetEntity)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([targetEntity], "this function defines a body here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Load: cannot bind a function that already has a body to a library", "declare a bodyless prototype before calling `load_from_library`", related[]);
		return HookResult.failed;
	}
	if (isFrozenLowerLevel(evaluation, site, targetEntity)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([targetEntity], "declared in a lower frozen level here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot bind a lower level's frozen prototype to a library", "bind prototypes in the level that declares them", related[]);
		return HookResult.failed;
	}
	if (const existing = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*store, targetEntity)) {
		if (existing.library == libEntity) {
			result = doir.core.components.semantics.Comptime([targetEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
			return HookResult.done;
		}
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([existing.site], "prototype was already bound to another library here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "FP-Load: prototype is already bound to a different library", "bind each prototype to at most one dynamic library", related[]);
		return HookResult.failed;
	}
	if (!ecrs.context.setComponent!(doir.core.components.types.ImportedFrom)(*store, targetEntity, doir.core.components.types.ImportedFrom([libEntity, site]))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.ImportedFrom)(evaluation, targetEntity)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	result = doir.core.components.semantics.Comptime([targetEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return HookResult.done;
}

/// Renames a function or static declaration's ABI symbol in place (`M-SymbolName`); serves `compiler.set_symbol_name` and `std.meta.symbols.set_symbol_name`.
///
/// Params:
///   evaluation = Core evaluation owning the entity store and string table.
///   site = Call declaration renaming the symbol.
///   given = `[functionOrStatic, name]` arguments.
///   result = Receives `ComptimeKind.entity` naming the target declaration.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on non-function/static target, empty name, freeze, or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime output;
/// assert(setSymbolName(evaluation, ecrs.context.addEntity(store), null, output) == HookResult.failed);
/// ---
HookResult setSymbolName(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-SymbolName: only a function or static declaration has a symbol name", "pass a function or static declaration, not a scalar value");
		return HookResult.failed;
	}
	if (evaluation.strings is null) return HookResult.pending;
	if (given[1].kind != doir.core.components.semantics.ComptimeKind.bytes) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-SymbolName: symbol name must be a comptime string", "pass a string literal typed as `std.null_terminated_string` or `compiler.byte_pointer`");
		return HookResult.failed;
	}
	immutable nameId = doir.core.strings.StringId(cast(uint) given[1].bits);
	if (doir.core.strings.text(*evaluation.strings, nameId).length == 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-SymbolName: symbol name must not be empty", "pass a non-empty ABI symbol name");
		return HookResult.failed;
	}
	auto store = evaluation.store;
	immutable target = doir.core.types.demandThrough(evaluation, given[0].entity);
	if (doir.core.modifiers.isOverloadSet(*store, target)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Overload: an overload set is a name, not a function, so it has no symbol name", "set symbol names on individual member functions instead");
		return HookResult.failed;
	}
	immutable owner = symbolOwnerOf(evaluation, target);
	if (owner == ecrs.registry.invalidEntity) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], "this declaration is not a function or static slot")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-SymbolName: only a function or static declaration has a symbol name", "pass a function or static declaration to `set_symbol_name`", related[]);
		return HookResult.failed;
	}
	if (isFrozenLowerLevel(evaluation, site, owner)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([owner], "declared in a lower frozen level here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot rename a symbol declared in a lower frozen level", "rename symbols in the level that declares them", related[]);
		return HookResult.failed;
	}
	if (!ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*store, owner, doir.core.components.types.SymbolName(nameId))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.SymbolName)(evaluation, owner)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	result = doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity);
	return HookResult.done;
}

// wrapper: public API entry for `std.static.allocate`
/// Allocates a zero-initialized static storage slot for `T` (`MEM-Static`), memoized per `(call, T)`.
///
/// Params:
///   evaluation = Core evaluation owning the store.
///   site = Enclosing evaluation site.
///   call = Call entity owning the static slot.
///   given = `[T]` type argument.
///   result = Receives `ComptimeKind.staticPointer` targeting the `StaticSlot` entity.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on non-type, always-comptime type, or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime output;
/// assert(staticAllocate(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store), null, output) == HookResult.failed);
/// ---
HookResult staticAllocate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	return allocateStaticWithOptionalAlignment(evaluation, site, call, given, doir.core.components.types.StaticRole.zero, result);
}

// wrapper: public API entry for `std.static.allocate_thread_local`
/// Allocates a thread-local storage slot for `T` (`MEM-TLS`), optionally aligned to at least `alignment_bytes` (`0` = natural alignment), memoized per `(call, T)`.
///
/// Params:
///   evaluation = Core evaluation owning the store.
///   site = Enclosing evaluation site.
///   call = Call entity owning the static slot.
///   given = `[T]` or `[T, alignment_bytes]` arguments.
///   result = Receives `ComptimeKind.staticPointer` targeting the `StaticSlot` entity.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on invalid type/alignment or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime output;
/// assert(staticAllocateThreadLocal(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store), null, output) == HookResult.failed);
/// ---
HookResult staticAllocateThreadLocal(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	return allocateStaticWithOptionalAlignment(evaluation, site, call, given, doir.core.components.types.StaticRole.threadLocal, result);
}

private HookResult allocateStaticWithOptionalAlignment(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.types.StaticRole role, ref doir.core.components.semantics.Comptime result) {
	ulong minAlign = 1;
	if (given.length >= 2) {
		if (given[1].kind != doir.core.components.semantics.ComptimeKind.integer) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: static allocation alignment must be a comptime integer in bytes", "pass 0 for natural alignment or a power-of-two byte alignment such as 16, 32, or 64");
			return HookResult.failed;
		}
		immutable reqAlign = given[1].bits;
		if (reqAlign != 0) {
			if ((reqAlign & (reqAlign - 1)) != 0) {
				cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: static allocation alignment must be zero or a power of two", "pass 0 for natural alignment or a power-of-two byte alignment such as 16, 32, or 64");
				return HookResult.failed;
			}
			minAlign = reqAlign;
		}
	}
	return allocateTypedStaticSlot(evaluation, site, call, given, role, minAlign, result);
}

private HookResult allocateTypedStaticSlot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.types.StaticRole role, ulong minAlignBytes, ref doir.core.components.semantics.Comptime result) {
	immutable typeEntity = typeArgument(evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return HookResult.failed;
	if ((doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Escape: an always-comptime type cannot live in static storage", "allocate a runtime value type in static storage instead");
		return HookResult.failed;
	}
	immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
	if (layout.isNull) return HookResult.failed;
	immutable sizeBytes = layout.get.size == 0 ? 1UL : doir.core.types.storage(layout.get) / 8;
	immutable alignBytes = layout.get.alignment == 0 ? 1UL : doir.core.types.storedAlignment(layout.get) / 8;
	immutable effectiveSize = sizeBytes == 0 ? 1UL : sizeBytes;
	immutable typeAlign = alignBytes == 0 ? 1UL : alignBytes;
	immutable effectiveAlign = minAlignBytes > typeAlign ? minAlignBytes : typeAlign;
	immutable existing = findStaticSlotByRole(*evaluation.store, call, typeEntity, role, effectiveAlign);
	if (existing != ecrs.registry.invalidEntity) {
		result = doir.core.components.semantics.Comptime([existing], 0, doir.core.components.semantics.ComptimeKind.staticPointer);
		return HookResult.done;
	}
	fp.dynarray.DynamicArray!ubyte emptyBytes;
	fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) emptyRelocs;
	return createStaticSlot(evaluation, site, call, typeEntity, role, effectiveSize, effectiveAlign, emptyBytes, emptyRelocs, result);
}

private HookResult fillReadOnlyPayload(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const doir.core.components.semantics.Comptime value,
	ref ecrs.registry.EntityId typeEntity,
	ref ulong sizeBytes,
	ref ulong alignBytes,
	ref fp.dynarray.DynamicArray!ubyte payload,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
) {
	alias Kind = doir.core.components.semantics.ComptimeKind;
	if (value.kind == Kind.bytes) {
		if (evaluation.strings is null) return HookResult.pending;
		const text = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.bits));
		sizeBytes = text.length + 1;
		alignBytes = 1;
		if (!fp.dynarray.resize(payload, cast(size_t) sizeBytes)) { evaluation.refused = true; return HookResult.failed; }
		foreach (i, character; text) payload[i] = cast(ubyte) character;
		payload[text.length] = 0;
		return HookResult.done;
	}
	if (value.kind == Kind.integer || value.kind == Kind.float_) {
		typeEntity = value.entity;
		if (typeEntity != ecrs.registry.invalidEntity) {
			immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
			if (layout.isNull) return HookResult.failed;
			immutable rawSize = doir.core.types.storage(layout.get) / 8;
			immutable rawAlign = doir.core.types.storedAlignment(layout.get) / 8;
			sizeBytes = rawSize == 0 ? 1UL : rawSize;
			alignBytes = rawAlign == 0 ? 1UL : rawAlign;
		} else {
			sizeBytes = 8;
			alignBytes = 8;
		}
		if (!fp.dynarray.resize(payload, cast(size_t) sizeBytes)) { evaluation.refused = true; return HookResult.failed; }
		foreach (i; 0 .. cast(size_t) sizeBytes)
			payload[i] = i < 8 ? cast(ubyte) ((value.bits >> (i * 8)) & 0xFF) : 0;
		return HookResult.done;
	}
	if (value.kind == Kind.vector) {
		doir.core.std.vector.VectorDescriptor vecDesc;
		if (!doir.core.std.vector.describeVector(evaluation, value.entity, vecDesc)) return HookResult.failed;
		typeEntity = vecDesc.vectorType;
		immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
		if (layout.isNull) return HookResult.failed;
		sizeBytes = vecDesc.totalBytes;
		immutable rawAlign = doir.core.types.storedAlignment(layout.get) / 8;
		alignBytes = rawAlign == 0 ? 1UL : rawAlign;
		if (!fp.dynarray.resize(payload, cast(size_t) sizeBytes)) { evaluation.refused = true; return HookResult.failed; }
		if (!doir.core.std.vector.readVectorBytes(evaluation, value, fp.dynarray.slice(payload))) return HookResult.failed;
		return HookResult.done;
	}
	if (doir.core.components.semantics.isWideNumberKind(value.kind)) {
		if (evaluation.strings is null) return HookResult.pending;
		ubyte[16] raw;
		if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, value.bits, raw)) return HookResult.failed;
		typeEntity = value.entity;
		sizeBytes = 16;
		alignBytes = 16;
		if (!fp.dynarray.resize(payload, 16)) { evaluation.refused = true; return HookResult.failed; }
		foreach (i; 0 .. 16) payload[i] = raw[i];
		return HookResult.done;
	}
	return fillReadOnlyCompositeOrPointer(evaluation, site, value, typeEntity, sizeBytes, alignBytes, payload, relocs);
}

private HookResult fillReadOnlyCompositeOrPointer(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const doir.core.components.semantics.Comptime value,
	ref ecrs.registry.EntityId typeEntity,
	ref ulong sizeBytes,
	ref ulong alignBytes,
	ref fp.dynarray.DynamicArray!ubyte payload,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
) {
	alias Kind = doir.core.components.semantics.ComptimeKind;
	if (value.kind == Kind.staticPointer || value.kind == Kind.pointer) {
		immutable ptrBits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
		sizeBytes = ptrBits / 8;
		alignBytes = sizeBytes;
		if (value.kind == Kind.pointer) typeEntity = value.entity;
		if (!fp.dynarray.resize(payload, cast(size_t) sizeBytes)) { evaluation.refused = true; return HookResult.failed; }
		foreach (ref byteVal; fp.dynarray.slice(payload)) byteVal = 0;
		return doir.core.host_memory.serializeRelocatablePointer(evaluation, site, value, 0, sizeBytes, relocs) ? HookResult.done : HookResult.failed;
	}
	if (value.kind == Kind.entity && value.entity != ecrs.registry.invalidEntity
		&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, value.entity)) {
		const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, value.entity);
		if (typeComp is null) return HookResult.failed;
		typeEntity = doir.core.types.demandThrough(evaluation, typeComp.type);
		if ((doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Escape: an always-comptime type cannot live in static storage", "allocate a runtime value type in static storage instead");
			return HookResult.failed;
		}
		immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
		if (layout.isNull) return HookResult.failed;
		immutable rawSize = doir.core.types.storage(layout.get) / 8;
		immutable rawAlign = doir.core.types.storedAlignment(layout.get) / 8;
		sizeBytes = rawSize == 0 ? 1UL : rawSize;
		alignBytes = rawAlign == 0 ? 1UL : rawAlign;
		if (!fp.dynarray.resize(payload, cast(size_t) sizeBytes)) { evaluation.refused = true; return HookResult.failed; }
		foreach (ref byteVal; fp.dynarray.slice(payload)) byteVal = 0;
		return doir.core.host_memory.serializeComptimeAggregateInto(evaluation, site, value.entity, typeEntity, 0, fp.dynarray.slice(payload), relocs)
			? HookResult.done : HookResult.failed;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Escape: this value cannot be stored in read-only static storage", "pass a comptime scalar, vector, string literal, aggregate, or static/function pointer");
	return HookResult.failed;
}

/// Allocates an initialized read-only static storage slot for a comptime scalar, vector, string, pointer, or aggregate (`MEM-Static`, `MEM-String`, `O-Reloc`).
///
/// Params:
///   evaluation = Core evaluation owning the store and string table.
///   site = Enclosing evaluation site.
///   call = Call entity owning the static slot.
///   given = `[value]` comptime value to store.
///   result = Receives `ComptimeKind.staticPointer` targeting the `StaticSlot` entity.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on non-storable value or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable textId = doir.core.strings.intern(strings, "hi");
/// immutable doir.core.components.semantics.Comptime[1] arguments = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], textId.value, doir.core.components.semantics.ComptimeKind.bytes)];
/// doir.core.components.semantics.Comptime output;
/// assert(staticAllocateReadOnly(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store), arguments[], output) == HookResult.done);
/// ---
HookResult staticAllocateReadOnly(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 1) return HookResult.pending;
	fp.dynarray.DynamicArray!ubyte payload;
	fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs;
	bool ownsPayload = true;
	scope(exit) if (ownsPayload) { fp.dynarray.free(payload); fp.dynarray.free(relocs); }
	ecrs.registry.EntityId typeEntity = ecrs.registry.invalidEntity;
	ulong sizeBytes;
	ulong alignBytes;
	sizeBytes = 1;
	alignBytes = 1;
	immutable filled = fillReadOnlyPayload(evaluation, site, given[0], typeEntity, sizeBytes, alignBytes, payload, relocs);
	if (filled != HookResult.done) return filled;
	immutable existing = findReadOnlyStaticSlot(*evaluation.store, call, alignBytes, fp.dynarray.slice(payload), fp.dynarray.slice(relocs));
	if (existing != ecrs.registry.invalidEntity) {
		result = doir.core.components.semantics.Comptime([existing], 0, doir.core.components.semantics.ComptimeKind.staticPointer);
		return HookResult.done;
	}
	immutable status = createStaticSlot(evaluation, site, call, typeEntity, doir.core.components.types.StaticRole.readOnly, sizeBytes, alignBytes, payload, relocs, result);
	if (status == HookResult.done) ownsPayload = false;
	return status;
}

private bool syncFrozenStaticBytes(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.std.memory.ComptimeMemory memory, ecrs.registry.EntityId slotEntity, doir.core.components.types.StaticSlot* slot) {
	const liveBytes = doir.core.std.memory.findStaticBytes(memory, slotEntity);
	if (liveBytes.length == 0) return true;
	const liveRelocs = doir.core.std.memory.findStaticRelocations(memory, slotEntity);
	immutable targetSize = slot.sizeBytes == 0 ? 1 : cast(size_t) slot.sizeBytes;
	fp.dynarray.clear(slot.bytes);
	if (!fp.dynarray.resize(slot.bytes, targetSize)) { evaluation.refused = true; return false; }
	foreach (ref byteVal; fp.dynarray.slice(slot.bytes)) byteVal = 0;
	immutable copyLen = liveBytes.length < targetSize ? liveBytes.length : targetSize;
	foreach (i; 0 .. copyLen) slot.bytes[i] = liveBytes[i];
	fp.dynarray.clear(slot.relocations);
	foreach (ref reloc; liveRelocs) {
		if (!fp.dynarray.pushBack(slot.relocations, doir.core.components.types.StaticRelocation([reloc.target], reloc.offset, reloc.addend, reloc.widthBytes))) {
			evaluation.refused = true;
			return false;
		}
		// Zero relocated spans in persisted slot bytes so host ASLR pointers never leak (`H-Det`).
		immutable start = cast(size_t) reloc.offset;
		immutable end = start + cast(size_t) reloc.widthBytes;
		if (end <= targetSize) {
			foreach (i; start .. end) slot.bytes[i] = 0;
		}
	}
	return true;
}

/// Seals a mutable comptime-initialized `StaticSlot` read-only so it emits into `read_only` or `read_only_relocated` (`MEM-Static`, `MEM-Access`).
///
/// Params:
///   evaluation = Core evaluation owning the store and comptime memory.
///   site = Enclosing evaluation site.
///   given = `[slot]` static pointer at offset 0.
///   result = Receives `ComptimeKind.staticPointer` targeting the same `StaticSlot`.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on invalid/TLS/extern pointer or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime output;
/// assert(staticFreezeReadOnly(evaluation, ecrs.context.addEntity(store), null, output) == HookResult.failed);
/// ---
HookResult staticFreezeReadOnly(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 1) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: `std.static.freeze_read_only` expects one static slot pointer", "pass the pointer returned by `std.static.allocate`");
		return HookResult.failed;
	}
	auto memory = evaluation.activeComptimeMemory !is null ? evaluation.activeComptimeMemory : &evaluation.comptimeMemory;
	ecrs.registry.EntityId slotEntity = ecrs.registry.invalidEntity;
	long byteOffset = 0;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		slotEntity = given[0].entity;
		byteOffset = cast(long) given[0].bits;
	} else if (given[0].kind == doir.core.components.semantics.ComptimeKind.pointer) {
		immutable resolved = doir.core.std.memory.resolvePointerTarget(*memory, given[0].bits);
		if (resolved.kind == doir.core.std.memory.PointerTargetKind.threadLocal) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-TLS: cannot freeze a thread-local static slot as read-only", "use `std.static.allocate` for data that will be frozen read-only");
			return HookResult.failed;
		}
		if (resolved.kind != doir.core.std.memory.PointerTargetKind.relocatable) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: `std.static.freeze_read_only` expects a static storage pointer", "pass the pointer returned by `std.static.allocate`");
			return HookResult.failed;
		}
		slotEntity = resolved.target;
		byteOffset = resolved.addend;
	} else {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: `std.static.freeze_read_only` expects a static storage pointer", "pass the pointer returned by `std.static.allocate`");
		return HookResult.failed;
	}
	if (byteOffset != 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-Static: `std.static.freeze_read_only` requires the base pointer of a static slot", "pass the slot base pointer rather than an interior pointer");
		return HookResult.failed;
	}
	auto slot = ecrs.context.findForWriting!(doir.core.components.types.StaticSlot)(*evaluation.store, slotEntity);
	if (slot is null) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Extern: cannot freeze an external declaration or function as read-only static data", "pass a locally allocated static slot from `std.static.allocate`");
		return HookResult.failed;
	}
	if (slot.role == doir.core.components.types.StaticRole.threadLocal) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-TLS: cannot freeze a thread-local static slot as read-only", "use `std.static.allocate` for data that will be frozen read-only");
		return HookResult.failed;
	}
	if (!syncFrozenStaticBytes(evaluation, *memory, slotEntity, slot)) return HookResult.failed;
	slot.role = doir.core.components.types.StaticRole.readOnly;
	if (!doir.core.evaluation.wrote!(doir.core.components.types.StaticSlot)(evaluation, slotEntity)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	doir.core.std.memory.freezeStatic(*memory, slotEntity);
	if (memory !is &evaluation.comptimeMemory)
		doir.core.std.memory.freezeStatic(evaluation.comptimeMemory, slotEntity);
	result = doir.core.components.semantics.Comptime([slotEntity], 0, doir.core.components.semantics.ComptimeKind.staticPointer);
	return HookResult.done;
}

private HookResult createStaticSlot(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ecrs.registry.EntityId call,
	ecrs.registry.EntityId typeEntity,
	doir.core.components.types.StaticRole role,
	ulong sizeBytes,
	ulong alignBytes,
	ref fp.dynarray.DynamicArray!ubyte payload,
	ref fp.dynarray.DynamicArray!(doir.core.components.types.StaticRelocation) relocs,
	ref doir.core.components.semantics.Comptime result,
) {
	auto store = evaluation.store;
	immutable slotEntity = doir.core.evaluation.createEntity(evaluation, site);
	immutable made = slotEntity != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.types.StaticSlot)(*store, slotEntity, doir.core.components.types.StaticSlot([typeEntity, call], role, sizeBytes, alignBytes, payload, relocs))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, slotEntity, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.types.StaticSlot)(evaluation, slotEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, slotEntity);
	if (made) {
		result = doir.core.components.semantics.Comptime([slotEntity], 0, doir.core.components.semantics.ComptimeKind.staticPointer);
		return HookResult.done;
	}
	if (slotEntity != ecrs.registry.invalidEntity && evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, slotEntity);
	evaluation.refused = true;
	return HookResult.failed;
}

private ecrs.registry.EntityId findMatchingLibrary(ref const ecrs.context.Context store, const(doir.core.strings.StringId)[] paths) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.Library)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(store, compId);
	if (storage is null) return ecrs.registry.invalidEntity;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const existing = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.types.Library)(store, owner).paths);
		if (existing.length != paths.length) continue;
		bool matches = true;
		foreach (i; 0 .. paths.length)
			if (existing[i] != paths[i]) {
				matches = false;
				break;
			}
		if (matches) return owner;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findStaticSlotByRole(ref const ecrs.context.Context store, ecrs.registry.EntityId call, ecrs.registry.EntityId typeEntity, doir.core.components.types.StaticRole role, ulong alignBytes) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.StaticSlot)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(store, compId);
	if (storage is null) return ecrs.registry.invalidEntity;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const slot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, owner);
		if (slot.role == role && slot.site == call && slot.type == typeEntity && slot.alignBytes == alignBytes) return owner;
	}
	return ecrs.registry.invalidEntity;
}

private bool staticRelocsEqual(const(doir.core.components.types.StaticRelocation)[] left, const(doir.core.components.types.StaticRelocation)[] right) {
	if (left.length != right.length) return false;
	foreach (i, ref item; left)
		if (item.target != right[i].target || item.offset != right[i].offset || item.addend != right[i].addend || item.widthBytes != right[i].widthBytes)
			return false;
	return true;
}

private ecrs.registry.EntityId findReadOnlyStaticSlot(ref const ecrs.context.Context store, ecrs.registry.EntityId call, ulong alignBytes, const(ubyte)[] payload, const(doir.core.components.types.StaticRelocation)[] relocs) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.StaticSlot)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(store, compId);
	if (storage is null) return ecrs.registry.invalidEntity;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const slot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, owner);
		if (slot.role != doir.core.components.types.StaticRole.readOnly || slot.site != call || slot.alignBytes != alignBytes) continue;
		const existing = fp.dynarray.slice(slot.bytes);
		if (existing.length != payload.length || !staticRelocsEqual(fp.dynarray.slice(slot.relocations), relocs)) continue;
		bool matches = true;
		foreach (i; 0 .. payload.length)
			if (existing[i] != payload[i]) {
				matches = false;
				break;
			}
		if (matches) return owner;
	}
	return ecrs.registry.invalidEntity;
}

private bool isFunctionDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	if (declared is null) return false;
	immutable typeEntity = doir.core.types.demandThrough(evaluation, declared.type);
	return doir.core.types.shapeOf(*evaluation.store, typeEntity) == doir.core.types.Shape.function_;
}

private ecrs.registry.EntityId symbolOwnerOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	auto store = evaluation.store;
	if (isFunctionDeclaration(evaluation, target)) return target;
	if (doir.core.types.isExternDataDeclaration(*store, target)) return target;
	if (ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, target)) return target;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, target))
		if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer
			&& ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, folded.entity))
			return folded.entity;
	return ecrs.registry.invalidEntity;
}

private bool isFrozenLowerLevel(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	immutable siteRoot = doir.core.modifiers.rootOf(*evaluation.store, site);
	immutable targetRoot = doir.core.modifiers.rootOf(*evaluation.store, target);
	if (targetRoot == ecrs.registry.invalidEntity || siteRoot == targetRoot) return false;
	if (ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*evaluation.store, targetRoot)) return true;
	if (siteRoot == ecrs.registry.invalidEntity) return false;
	immutable siteLevel = doir.core.evaluation.levelOf(evaluation, siteRoot);
	immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
	return siteLevel != fp.pointer.notFound && targetLevel != fp.pointer.notFound && targetLevel > siteLevel;
}

// wrapper: C-ABI table entry for `load_library`
private extern(C) HookResult loadLibraryHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return loadLibrary(evaluationOf(host), site, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `meta.functions.load_from_library`
private extern(C) HookResult loadFromLibraryHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return loadFromLibrary(evaluationOf(host), site, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `meta.symbols.set_symbol_name`
private extern(C) HookResult setSymbolNameHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return setSymbolName(evaluationOf(host), site, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `static.allocate`
private extern(C) HookResult staticAllocateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return staticAllocate(evaluationOf(host), site, call, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `static.allocate_read_only`
private extern(C) HookResult staticAllocateReadOnlyHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return staticAllocateReadOnly(evaluationOf(host), site, call, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `static.freeze_read_only`
private extern(C) HookResult staticFreezeReadOnlyHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return staticFreezeReadOnly(evaluationOf(host), site, argumentsOf(arguments, count), *result);
}

// wrapper: C-ABI table entry for `static.allocate_thread_local`
private extern(C) HookResult staticAllocateThreadLocalHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return staticAllocateThreadLocal(evaluationOf(host), site, call, argumentsOf(arguments, count), *result);
}


// --- machine primitives ------------------------------------------------------

/// How to fix an operation undefined at comptime (`N-Undefined`, `C-Interpret`).
enum undefinedHint = "check the operands before the operation; dividing by zero and shifting by at least the width are undefined, and a comptime evaluation that meets one does not compile";

// Which operands a primitive takes.
private enum Family : ubyte { integer, float_, overflow }

// The number type of `t`: its width and whether it is signed or a float; invalid width 0 if it is no base type.
private doir.core.primitives.Number numberOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	auto layout = doir.core.types.layoutOf(evaluation, typeEntity);
	if (layout.isNull || doir.core.types.shapeOf(*evaluation.store, typeEntity) != doir.core.types.Shape.base) return doir.core.primitives.Number.init;
	if (layout.get.size == 0 || (layout.get.size > 64 && layout.get.size != 128)) return doir.core.primitives.Number.init;
	immutable flags = doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end);
	return doir.core.primitives.Number(
		layout.get.size,
		(flags & doir.core.components.ast.Flags.Signed) != 0,
		(flags & doir.core.components.ast.Flags.Float) != 0,
		(flags & doir.core.components.ast.Flags.BFloat) != 0,
		(flags & doir.core.components.ast.Flags.ExtendedFloat) != 0,
	);
}

// The type `prototype` returns, through its aliases: what a comparison's 0 or 1 is.
private ecrs.registry.EntityId returnTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId prototype) {
	auto store = evaluation.store;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, prototype);
	if (type is null) return ecrs.registry.invalidEntity;
	immutable functionType = doir.core.types.demandThrough(evaluation, type.type);
	auto returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	if (returned is null) return ecrs.registry.invalidEntity;
	return doir.core.types.demandThrough(evaluation, returned.type);
}

private HookResult bigIntPrimitive(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, doir.core.primitives.Operation operation, Family family, doir.core.primitives.Number number, doir.core.components.semantics.Comptime* result) {
	doir.core.wide_numbers.BigInt leftVal, rightVal;
	if (!doir.core.wide_numbers.readBigIntBytes(*evaluation.strings, given[0].bits, number.width, leftVal)) return HookResult.pending;
	if (given.length == 2 && !doir.core.wide_numbers.readBigIntBytes(*evaluation.strings, given[1].bits, number.width, rightVal)) return HookResult.pending;
	immutable bool compares = family == Family.overflow || (operation >= doir.core.primitives.Operation.isEqual && operation <= doir.core.primitives.Operation.isPositive);
	immutable resultType = compares ? returnTypeOf(evaluation, prototype) : given[0].entity;
	if (resultType == ecrs.registry.invalidEntity) return HookResult.pending;
	immutable sign = number.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
	if (family == Family.overflow) {
		immutable ovf = doir.core.wide_numbers.wouldOverflowBigInt(operation, sign, leftVal, rightVal);
		if (ovf.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
		if (ovf.status == doir.core.primitives.Status.undefined) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint);
			return HookResult.failed;
		}
		return answer(result, doir.core.components.semantics.Comptime([resultType], ovf.bits, doir.core.components.semantics.ComptimeKind.integer));
	}
	immutable bigAns = doir.core.wide_numbers.evaluateBigInt(operation, sign, leftVal, rightVal);
	if (bigAns.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
	if (bigAns.status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint);
		return HookResult.failed;
	}
	if (compares) return answer(result, doir.core.components.semantics.Comptime([resultType], bigAns.scalar, doir.core.components.semantics.ComptimeKind.integer));
	ulong idBits;
	idBits = 0;
	if (!doir.core.wide_numbers.internBigIntBytes(*evaluation.strings, bigAns.value, idBits)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([resultType], idBits, doir.core.components.semantics.ComptimeKind.wideInteger));
}

private HookResult widePrimitive(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, doir.core.primitives.Operation operation, Family family, doir.core.primitives.Number number, doir.core.components.semantics.Comptime* result) {
	if (evaluation.strings is null) return HookResult.pending;
	if (!number.float_ && number.width != 128 && number.width <= doir.core.wide_numbers.maxBigIntBits)
		return bigIntPrimitive(evaluation, site, prototype, given, operation, family, number, result);
	ubyte[16] leftRaw = 0;
	ubyte[16] rightRaw = 0;
	if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, given[0].bits, leftRaw)) return HookResult.pending;
	if (given.length == 2 && !doir.core.wide_numbers.readWideBytes(*evaluation.strings, given[1].bits, rightRaw)) return HookResult.pending;
	immutable bool compares = family == Family.overflow || (operation >= doir.core.primitives.Operation.isEqual && operation <= doir.core.primitives.Operation.isPositive);
	immutable resultType = compares ? returnTypeOf(evaluation, prototype) : given[0].entity;
	if (resultType == ecrs.registry.invalidEntity) return HookResult.pending;
	if (family == Family.overflow) {
		if (number.float_) return HookResult.pending;
		immutable sign = number.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
		immutable ovf = doir.core.wide_numbers.wouldOverflowInt128(operation, sign, doir.core.wide_numbers.u128FromBytes(leftRaw), doir.core.wide_numbers.u128FromBytes(rightRaw));
		if (ovf.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
		if (ovf.status == doir.core.primitives.Status.undefined) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint);
			return HookResult.failed;
		}
		return answer(result, doir.core.components.semantics.Comptime([resultType], ovf.bits, doir.core.components.semantics.ComptimeKind.integer));
	}
	immutable wideAns = number.extendedFloat
		? doir.core.wide_numbers.evaluateF80(operation, doir.core.wide_numbers.f80FromBytes(leftRaw), doir.core.wide_numbers.f80FromBytes(rightRaw))
		: doir.core.wide_numbers.evaluateInt128(operation, number.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned, doir.core.wide_numbers.u128FromBytes(leftRaw), doir.core.wide_numbers.u128FromBytes(rightRaw));
	if (wideAns.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
	if (wideAns.status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint);
		return HookResult.failed;
	}
	if (compares) return answer(result, doir.core.components.semantics.Comptime([resultType], wideAns.scalar, doir.core.components.semantics.ComptimeKind.integer));
	ulong idBits;
	idBits = 0;
	if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, wideAns.bytes, idBits)) {
		evaluation.refused = true;
		return HookResult.failed;
	}
	immutable kind = number.float_ ? doir.core.components.semantics.ComptimeKind.wideFloat : doir.core.components.semantics.ComptimeKind.wideInteger;
	return answer(result, doir.core.components.semantics.Comptime([resultType], idBits, kind));
}

// Runs `operation` on the call's operands, of the type the first carries (C-Interpret); an undefined one is reported at `site`.
private HookResult primitive(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, doir.core.primitives.Operation operation, Family family, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length == 0 || given.length > 2) return HookResult.pending;
	if (family == Family.integer && given.length == 2
		&& (operation == doir.core.primitives.Operation.isEqual || operation == doir.core.primitives.Operation.isNotEqual)
		&& given[0].kind == doir.core.components.semantics.ComptimeKind.entity && given[1].kind == doir.core.components.semantics.ComptimeKind.entity) {
		immutable resultType = returnTypeOf(*evaluation, prototype);
		if (resultType == ecrs.registry.invalidEntity) return HookResult.pending;
		immutable equal = doir.core.types.through(*evaluation.store, given[0].entity) == doir.core.types.through(*evaluation.store, given[1].entity);
		immutable bit = operation == doir.core.primitives.Operation.isEqual ? (equal ? 1UL : 0UL) : (equal ? 0UL : 1UL);
		*result = doir.core.components.semantics.Comptime([resultType], bit, doir.core.components.semantics.ComptimeKind.integer);
		return HookResult.done;
	}
	foreach (ref givenArgs; given)
		if ((givenArgs.kind != doir.core.components.semantics.ComptimeKind.integer && givenArgs.kind != doir.core.components.semantics.ComptimeKind.float_ && !doir.core.components.semantics.isWideNumberKind(givenArgs.kind)) || givenArgs.entity == ecrs.registry.invalidEntity) return HookResult.pending;
	immutable type = given[0].entity;
	immutable number = numberOf(*evaluation, type);
	if (number.width == 0 || (family == Family.float_) != number.float_) return HookResult.pending;
	if (number.width > 64 || doir.core.components.semantics.isWideNumberKind(given[0].kind))
		return widePrimitive(*evaluation, site, prototype, given, operation, family, number, result);
	immutable secondType = given.length == 2 ? given[1].bits : 0;
	immutable answer = family == Family.overflow ? doir.core.primitives.wouldOverflow(operation, number, given[0].bits, secondType) : doir.core.primitives.evaluate(operation, number, given[0].bits, secondType);
	final switch (answer.status) {
		case doir.core.primitives.Status.unsupported: return HookResult.pending;
		case doir.core.primitives.Status.undefined:
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-Undefined: this comptime evaluation meets an undefined operation, a division by zero or a shift by at least the width", undefinedHint); // a refusal sets `refused`
			return HookResult.failed;
		case doir.core.primitives.Status.defined: break;
	}
	immutable compares = family == Family.overflow || (operation >= doir.core.primitives.Operation.isEqual && operation <= doir.core.primitives.Operation.isPositive);
	immutable resultType = compares ? returnTypeOf(*evaluation, prototype) : type;
	if (resultType == ecrs.registry.invalidEntity) return HookResult.pending;
	immutable isFloatResult = number.float_ && !compares;
	*result = doir.core.components.semantics.Comptime([resultType], answer.bits, isFloatResult ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer);
	return HookResult.done;
}

// Which numeric conversion hook is being invoked.
private enum Conversion : ubyte { widen, truncate, floatConvert }

private HookResult wideConversion(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId to, doir.core.primitives.Number from, doir.core.primitives.Number into, const doir.core.components.semantics.Comptime input, doir.core.components.semantics.Comptime* result) {
	if (evaluation.strings is null) return HookResult.pending;
	if (!from.float_ && !into.float_ && ((from.width > 64 && from.width != 128) || (into.width > 64 && into.width != 128))) {
		doir.core.wide_numbers.BigInt srcBig;
		if (from.width > 64 && !doir.core.wide_numbers.readBigIntBytes(*evaluation.strings, input.bits, from.width, srcBig))
			return HookResult.pending;
		immutable bigAns = doir.core.wide_numbers.convertBigInt(from, into, srcBig, input.bits);
		if (bigAns.status != doir.core.primitives.Status.defined) return HookResult.pending;
		if (into.width <= 64)
			return answer(result, doir.core.components.semantics.Comptime([to], bigAns.scalar, doir.core.components.semantics.ComptimeKind.integer));
		ulong idBits;
		idBits = 0;
		if (!doir.core.wide_numbers.internBigIntBytes(*evaluation.strings, bigAns.value, idBits)) {
			evaluation.refused = true;
			return HookResult.failed;
		}
		return answer(result, doir.core.components.semantics.Comptime([to], idBits, doir.core.components.semantics.ComptimeKind.wideInteger));
	}
	ubyte[16] raw = 0;
	if (doir.core.components.semantics.isWideNumberKind(input.kind)) {
		if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, input.bits, raw)) return HookResult.pending;
	}
	immutable wideAns = doir.core.wide_numbers.convertWide(from, into, raw, input.bits);
	if (wideAns.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
	if (wideAns.status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-FloatConvert: this comptime conversion gives a value the destination's type cannot hold", "convert a value that fits the destination's type, or widen the destination");
		return HookResult.failed;
	}
	if (into.width > 64) {
		ulong idBits;
		idBits = 0;
		if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, wideAns.bytes, idBits)) {
			evaluation.refused = true;
			return HookResult.failed;
		}
		immutable kind = into.float_ ? doir.core.components.semantics.ComptimeKind.wideFloat : doir.core.components.semantics.ComptimeKind.wideInteger;
		return answer(result, doir.core.components.semantics.Comptime([to], idBits, kind));
	}
	return answer(result, doir.core.components.semantics.Comptime([to], wideAns.scalar, into.float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer));
}

// numbers.widen, truncate and float_convert: the operand as the type the call's destination declares (N-Convert, N-FloatConvert).
private HookResult conversion(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, Conversion kind, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	auto store = evaluation.store;
	if (given.length != 1 || (given[0].kind != doir.core.components.semantics.ComptimeKind.integer && given[0].kind != doir.core.components.semantics.ComptimeKind.float_ && !doir.core.components.semantics.isWideNumberKind(given[0].kind)) || given[0].entity == ecrs.registry.invalidEntity) return HookResult.pending;
	auto destination = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, call);
	if (destination is null) return HookResult.pending;
	ecrs.registry.EntityId to = doir.core.types.demandThrough(*evaluation, destination.type);
	if (evaluation.typeHook !is null) to = evaluation.typeHook(evaluation.typeContext, to);
	immutable from = numberOf(*evaluation, given[0].entity), into = numberOf(*evaluation, to);
	if (from.width == 0 || into.width == 0) return HookResult.pending;
	if (kind != Conversion.floatConvert && (from.float_ || into.float_)) return HookResult.pending;
	if (kind == Conversion.widen && into.width < from.width) return HookResult.pending;
	if (kind == Conversion.truncate && into.width > from.width) return HookResult.pending;
	if (from.width > 64 || into.width > 64)
		return wideConversion(*evaluation, site, to, from, into, given[0], result);
	immutable answer = doir.core.primitives.convert(from, into, given[0].bits);
	if (answer.status == doir.core.primitives.Status.unsupported) return HookResult.pending;
	if (answer.status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-FloatConvert: this comptime conversion gives a value the destination's type cannot hold", "convert a value that fits the destination's type, or widen the destination"); // a refusal sets `refused`
		return HookResult.failed;
	}
	*result = doir.core.components.semantics.Comptime([to], answer.bits, into.float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer);
	return HookResult.done;
}

private extern(C) HookResult staticThreadLocalHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "MEM-TLS: `std.static.thread_local` expects a single external global declaration", "pass a valueless external pointer declaration");
		return HookResult.failed;
	}
	if (!doir.core.modifiers.applyThreadLocal(*evaluation, site, given[0].entity)) return HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([doir.core.types.demandThrough(*evaluation, given[0].entity)], 0, doir.core.components.semantics.ComptimeKind.entity));
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult convertHook(Conversion kind)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return conversion(host, site, call, argumentsOf(arguments, count), kind, result);
}

// wrapper: a table entry for `primitives.evaluateBitOp`
private extern(C) HookResult bitOpHook(doir.core.primitives.BitOp op, size_t arity)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != arity || given[0].kind != doir.core.components.semantics.ComptimeKind.integer) return HookResult.pending;
	if (arity == 2 && given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return HookResult.pending;
	immutable number = numberOf(*evaluation, given[0].entity);
	immutable rightBits = arity == 2 ? given[1].bits : 0;
	immutable ans = doir.core.primitives.evaluateBitOp(op, number, given[0].bits, rightBits);
	if (ans.status != doir.core.primitives.Status.defined) return HookResult.pending;
	return answer(result, doir.core.components.semantics.Comptime([given[0].entity], ans.bits, doir.core.components.semantics.ComptimeKind.integer));
}

// wrapper: a table entry for `primitives.evaluateFloatExtra`
private extern(C) HookResult floatExtraHook(doir.core.primitives.FloatExtraOp op, size_t arity)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != arity || given[0].kind != doir.core.components.semantics.ComptimeKind.float_) return HookResult.pending;
	if (arity >= 2 && given[1].kind != doir.core.components.semantics.ComptimeKind.float_) return HookResult.pending;
	if (arity == 3 && given[2].kind != doir.core.components.semantics.ComptimeKind.float_) return HookResult.pending;
	immutable number = numberOf(*evaluation, given[0].entity);
	immutable bBits = arity >= 2 ? given[1].bits : 0;
	immutable cBits = arity == 3 ? given[2].bits : 0;
	immutable ans = doir.core.primitives.evaluateFloatExtra(op, number, given[0].bits, bBits, cBits);
	if (ans.status != doir.core.primitives.Status.defined) return HookResult.pending;
	return answer(result, doir.core.components.semantics.Comptime([given[0].entity], ans.bits, doir.core.components.semantics.ComptimeKind.float_));
}

private extern(C) HookResult unreachableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t, doir.core.components.semantics.Comptime*) {
	cast(void) doir.core.evaluation.report(evaluationOf(host), site, diagnose.Kind.error, "C-Interpret: reached `std.unreachable()` during comptime evaluation", "ensure `std.unreachable()` is only placed on provably dead control-flow paths");
	return HookResult.failed;
}

private extern(C) HookResult assumeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer) return HookResult.pending;
	if ((given[0].bits & 1) == 0) {
		cast(void) doir.core.evaluation.report(evaluationOf(host), site, diagnose.Kind.error, "C-Interpret: `std.assume` condition evaluated to false at comptime", "only pass conditions guaranteed to hold on every reaching path");
		return HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime.init);
}

private extern(C) HookResult expectHook(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length != 2) return HookResult.pending;
	return answer(result, given[0]);
}

private extern(C) HookResult prefetchHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length < 1 || given.length > 3) return HookResult.pending;
	if (given.length == 3 && given[2].kind == doir.core.components.semantics.ComptimeKind.integer && given[2].bits > 3) {
		cast(void) doir.core.evaluation.report(evaluationOf(host), site, diagnose.Kind.error, "MEM-Access: `std.prefetch` locality must be between 0 and 3", "pass locality 0 (NTA), 1 (T2), 2 (T1), or 3 (T0)");
		return HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime.init);
}

// wrapper: a table entry, which a host calls through a C function pointer
private extern(C) HookResult primitiveHook(doir.core.primitives.Operation operation, Family family)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return primitive(host, site, prototype, argumentsOf(arguments, count), operation, family, result);
}

/// The core's table: the hooks over the store and its types and the machine primitives' comptime bodies (`C-Interpret`), at the revision of `reference/host.doir` it implements.
static immutable Entry[] entries = [
	Entry("import", &doir.core.imports.importHook),
	Entry("this_file", &doir.core.host_reflection.thisFileHook),
	Entry("load_library", &loadLibraryHook),
	Entry("meta.entity_of", &identity), Entry("meta.from_entity", &fromEntityHook),
	Entry("meta.call_being_inlined", &doir.core.host_reflection.callBeingInlinedHook),
	Entry("meta.types.array", &constructHook!(true, doir.core.components.ast.ReservedUnique.structural)),
	Entry("meta.types.vector", &doir.core.std.vector.vectorTypeHook),
	Entry("meta.types.pointer", &constructHook!(false, doir.core.components.ast.ReservedUnique.structural)),
	Entry("meta.types.function_pointer", &constructHook!(false, doir.core.components.ast.ReservedUnique.functionPointer)),
	Entry("meta.types.distinct_copy", &distinctCopy),
	Entry("meta.types.set_alignment_bits", &setAlignmentBitsHook),
	Entry("meta.types.is_same_type", &isSameType), Entry("meta.types.converts_implicitly", &doir.core.host_reflection.convertsImplicitlyHook),
	Entry("meta.functions.address", &functionAddressHook),
	Entry("meta.functions.bind_arguments", &bindArgumentsHook!(BindArgumentsMode.metaEntity)),
	Entry("meta.functions.create_overload_set", &createOverloadSetHook),
	Entry("meta.functions.add_overload", &addOverloadHook),
	Entry("meta.functions.load_from_library", &loadFromLibraryHook),
	Entry("meta.symbols.set_symbol_name", &setSymbolNameHook),
	Entry("meta.static.thread_local", &staticThreadLocalHook),
	Entry("functions.address", &functionAddressHook),
	Entry("functions.bind_arguments", &bindArgumentsHook!(BindArgumentsMode.direct)),
	Entry("meta.targets.compile_for", &compileForHook),
	Entry("meta.source_location.start_line", &doir.core.host_reflection.sourceStartLineHook),
	Entry("meta.source_location.start_column", &doir.core.host_reflection.sourceStartColumnHook),
	Entry("meta.source_location.end_line", &doir.core.host_reflection.sourceEndLineHook),
	Entry("meta.source_location.end_column", &doir.core.host_reflection.sourceEndColumnHook),
	Entry("numbers.integer_available", &doir.core.host_reflection.integerAvailableHook),
	Entry("numbers.float_available", &doir.core.host_reflection.floatAvailableHook),
	Entry("numbers.bfloat_available", &doir.core.host_reflection.bfloatAvailableHook),
	Entry("variadic.available", &doir.core.host_reflection.variadicAvailableHook),
	Entry("numbers.widen", &convertHook!(Conversion.widen)), Entry("numbers.truncate", &convertHook!(Conversion.truncate)), Entry("numbers.float_convert", &convertHook!(Conversion.floatConvert)),
	Entry("would_overflow.add", &primitiveHook!(doir.core.primitives.Operation.add, Family.overflow)),
	Entry("would_overflow.subtract", &primitiveHook!(doir.core.primitives.Operation.subtract, Family.overflow)),
	Entry("would_overflow.multiply", &primitiveHook!(doir.core.primitives.Operation.multiply, Family.overflow)),
	Entry("would_overflow.divide", &primitiveHook!(doir.core.primitives.Operation.divide, Family.overflow)),
	Entry("would_overflow.remainder", &primitiveHook!(doir.core.primitives.Operation.remainder, Family.overflow)),
	Entry("would_overflow.shift_left", &primitiveHook!(doir.core.primitives.Operation.shiftLeft, Family.overflow)),
	Entry("would_overflow.negate", &primitiveHook!(doir.core.primitives.Operation.negate, Family.overflow)),
	Entry("would_overflow.truncate", &doir.core.host_reflection.wouldOverflowTruncateHook),
	Entry("packs.count", &doir.core.host_reflection.packsCountHook),
	Entry("packs.type_of", &doir.core.host_reflection.packsTypeOfHook),
	Entry("packs.get", &doir.core.host_reflection.packsGetHook),
	Entry("diagnostics.assert", &assertHook),
	Entry("diagnostics.info", &doir.core.host_reflection.diagnosticInfoHook),
	Entry("diagnostics.warning", &doir.core.host_reflection.diagnosticWarningHook),
	Entry("diagnostics.error", &doir.core.host_reflection.diagnosticErrorHook),
	Entry("is_comptime_evaluation", &doir.core.host_reflection.isComptimeEvaluationHook),
	Entry("static.allocate", &staticAllocateHook),
	Entry("static.allocate_read_only", &staticAllocateReadOnlyHook),
	Entry("static.freeze_read_only", &staticFreezeReadOnlyHook),
	Entry("static.allocate_thread_local", &staticAllocateThreadLocalHook),
	Entry("stack.load", &doir.core.host_memory.stackLoadHook),
	Entry("stack.store", &doir.core.host_memory.stackStoreHook),
	Entry("stack.push", &doir.core.host_memory.stackPushHook),
	Entry("stack.restore", &doir.core.host_memory.stackRestoreHook),
	Entry("stack.allocate", &doir.core.host_memory.stackAllocateHook),
	Entry("stack.top", &doir.core.host_memory.stackTopHook),
	Entry("os.heap.allocate", &doir.core.host_memory.heapAllocateHook),
	Entry("os.heap.reallocate", &doir.core.host_memory.heapReallocateHook),
	Entry("os.heap.free", &doir.core.host_memory.heapFreeHook),
	Entry("pointers.load", &doir.core.host_memory.pointersLoadHook),
	Entry("pointers.store", &doir.core.host_memory.pointersStoreHook),
	Entry("pointers.offset", &doir.core.host_memory.pointersOffsetHook),
	Entry("pointers.element_pointer", &doir.core.host_memory.pointersElementPointerHook),
	Entry("pointers.difference", &doir.core.host_memory.pointersDifferenceHook),
	Entry("pointers.is_null", &doir.core.host_memory.pointersIsNullHook),
	Entry("pointers.null", &doir.core.host_memory.pointersNullHook),
	Entry("pointers.load_field", &doir.core.host_memory.pointersLoadFieldHook),
	Entry("pointers.store_field", &doir.core.host_memory.pointersStoreFieldHook),
	Entry("vector.splat", &doir.core.std.vector.vectorSplatHook),
	Entry("vector.extract_lane", &doir.core.std.vector.vectorExtractLaneHook),
	Entry("vector.insert_lane", &doir.core.std.vector.vectorInsertLaneHook),
	Entry("vector.shuffle_bytes", &doir.core.std.vector.vectorShuffleBytesHook),
	Entry("vector.lane_bitmask", &doir.core.std.vector.vectorLaneBitmaskHook),
	Entry("vector.bitwise_and", &doir.core.std.vector.vectorBitwiseHook!(doir.core.std.vector.VectorBitwiseOp.and_)),
	Entry("vector.bitwise_or", &doir.core.std.vector.vectorBitwiseHook!(doir.core.std.vector.VectorBitwiseOp.or_)),
	Entry("vector.bitwise_xor", &doir.core.std.vector.vectorBitwiseHook!(doir.core.std.vector.VectorBitwiseOp.xor_)),
	Entry("vector.select_bits", &doir.core.std.vector.vectorSelectBitsHook),
	Entry("vector.add", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.add)),
	Entry("vector.subtract", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.subtract)),
	Entry("vector.multiply", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.multiply)),
	Entry("vector.divide", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.divide)),
	Entry("vector.fused_multiply_add", &doir.core.std.vector.vectorFusedMultiplyAddHook),
	Entry("vector.square_root", &doir.core.std.vector.vectorSquareRootHook),
	Entry("vector.maximum", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.maximum)),
	Entry("vector.minimum", &doir.core.std.vector.vectorBinaryHook!(doir.core.std.vector.VectorBinaryOp.minimum)),
	Entry("vector.shift_left", &doir.core.std.vector.vectorShiftHook!false),
	Entry("vector.shift_right", &doir.core.std.vector.vectorShiftHook!true),
	Entry("vector.is_equal", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.equal)),
	Entry("vector.is_not_equal", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.notEqual)),
	Entry("vector.is_less", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.less)),
	Entry("vector.is_greater", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.greater)),
	Entry("vector.is_less_equal", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.lessEqual)),
	Entry("vector.is_greater_equal", &doir.core.std.vector.vectorCompareHook!(doir.core.std.vector.VectorCompareOp.greaterEqual)),
	Entry("vector.add_would_overflow", &doir.core.std.vector.vectorOverflowHook!(doir.core.std.vector.VectorOverflowOp.add)),
	Entry("vector.subtract_would_overflow", &doir.core.std.vector.vectorOverflowHook!(doir.core.std.vector.VectorOverflowOp.subtract)),
	Entry("vector.multiply_would_overflow", &doir.core.std.vector.vectorOverflowHook!(doir.core.std.vector.VectorOverflowOp.multiply)),
	Entry("vector.shift_left_would_overflow", &doir.core.std.vector.vectorOverflowHook!(doir.core.std.vector.VectorOverflowOp.shiftLeft)),
	Entry("vector.convert_lanes", &doir.core.std.vector.vectorConvertLanesHook),
	Entry("vector.promote_lanes", &doir.core.std.vector.vectorPromoteLanesHook),
	Entry("vector.pack_lanes", &doir.core.std.vector.vectorPackLanesHook),
	Entry("reinterpret_bits", &doir.core.host_reflection.reinterpretBitsHook),
	Entry("copy", &doir.core.host_reflection.copyHook),
	Entry("extract_field", &doir.core.attributes.compilerFieldOfHook),
	Entry("insert_field", &doir.core.attributes.stdInsertFieldHook),
	Entry("extract_element", &doir.core.attributes.stdExtractElementHook),
	Entry("insert_element", &doir.core.attributes.stdInsertElementHook),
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
	Entry("integer.maximum", &primitiveHook!(doir.core.primitives.Operation.max, Family.integer)),
	Entry("float.maximum", &primitiveHook!(doir.core.primitives.Operation.max, Family.float_)),
	Entry("integer.minimum", &primitiveHook!(doir.core.primitives.Operation.min, Family.integer)),
	Entry("float.minimum", &primitiveHook!(doir.core.primitives.Operation.min, Family.float_)),
	Entry("integer.is_negative", &primitiveHook!(doir.core.primitives.Operation.isNegative, Family.integer)),
	Entry("float.is_negative", &primitiveHook!(doir.core.primitives.Operation.isNegative, Family.float_)),
	Entry("integer.is_positive", &primitiveHook!(doir.core.primitives.Operation.isPositive, Family.integer)),
	Entry("float.is_positive", &primitiveHook!(doir.core.primitives.Operation.isPositive, Family.float_)),
	Entry("integer.leading_zeros", &bitOpHook!(doir.core.primitives.BitOp.leadingZeros, 1)),
	Entry("integer.trailing_zeros", &bitOpHook!(doir.core.primitives.BitOp.trailingZeros, 1)),
	Entry("integer.count_ones", &bitOpHook!(doir.core.primitives.BitOp.countOnes, 1)),
	Entry("integer.byte_swap", &bitOpHook!(doir.core.primitives.BitOp.byteSwap, 1)),
	Entry("integer.rotate_left", &bitOpHook!(doir.core.primitives.BitOp.rotateLeft, 2)),
	Entry("integer.rotate_right", &bitOpHook!(doir.core.primitives.BitOp.rotateRight, 2)),
	Entry("integer.multiply_high", &bitOpHook!(doir.core.primitives.BitOp.multiplyHigh, 2)),
	Entry("integer.add_with_carry", &doir.core.host_memory.carryBorrowHook!false),
	Entry("integer.subtract_with_borrow", &doir.core.host_memory.carryBorrowHook!true),
	Entry("integer.bitwise_xor", &primitiveHook!(doir.core.primitives.Operation.bitwiseXor, Family.integer)),
	Entry("integer.bitwise_or", &primitiveHook!(doir.core.primitives.Operation.bitwiseOr, Family.integer)),
	Entry("integer.bitwise_and", &primitiveHook!(doir.core.primitives.Operation.bitwiseAnd, Family.integer)),
	Entry("integer.bitwise_not", &primitiveHook!(doir.core.primitives.Operation.bitwiseNot, Family.integer)),
	Entry("integer.shift_left", &primitiveHook!(doir.core.primitives.Operation.shiftLeft, Family.integer)),
	Entry("integer.shift_right", &primitiveHook!(doir.core.primitives.Operation.shiftRight, Family.integer)),
	Entry("float.fused_multiply_add", &floatExtraHook!(doir.core.primitives.FloatExtraOp.fma, 3)),
	Entry("float.abs", &floatExtraHook!(doir.core.primitives.FloatExtraOp.abs, 1)),
	Entry("float.copysign", &floatExtraHook!(doir.core.primitives.FloatExtraOp.copysign, 2)),
	Entry("float.floor", &floatExtraHook!(doir.core.primitives.FloatExtraOp.floor, 1)),
	Entry("float.ceil", &floatExtraHook!(doir.core.primitives.FloatExtraOp.ceil, 1)),
	Entry("float.trunc", &floatExtraHook!(doir.core.primitives.FloatExtraOp.trunc, 1)),
	Entry("float.round", &floatExtraHook!(doir.core.primitives.FloatExtraOp.round, 1)),
	Entry("memory.copy", &doir.core.host_memory.memoryCopyMoveHook!false),
	Entry("memory.move", &doir.core.host_memory.memoryCopyMoveHook!true),
	Entry("memory.set", &doir.core.host_memory.memorySetHook),
	Entry("memory.compare", &doir.core.host_memory.memoryCompareHook),
	Entry("unreachable", &unreachableHook),
	Entry("assume", &assumeHook),
	Entry("expect", &expectHook),
	Entry("prefetch", &prefetchHook),
	Entry("square_root", &doir.core.host_reflection.squareRootHook),
	Entry("bitwise_xor", &primitiveHook!(doir.core.primitives.Operation.bitwiseXor, Family.integer)),
	Entry("bitwise_or", &primitiveHook!(doir.core.primitives.Operation.bitwiseOr, Family.integer)),
	Entry("bitwise_and", &primitiveHook!(doir.core.primitives.Operation.bitwiseAnd, Family.integer)),
	Entry("bitwise_not", &primitiveHook!(doir.core.primitives.Operation.bitwiseNot, Family.integer)),
	Entry("shift_left", &primitiveHook!(doir.core.primitives.Operation.shiftLeft, Family.integer)),
	Entry("shift_right", &primitiveHook!(doir.core.primitives.Operation.shiftRight, Family.integer)),
	Entry("logical_not", &primitiveHook!(doir.core.primitives.Operation.logicalNot, Family.integer)),
	Entry("logical_and", &primitiveHook!(doir.core.primitives.Operation.logicalAnd, Family.integer)),
	Entry("logical_or", &primitiveHook!(doir.core.primitives.Operation.logicalOr, Family.integer)),
	Entry("is_infinite", &doir.core.host_reflection.isInfiniteHook),
	Entry("is_not_a_number", &doir.core.host_reflection.isNotANumberHook),
];

/// The table `doir.core.folding` calls through.
static immutable HostServices table = HostServices(doir.core.host_names.hostRevision, entries);

/// Level-0 core compiler builtins implemented directly in `doir.core` (`compiler.attributes.*`, `compiler.builder.*`, `compiler.field_of`, `compiler.retype_string`, `compiler.handle_equal`, `AT-Core`, `IR-Build`).
static immutable Entry[] compilerEntries = [
	Entry("entity_of", &doir.core.attributes.compilerEntityOfHook),
	Entry("from_entity", &doir.core.attributes.compilerFromEntityHook),
	Entry("field_of", &doir.core.attributes.compilerFieldOfHook),
	Entry("retype_string", &doir.core.attributes.compilerRetypeStringHook),
	Entry("handle_equal", &doir.core.attributes.compilerHandleEqualHook),
	Entry("attributes.id_of_type", &doir.core.attributes.compilerAttributesIdOfTypeHook),
	Entry("attributes.id_of_name", &doir.core.attributes.compilerAttributesIdOfNameHook),
	Entry("attributes.set_attribute_id", &doir.core.attributes.compilerAttributesSetAttributeIdHook),
	Entry("attributes.set_inheritable", &doir.core.attributes.compilerAttributesSetInheritableHook),
	Entry("attributes.has", &doir.core.attributes.compilerAttributesHasHook),
	Entry("attributes.has_effective", &doir.core.attributes.compilerAttributesHasEffectiveHook),
	Entry("attributes.mark", &doir.core.attributes.compilerAttributesMarkHook),
	Entry("attributes.set", &doir.core.attributes.compilerAttributesSetHook),
	Entry("attributes.get", &doir.core.attributes.compilerAttributesGetHook),
	Entry("attributes.get_effective", &doir.core.attributes.compilerAttributesGetEffectiveHook),
	Entry("attributes.query_count", &doir.core.attributes.compilerAttributesQueryCountHook),
	Entry("attributes.query_at", &doir.core.attributes.compilerAttributesQueryAtHook),
	Entry("attributes.active_target", &doir.core.attributes.compilerAttributesActiveTargetHook),
	Entry("builder.create_block", &doir.core.ir_builder.builderCreateBlockHook),
	Entry("builder.create_namespace", &doir.core.ir_builder.builderCreateNamespaceHook),
	Entry("builder.create_type", &doir.core.ir_builder.builderCreateTypeHook),
	Entry("builder.create_function_type", &doir.core.ir_builder.builderCreateFunctionTypeHook),
	Entry("builder.create_parameter", &doir.core.ir_builder.builderCreateParameterHook),
	Entry("builder.create_function", &doir.core.ir_builder.builderCreateFunctionHook),
	Entry("builder.create_valueless", &doir.core.ir_builder.builderCreateValuelessHook),
	Entry("builder.create_alias", &doir.core.ir_builder.builderCreateAliasHook),
	Entry("builder.create_integer_constant", &doir.core.ir_builder.builderCreateIntegerConstantHook),
	Entry("builder.create_float_constant", &doir.core.ir_builder.builderCreateFloatConstantHook),
	Entry("builder.create_byte_constant", &doir.core.ir_builder.builderCreateByteConstantHook),
	Entry("builder.create_call", &doir.core.ir_builder.builderCreateCallHook),
	Entry("builder.append_argument", &doir.core.ir_builder.builderAppendArgumentHook),
	Entry("builder.statement_at", &doir.core.ir_builder.builderStatementAtHook),
	Entry("builder.argument_at", &doir.core.ir_builder.builderArgumentAtHook),
	Entry("builder.parameter_at", &doir.core.ir_builder.builderParameterAtHook),
	Entry("builder.clone_block", &doir.core.ir_builder.builderCloneBlockHook),
	Entry("builder.replace_callee", &doir.core.ir_builder.builderReplaceCalleeHook),
	Entry("builder.replace_argument", &doir.core.ir_builder.builderReplaceArgumentHook),
	Entry("builder.replace_uses", &doir.core.ir_builder.builderReplaceUsesHook),
	Entry("builder.move_statement", &doir.core.ir_builder.builderMoveStatementHook),
	Entry("builder.remove_statement", &doir.core.ir_builder.builderRemoveStatementHook),
	Entry("builder.apply_flag", &doir.core.ir_builder.builderApplyFlagHook),
	Entry("builder.set_source_location", &doir.core.ir_builder.builderSetSourceLocationHook),
	Entry("builder.add_extra_successor", &doir.core.ir_builder.builderAddExtraSuccessorHook),
	Entry("builder.extra_successor_at", &doir.core.ir_builder.builderExtraSuccessorAtHook),
	Entry("builder.use_count", &doir.core.ir_builder.builderUseCountHook),
	Entry("builder.use_at", &doir.core.ir_builder.builderUseAtHook),
	Entry("builder.report_diagnostic", &doir.core.ir_builder.builderReportDiagnosticHook),
	Entry("builder.verify", &doir.core.ir_builder.builderVerifyHook),
	Entry("builder.syntax_child_at", &doir.core.ir_builder.builderSyntaxChildAtHook),
	Entry("builder.syntax_text", &doir.core.ir_builder.builderSyntaxTextHook),
	Entry("builder.string_equal", &doir.core.ir_builder.builderStringEqualHook),
	Entry("builder.string_concat", &doir.core.ir_builder.builderStringConcatHook),
	Entry("builder.string_from_u64", &doir.core.ir_builder.builderStringFromU64Hook),
	Entry("builder.string_length", &doir.core.ir_builder.builderStringLengthHook),
	Entry("builder.string_byte_at", &doir.core.ir_builder.builderStringByteAtHook),
	Entry("builder.create_lookup_call", &doir.core.ir_builder.builderCreateLookupCallHook),
	Entry("builder.append_lookup_argument", &doir.core.ir_builder.builderAppendLookupArgumentHook),
	Entry("builder.create_lookup_reference", &doir.core.ir_builder.builderCreateLookupReferenceHook),
	Entry("builder.create_lookup_literal", &doir.core.ir_builder.builderCreateLookupLiteralHook),
	Entry("builder.create_lookup_block", &doir.core.ir_builder.builderCreateLookupBlockHook),
	Entry("builder.create_lookup_valueless", &doir.core.ir_builder.builderCreateLookupValuelessHook),
	Entry("builder.create_lookup_function_type", &doir.core.ir_builder.builderCreateLookupFunctionTypeHook),
	Entry("builder.create_lookup_parameter", &doir.core.ir_builder.builderCreateLookupParameterHook),
	Entry("builder.set_type_entity", &doir.core.ir_builder.builderSetTypeEntityHook),
	Entry("builder.set_source_span", &doir.core.ir_builder.builderSetSourceSpanHook),
	Entry("builder.parse_peg_cst", &doir.core.ir_builder.builderParsePegCstHook),
	Entry("builder.clear_arguments", &doir.core.ir_builder.builderClearArgumentsHook),
	Entry("builder.clear_parameters", &doir.core.ir_builder.builderClearParametersHook),
	Entry("builder.append_parameter", &doir.core.ir_builder.builderAppendParameterHook),
	Entry("builder.set_return_type", &doir.core.ir_builder.builderSetReturnTypeHook),
	Entry("builder.create_entity_constant", &doir.core.ir_builder.builderCreateEntityConstantHook),
	Entry("builder.set_lowered_from", &doir.core.ir_builder.builderSetLoweredFromHook),
	Entry("builder.array_type", &doir.core.ir_builder.builderArrayTypeHook),
];

/// Looks up a Level-0 core compiler builtin hook by its path below `compiler` (such as `"attributes.get"` or `"builder.create_call"`), or returns null if `path` is not a core Level-0 hook.
///
/// Params:
///   path = Path relative to the `compiler` namespace.
///
/// Returns: The hook implementation, or null.
///
/// Examples:
/// ---
/// assert(findCompilerBuiltin("attributes.get") !is null);
/// assert(findCompilerBuiltin("builder.create_call") !is null);
/// assert(findCompilerBuiltin("missing_builtin") is null);
/// ---
Hook findCompilerBuiltin(const(char)[] path) {
	if (path.length == 0) return null;
	foreach (ref entry; compilerEntries)
		if (entry.name == path) return entry.hook;
	return null;
}


@system unittest { // every entry is named in reference/host.doir, once (H-Services)
	foreach (i, ref entry; entries) {
		bool listed = false;
		foreach (name; doir.core.host_names.hookNames) listed |= name == entry.name;
		assert(listed, "an entry reference/host.doir does not list");
		foreach (ref other; entries[0 .. i]) assert(other.name != entry.name, "an entry named twice");
	}
}

@system unittest { // load_library, load_from_library, set_symbol_name, static.allocate, and static.allocate_read_only validate metadata and handle refusal
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable libPathA = doir.core.strings.intern(strings, "libc.so.6");
	immutable libPathB = doir.core.strings.intern(strings, "libm.so.6");
	immutable symName = doir.core.strings.intern(strings, "write");
	immutable hello = doir.core.strings.intern(strings, "hello");
	immutable site = ecrs.context.addEntity(store);

	// load_library memoizes by path list.
	immutable doir.core.components.semantics.Comptime[1] pathAArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], libPathA.value, doir.core.components.semantics.ComptimeKind.bytes)];
	immutable doir.core.components.semantics.Comptime[1] pathBArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], libPathB.value, doir.core.components.semantics.ComptimeKind.bytes)];
	doir.core.components.semantics.Comptime libA1, libA2, libB;
	assert(loadLibrary(evaluation, site, pathAArg[], libA1) == HookResult.done, "loads libc");
	assert(loadLibrary(evaluation, site, pathAArg[], libA2) == HookResult.done, "memoizes libc");
	assert(libA1.entity == libA2.entity, "identical path list returns same library entity");
	assert(loadLibrary(evaluation, site, pathBArg[], libB) == HookResult.done, "loads libm");
	assert(libA1.entity != libB.entity, "different path list returns distinct library entity");

	// Prototype vs function with body vs conflicting library.
	immutable fnType = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, fnType, doir.core.components.ast.TypeDefinition.init), "marks function type definition");
	assert(ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(store, fnType, doir.core.components.ast.FunctionInputs.init), "marks function inputs");
	assert(ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(store, fnType, doir.core.components.ast.FunctionReturn([ecrs.registry.invalidEntity])), "marks function return");
	immutable proto = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, proto, doir.core.components.ast.TypeOf([fnType])), "types prototype");
	immutable definedFn = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, definedFn, doir.core.components.ast.TypeOf([fnType])), "types defined function");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, definedFn, doir.core.components.ast.Block.init), "gives function a body");

	immutable doir.core.components.semantics.Comptime[2] bindA = [libA1, doir.core.components.semantics.Comptime([proto], 0, doir.core.components.semantics.ComptimeKind.entity)];
	immutable doir.core.components.semantics.Comptime[2] bindB = [libB, doir.core.components.semantics.Comptime([proto], 0, doir.core.components.semantics.ComptimeKind.entity)];
	immutable doir.core.components.semantics.Comptime[2] bindBody = [libA1, doir.core.components.semantics.Comptime([definedFn], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime bound;
	assert(loadFromLibrary(evaluation, site, bindA[], bound) == HookResult.done, "binds prototype to libc");
	assert(loadFromLibrary(evaluation, site, bindA[], bound) == HookResult.done, "idempotent repeat bind succeeds");
	assert(loadFromLibrary(evaluation, site, bindB[], bound) == HookResult.failed, "conflicting second library rejected");
	assert(loadFromLibrary(evaluation, site, bindBody[], bound) == HookResult.failed, "function with body rejected");

	// set_symbol_name accepts functions and rejects scalar values.
	immutable doir.core.components.semantics.Comptime[2] renameOk = [doir.core.components.semantics.Comptime([proto], 0, doir.core.components.semantics.ComptimeKind.entity), doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], symName.value, doir.core.components.semantics.ComptimeKind.bytes)];
	immutable doir.core.components.semantics.Comptime[2] renameScalar = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 42, doir.core.components.semantics.ComptimeKind.integer), renameOk[1]];
	assert(setSymbolName(evaluation, site, renameOk[], bound) == HookResult.done, "renames prototype symbol");
	assert(ecrs.context.getComponent!(doir.core.components.types.SymbolName)(store, proto).value == symName, "SymbolName recorded");
	assert(setSymbolName(evaluation, site, renameScalar[], bound) == HookResult.failed, "M-SymbolName rejects scalar value");

	// static.allocate and static.allocate_read_only create StaticSlot entities.
	immutable u64Type = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type, doir.core.components.ast.TypeDefinition(64, 64, 0)), "defines u64");
	immutable callA = ecrs.context.addEntity(store);
	immutable callB = ecrs.context.addEntity(store);
	immutable doir.core.components.semantics.Comptime[1] allocArg = [doir.core.components.semantics.Comptime([u64Type], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime zeroSlot, roStrSlot;
	assert(staticAllocate(evaluation, site, callA, allocArg[], zeroSlot) == HookResult.done, "allocates zero static slot");
	assert(zeroSlot.kind == doir.core.components.semantics.ComptimeKind.staticPointer, "returns staticPointer");
	assert(ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, zeroSlot.entity).sizeBytes == 8, "slot size is 8 bytes");
	immutable doir.core.components.semantics.Comptime[1] roArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], hello.value, doir.core.components.semantics.ComptimeKind.bytes)];
	assert(staticAllocateReadOnly(evaluation, site, callB, roArg[], roStrSlot) == HookResult.done, "allocates read-only string slot");
	const roSlot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, roStrSlot.entity);
	assert(roSlot.role == doir.core.components.types.StaticRole.readOnly, "slot role is readOnly");
	assert(roSlot.sizeBytes == 6, "includes terminating zero byte");
	assert(roSlot.bytes[5] == 0, "null-terminated");
	immutable callC = ecrs.context.addEntity(store);
	doir.core.components.semantics.Comptime tlsSlot, tlsSlotAgain;
	assert(staticAllocateThreadLocal(evaluation, site, callC, allocArg[], tlsSlot) == HookResult.done, "allocates TLS static slot");
	assert(tlsSlot.kind == doir.core.components.semantics.ComptimeKind.staticPointer, "TLS returns staticPointer");
	assert(ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, tlsSlot.entity).role == doir.core.components.types.StaticRole.threadLocal, "TLS slot role is threadLocal");
	assert(staticAllocateThreadLocal(evaluation, site, callC, allocArg[], tlsSlotAgain) == HookResult.done, "memoizes TLS static slot per call and type");
	assert(tlsSlotAgain.entity == tlsSlot.entity, "memoized TLS slot reuses entity");

	// Allocation refusal fails cleanly without leaking.
	immutable newPath = doir.core.strings.intern(strings, "librefuse.so");
	immutable doir.core.components.semantics.Comptime[1] refuseArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], newPath.value, doir.core.components.semantics.ComptimeKind.bytes)];
	auto previous = fp.testing.limitAllocations(0);
	assert(loadLibrary(evaluation, site, refuseArg[], bound) == HookResult.failed, "refused loadLibrary returns failed");
	fp.testing.restoreAllocator(previous);
	assert(evaluation.refused, "evaluation.refused set");
	evaluation.refused = false;
}

@system unittest { // Phase 10 HostServices hooks: reflection, numeric limits, attributes, packs, source locations, diagnostics, and comptime memory
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	// Verify every slimmed HostServices entry is registered in `table` at `hostRevision`, and Level-0 `attributes.*`/`builder.*` hooks in `compilerEntries`.
	static immutable string[] required = [
		"this_file", "is_comptime_evaluation", "numbers.integer_available", "numbers.float_available", "numbers.bfloat_available", "variadic.available",
		"square_root", "is_infinite", "is_not_a_number", "would_overflow.truncate", "reinterpret_bits", "copy",
		"meta.call_being_inlined", "meta.types.converts_implicitly",
		"meta.source_location.start_line", "meta.source_location.start_column",
		"meta.source_location.end_line", "meta.source_location.end_column",
		"diagnostics.info", "diagnostics.warning", "diagnostics.error",
		"packs.count", "packs.type_of", "packs.get",
		"os.heap.allocate", "os.heap.reallocate", "os.heap.free",
		"stack.load", "stack.store", "stack.push", "stack.restore", "stack.allocate", "stack.top",
		"pointers.load", "pointers.store", "pointers.offset", "pointers.element_pointer",
		"pointers.difference", "pointers.is_null", "pointers.null", "pointers.load_field", "pointers.store_field",
	];
	foreach (name; required)
		assert(find(table, name, doir.core.host_names.hostRevision) !is null, "HostServices entry registered");
	static immutable string[] requiredCompiler = [
		"field_of", "retype_string", "handle_equal",
		"attributes.id_of_type", "attributes.id_of_name", "attributes.set_attribute_id", "attributes.set_inheritable",
		"attributes.has", "attributes.has_effective", "attributes.mark", "attributes.set", "attributes.get", "attributes.get_effective",
		"attributes.query_count", "attributes.query_at", "attributes.active_target",
		"builder.create_call", "builder.apply_flag", "builder.add_extra_successor",
	];
	foreach (name; requiredCompiler)
		assert(findCompilerBuiltin(name) !is null, "Level-0 compiler builtin registered");

	immutable siteA = ecrs.context.addEntity(store);
	immutable siteB = ecrs.context.addEntity(store);
	immutable posA = doir.core.positions.between(positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	immutable posB = doir.core.positions.between(positions, posA, doir.core.positions.end, doir.core.positions.end);
	cast(void) ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, siteA, doir.core.components.source.LexicalPosition(posA));
	cast(void) ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, siteB, doir.core.components.source.LexicalPosition(posB));

	// Numeric stage and availability hooks.
	doir.core.components.semantics.Comptime output;
	assert(find(table, "is_comptime_evaluation", doir.core.host_names.hostRevision)(&evaluation, siteA, siteA, siteA, null, 0, &output) == HookResult.done, "is_comptime_evaluation succeeds");
	assert(output.bits == 1, "is_comptime_evaluation returns 1 when folding");

	// Attribute id pinning, uniqueness, and C-Order lexical visibility via Level-0 `compiler.attributes.*`.
	immutable markerA = ecrs.context.addEntity(store);
	immutable markerB = ecrs.context.addEntity(store);
	immutable target = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, markerA, doir.core.components.ast.TypeDefinition(0, 8, 0));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, markerB, doir.core.components.ast.TypeDefinition(0, 8, 0));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.Block)(store, markerA, doir.core.components.ast.Block.init);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.Block)(store, markerB, doir.core.components.ast.Block.init);
	immutable doir.core.components.semantics.Comptime[2] pinOne = [
		doir.core.components.semantics.Comptime([markerA], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 64, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(findCompilerBuiltin("attributes.set_attribute_id")(&evaluation, siteA, siteA, siteA, pinOne.ptr, 2, &output) == HookResult.done, "pinning attribute id 64 succeeds");
	immutable doir.core.components.semantics.Comptime[2] pinConflict = [
		doir.core.components.semantics.Comptime([markerB], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 64, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(findCompilerBuiltin("attributes.set_attribute_id")(&evaluation, siteA, siteA, siteA, pinConflict.ptr, 2, &output) == HookResult.failed, "AT-Id rejects duplicate id 64");
	immutable doir.core.components.semantics.Comptime[2] markArgs = [
		doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 64, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(findCompilerBuiltin("attributes.mark")(&evaluation, siteB, siteB, siteB, markArgs.ptr, 2, &output) == HookResult.done, "attributes.mark at siteB succeeds");
	immutable doir.core.components.semantics.Comptime[2] hasArgs = [
		doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 64, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(findCompilerBuiltin("attributes.has")(&evaluation, siteA, siteA, siteA, hasArgs.ptr, 2, &output) == HookResult.done, "attributes.has at earlier siteA succeeds");
	assert(output.bits == 0, "C-Order hides attribute added at later siteB when read at siteA");
	assert(findCompilerBuiltin("attributes.has")(&evaluation, siteB, siteB, siteB, hasArgs.ptr, 2, &output) == HookResult.done, "attributes.has at siteB succeeds");
	assert(output.bits == 1, "C-Order sees attribute at siteB");

	// Comptime heap + checked load/store hooks through HostServices.
	immutable u64Type = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type, doir.core.components.ast.TypeDefinition(64, 64, 0));
	immutable loadSite = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, loadSite, doir.core.components.ast.TypeOf([u64Type]));
	immutable doir.core.components.semantics.Comptime[2] allocArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 16, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 8, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime ptrVal;
	assert(find(table, "os.heap.allocate", doir.core.host_names.hostRevision)(&evaluation, siteA, siteA, siteA, allocArgs.ptr, 2, &ptrVal) == HookResult.done, "os.heap.allocate succeeds");
	immutable doir.core.components.semantics.Comptime[2] storeArgs = [
		ptrVal,
		doir.core.components.semantics.Comptime([u64Type], 0x1234_5678_9ABC_DEF0UL, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(find(table, "pointers.store", doir.core.host_names.hostRevision)(&evaluation, siteA, siteA, siteA, storeArgs.ptr, 2, &output) == HookResult.done, "pointers.store succeeds");
	assert(find(table, "pointers.load", doir.core.host_names.hostRevision)(&evaluation, siteA, loadSite, siteA, &ptrVal, 1, &output) == HookResult.done, "pointers.load succeeds");
	assert(output.bits == 0x1234_5678_9ABC_DEF0UL, "pointers.load reads stored bits");
	assert(find(table, "os.heap.free", doir.core.host_names.hostRevision)(&evaluation, siteA, siteA, siteA, &ptrVal, 1, &output) == HookResult.done, "os.heap.free succeeds");
	assert(find(table, "pointers.load", doir.core.host_names.hostRevision)(&evaluation, siteA, loadSite, siteA, &ptrVal, 1, &output) == HookResult.failed, "pointers.load catches use-after-free");

	// Extern data declarations accept load_from_library, set_symbol_name, and meta.static.thread_local.
	immutable extRoot = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.Block)(store, extRoot, doir.core.components.ast.Block.init);
	immutable ptrType = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, ptrType, doir.core.components.ast.TypeDefinition(64, 64));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(store, ptrType, doir.core.components.types.PointerInformation([u64Type], 0, doir.core.components.types.PointerKind.pointer));
	immutable extGlobal = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, extGlobal, doir.core.components.ast.Parent([extRoot]));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.Flags)(store, extGlobal, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Valueless));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, extGlobal, doir.core.components.ast.TypeOf([ptrType]));
	immutable libcPath = doir.core.strings.intern(strings, "libc.so.6");
	immutable libEntity = ecrs.context.addEntity(store);
	doir.core.components.types.Library libComp;
	assert(fp.dynarray.pushBack(libComp.paths, libcPath), "adds libc path");
	assert(ecrs.context.setComponent!(doir.core.components.types.Library)(store, libEntity, libComp), "creates library");
	immutable doir.core.components.semantics.Comptime[2] bindGlobal = [
		doir.core.components.semantics.Comptime([libEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([extGlobal], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	assert(loadFromLibrary(evaluation, siteA, bindGlobal[], output) == HookResult.done, "load_from_library binds extern global pointer");
	assert(ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(store, extGlobal), "ImportedFrom recorded on extern global");
	immutable stdoutSym = doir.core.strings.intern(strings, "stdout");
	immutable doir.core.components.semantics.Comptime[2] renameGlobal = [
		doir.core.components.semantics.Comptime([extGlobal], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], stdoutSym.value, doir.core.components.semantics.ComptimeKind.bytes),
	];
	assert(setSymbolName(evaluation, siteA, renameGlobal[], output) == HookResult.done, "set_symbol_name accepts extern global");
	assert(ecrs.context.getComponent!(doir.core.components.types.SymbolName)(store, extGlobal).value == stdoutSym, "SymbolName stored on extern global");
	immutable doir.core.components.semantics.Comptime[1] tlsArg = [
		doir.core.components.semantics.Comptime([extGlobal], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	assert(find(table, "meta.static.thread_local", doir.core.host_names.hostRevision)(&evaluation, siteA, siteA, siteA, tlsArg.ptr, 1, &output) == HookResult.done, "meta.static.thread_local succeeds");
	assert((doir.core.types.flagsAt(evaluation, extGlobal, doir.core.positions.end) & doir.core.components.ast.Flags.ThreadLocal) != 0, "Flags.ThreadLocal set via HostServices");
}

@system unittest { // staticAllocateReadOnly aggregates + dedup by relocations and staticFreezeReadOnly (`MEM-Static`, `H-Det`)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.targetPointerBits = 64;

	immutable site = ecrs.context.addEntity(store);
	immutable u64Type = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type, doir.core.components.ast.TypeDefinition(64, 64));
	immutable ptrType = ecrs.context.addEntity(store);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, ptrType, doir.core.components.ast.TypeDefinition(64, 64));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(store, ptrType, doir.core.components.types.PointerInformation([u64Type], 0, doir.core.components.types.PointerKind.pointer));

	// Allocate two distinct target slots and freeze a mutable pointer slot targeting slotA.
	doir.core.components.semantics.Comptime slotA, slotB, holder, frozen;
	immutable doir.core.components.semantics.Comptime[1] u64Arg = [doir.core.components.semantics.Comptime([u64Type], 0, doir.core.components.semantics.ComptimeKind.entity)];
	immutable doir.core.components.semantics.Comptime[1] ptrArg = [doir.core.components.semantics.Comptime([ptrType], 0, doir.core.components.semantics.ComptimeKind.entity)];
	assert(staticAllocate(evaluation, site, ecrs.context.addEntity(store), u64Arg[], slotA) == HookResult.done, "allocates slotA");
	assert(staticAllocate(evaluation, site, ecrs.context.addEntity(store), u64Arg[], slotB) == HookResult.done, "allocates slotB");
	assert(staticAllocate(evaluation, site, ecrs.context.addEntity(store), ptrArg[], holder) == HookResult.done, "allocates holder");

	doir.core.components.semantics.Comptime ignored;
	immutable doir.core.components.semantics.Comptime[2] storeArgs = [holder, slotA];
	assert(find(table, "pointers.store", doir.core.host_names.hostRevision)(&evaluation, site, site, site, storeArgs.ptr, 2, &ignored) == HookResult.done, "stores slotA into holder");
	immutable doir.core.components.semantics.Comptime[1] freezeArgs = [holder];
	assert(staticFreezeReadOnly(evaluation, site, freezeArgs[], frozen) == HookResult.done, "freezes holder read-only");
	const frozenSlot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(store, holder.entity);
	assert(frozenSlot.role == doir.core.components.types.StaticRole.readOnly, "frozen slot switches to readOnly");
	assert(fp.dynarray.size(frozenSlot.relocations) == 1, "frozen slot captures relocation");
	assert(frozenSlot.relocations[0].target == slotA.entity, "frozen relocation targets slotA");
	foreach (byteVal; fp.dynarray.slice(frozenSlot.bytes))
		assert(byteVal == 0, "relocated span is zeroed for H-Det");
	assert(find(table, "pointers.store", doir.core.host_names.hostRevision)(&evaluation, site, site, site, storeArgs.ptr, 2, &ignored) == HookResult.failed, "write after freeze fails");

	// Read-only pointer slots at the same call site deduplicate only when relocations also match.
	doir.core.components.semantics.Comptime roA, roA2, roB;
	immutable doir.core.components.semantics.Comptime[1] refA = [slotA];
	immutable doir.core.components.semantics.Comptime[1] refB = [slotB];
	immutable roCall = ecrs.context.addEntity(store);
	assert(staticAllocateReadOnly(evaluation, site, roCall, refA[], roA) == HookResult.done, "allocates roA");
	assert(staticAllocateReadOnly(evaluation, site, roCall, refA[], roA2) == HookResult.done, "dedups roA2");
	assert(staticAllocateReadOnly(evaluation, site, roCall, refB[], roB) == HookResult.done, "allocates roB");
	assert(roA.entity == roA2.entity, "identical relocatable pointer slots deduplicate");
	assert(roA.entity != roB.entity, "distinct relocation targets do not deduplicate");

	// Freezing a TLS slot fails with MEM-TLS.
	doir.core.components.semantics.Comptime tlsSlot;
	assert(staticAllocateThreadLocal(evaluation, site, ecrs.context.addEntity(store), u64Arg[], tlsSlot) == HookResult.done, "allocates TLS slot");
	immutable doir.core.components.semantics.Comptime[1] freezeTls = [tlsSlot];
	assert(staticFreezeReadOnly(evaluation, site, freezeTls[], frozen) == HookResult.failed, "freezing TLS slot fails");
}

@system unittest { // std.this_file climbs Parent and LoweredFrom to return the enclosing file's root scope entity
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable fileRoot = ecrs.context.addEntity(store);
	immutable innerNs = ecrs.context.addEntity(store);
	immutable innerCall = ecrs.context.addEntity(store);
	immutable loweredCall = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, innerNs) = doir.core.components.ast.Parent([fileRoot]);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, innerCall) = doir.core.components.ast.Parent([innerNs]);
	*ecrs.context.addComponent!(doir.core.components.lowering.LoweredFrom)(store, loweredCall) = doir.core.components.lowering.LoweredFrom([innerCall]);

	auto hook = find(table, "this_file", doir.core.host_names.hostRevision);
	assert(hook !is null, "this_file hook registered");
	doir.core.components.semantics.Comptime directOut, nestedOut, loweredOut;
	assert(hook(&evaluation, fileRoot, fileRoot, fileRoot, null, 0, &directOut) == HookResult.done, "this_file succeeds at root");
	assert(directOut.kind == doir.core.components.semantics.ComptimeKind.entity, "this_file returns an entity value");
	assert(directOut.entity == fileRoot, "this_file at root returns fileRoot");
	assert(hook(&evaluation, innerCall, innerCall, innerCall, null, 0, &nestedOut) == HookResult.done, "this_file succeeds inside nested namespace");
	assert(nestedOut.entity == fileRoot, "this_file inside nested namespace climbs to fileRoot");
	assert(hook(&evaluation, loweredCall, loweredCall, loweredCall, null, 0, &loweredOut) == HookResult.done, "this_file succeeds on detached lowered statement");
	assert(loweredOut.entity == fileRoot, "this_file follows LoweredFrom then climbs to fileRoot");
	assert(hook(&evaluation, innerCall, innerCall, innerCall, &directOut, 1, &nestedOut) == HookResult.pending, "this_file rejects unexpected arguments");
}

@system unittest { // meta.types.distinct_copy clones aggregate fields with a fresh discriminator (M-Distinct)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable u64Type = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type) = doir.core.components.ast.TypeDefinition(64, 64, 0);
	*ecrs.context.addComponent!(doir.core.components.ast.Flags)(store, u64Type) = doir.core.components.ast.Flags(doir.core.components.ast.Flags.Integer);
	immutable agg = ecrs.context.addEntity(store);
	immutable fieldA = ecrs.context.addEntity(store);
	immutable fieldB = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, agg) = doir.core.components.ast.TypeDefinition(0, 0, 0);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fieldA) = doir.core.components.ast.Parent([agg]);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fieldB) = doir.core.components.ast.Parent([agg]);
	*ecrs.context.addComponent!(doir.core.components.ast.Flags)(store, fieldA) = doir.core.components.ast.Flags(doir.core.components.ast.Flags.Valueless);
	*ecrs.context.addComponent!(doir.core.components.ast.Flags)(store, fieldB) = doir.core.components.ast.Flags(doir.core.components.ast.Flags.Valueless);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeOf)(store, fieldA) = doir.core.components.ast.TypeOf([u64Type]);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeOf)(store, fieldB) = doir.core.components.ast.TypeOf([u64Type]);
	auto blk = ecrs.context.addComponent!(doir.core.components.ast.Block)(store, agg);
	assert(fp.dynarray.pushBack(blk.related, fieldA), "populates first aggregate field");
	assert(fp.dynarray.pushBack(blk.related, fieldB), "populates second aggregate field");

	auto hook = find(table, "meta.types.distinct_copy", doir.core.host_names.hostRevision);
	assert(hook !is null, "distinct_copy hook registered");
	immutable site = ecrs.context.addEntity(store);
	immutable doir.core.components.semantics.Comptime[1] distinctInputs = [doir.core.components.semantics.Comptime([agg], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime firstOut, secondOut;
	assert(hook(&evaluation, site, site, site, distinctInputs.ptr, 1, &firstOut) == HookResult.done, "first distinct_copy on aggregate succeeds");
	assert(hook(&evaluation, site, site, site, distinctInputs.ptr, 1, &secondOut) == HookResult.done, "second distinct_copy on aggregate succeeds");
	assert(doir.core.types.shapeOf(store, firstOut.entity) == doir.core.types.Shape.aggregate, "copy preserves aggregate shape");
	assert(!doir.core.types.equivalent(evaluation, agg, firstOut.entity), "copy is distinct from original aggregate");
	assert(!doir.core.types.equivalent(evaluation, firstOut.entity, secondOut.entity), "repeated distinct_copy calls produce distinct types");
	immutable origLayout = doir.core.types.layoutOf(evaluation, agg);
	immutable copyLayout = doir.core.types.layoutOf(evaluation, firstOut.entity);
	assert(!origLayout.isNull, "original aggregate layout is computed");
	assert(!copyLayout.isNull, "distinct aggregate layout is computed");
	assert(origLayout.get == copyLayout.get, "copy preserves aggregate size and alignment");
}
