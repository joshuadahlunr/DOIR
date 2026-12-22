/// Canonical programmatic IR builder (`IR-Build`, `IR-Invariants`, `IR-Determinism`, `IR-Clone`, `CFG-Edge`).
/// Powers Level-0 `compiler.builder.*`, pure-DOIR lowering/optimization passes (`std.meta.builder`), and the C99 `doir_builder_*` embedding API while maintaining atomic `WF-Par` parent/block synchronization, `C-Order` lexical position keys, and `M-Freeze` / `readOnlyIr` checks.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable block = createBlock(evaluation, root, root, ecrs.registry.invalidEntity, "body");
/// assert(block != ecrs.registry.invalidEntity);
/// assert(statementAt(store, root, 0) == block);
/// ---
module doir.core.ir_builder;

static import diagnose;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.syntax.parser;
static import doir.core.types;
static import doir.core.verify;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.traits;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- declaration & scope creation --------------------------------------------

/// Creates a new `block` declaration inside `parent` before `insertBefore` (or appended when `invalidEntity`) (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Optional declaration name (empty for `_`).
///
/// Returns: Newly created block entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(createBlock(evaluation, root, root, ecrs.registry.invalidEntity, "blk") != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	if (blockType != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.TypeOf([blockType])))
		return ecrs.registry.invalidEntity;
	if (!ensureOwnedBlock(evaluation, entity)) return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a new `namespace` declaration inside `parent` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Optional namespace name.
///
/// Returns: Newly created namespace entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(createNamespace(evaluation, root, root, ecrs.registry.invalidEntity, "ns") != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createNamespace(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable nsType = doir.core.resolution.builtinNamed(evaluation, "namespace");
	if (nsType != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.TypeOf([nsType])))
		return ecrs.registry.invalidEntity;
	if (!ensureOwnedBlock(evaluation, entity) || !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Namespace))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a new aggregate `type` declaration inside `parent` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Optional type name.
///
/// Returns: Newly created aggregate type entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(createType(evaluation, root, root, ecrs.registry.invalidEntity, "point") != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	if (typeBuiltin != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeBuiltin])))
		return ecrs.registry.invalidEntity;
	if (!ensureOwnedBlock(evaluation, entity) || !setOwned(evaluation, entity, doir.core.components.ast.TypeDefinition.init))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a new function-type declaration inside `parent` returning `returnType` (or `void` if `invalidEntity`) (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Optional function type name.
///   returnType = Return type entity id, or `invalidEntity` for `void`.
///
/// Returns: Newly created function type entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name, ecrs.registry.EntityId returnType) {
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	if (typeBuiltin != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeBuiltin])))
		return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeDefinition.init)) return ecrs.registry.invalidEntity;
	if (ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, entity) is null
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, entity)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (returnType != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.FunctionReturn([returnType])))
		return ecrs.registry.invalidEntity;
	if (trackUseIndex && evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	return entity;
}

/// Appends a parameter `(name: parameterType)` to `functionType` (`IR-Build`, `WF-Par`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   functionType = Target function type entity id.
///   name = Parameter name (empty for `_`).
///   parameterType = Parameter type entity id.
///
/// Returns: Newly created parameter entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity);
/// immutable ty = ecrs.context.addEntity(store);
/// immutable parameter = createParameter(evaluation, root, fnType, "x", ty);
/// assert(parameterAt(store, fnType, 0) == parameter);
/// ---
ecrs.registry.EntityId createParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId functionType, const(char)[] name, ecrs.registry.EntityId parameterType) {
	if (!checkMutationAllowed(evaluation, site, functionType)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable parameter = doir.core.evaluation.createEntity(evaluation, site);
	if (parameter == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!attachOptionalName(evaluation, parameter, name)) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, parameter, doir.core.components.ast.Parent([functionType]))
		|| !setOwned(evaluation, parameter, doir.core.components.ast.TypeOf([parameterType]))
		|| !addOwnedFlags(evaluation, parameter, doir.core.components.ast.Flags.Valueless))
		return ecrs.registry.invalidEntity;
	auto inputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, functionType);
	if (inputs is null || !fp.dynarray.pushBack(inputs.related, parameter)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, functionType)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	if (trackUseIndex && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, functionType))
		syncUseIndexGenerations(evaluation);
	return parameter;
}

/// Creates a function declaration with body `Block` inside `parent` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Function name.
///   functionType = Function type entity id.
///
/// Returns: Newly created function entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity);
/// assert(createFunction(evaluation, root, root, ecrs.registry.invalidEntity, "add", fnType) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name, ecrs.registry.EntityId functionType) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([functionType])) || !ensureOwnedBlock(evaluation, entity))
		return ecrs.registry.invalidEntity;
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, functionType))
		if (!setOwned(evaluation, entity, *returned)) return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a valueless declaration (`name : declarationType`, e.g. aggregate field or prototype) inside `parent` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block, aggregate type, or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Declaration name.
///   declarationType = Type entity id.
///
/// Returns: Newly created declaration entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store);
/// assert(createValueless(evaluation, root, root, ecrs.registry.invalidEntity, "field", ty) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createValueless(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name, ecrs.registry.EntityId declarationType) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([declarationType]))
		|| !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Valueless))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates an alias declaration (`name : alias = target`) inside `parent` (`IR-Build`, `A-Res`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   parent = Enclosing block or namespace entity.
///   insertBefore = Existing child entity in `parent`, or `invalidEntity` to append.
///   name = Alias name.
///   target = Aliased target entity id.
///
/// Returns: Newly created alias entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable target = ecrs.context.addEntity(store);
/// assert(createAlias(evaluation, root, root, ecrs.registry.invalidEntity, "a", target) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createAlias(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name, ecrs.registry.EntityId target) {
	immutable entity = allocateChild(evaluation, site, parent, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable aliasBuiltin = doir.core.resolution.builtinNamed(evaluation, "alias");
	if (aliasBuiltin != ecrs.registry.invalidEntity && !setOwned(evaluation, entity, doir.core.components.ast.TypeOf([aliasBuiltin])))
		return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.Alias([target])))
		return ecrs.registry.invalidEntity;
	return entity;
}


// --- constants & calls -------------------------------------------------------

/// Creates an integer constant declaration inside `block` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   block = Enclosing block entity.
///   insertBefore = Existing statement in `block`, or `invalidEntity` to append.
///   typeEntity = Scalar integer type entity.
///   bits = Raw 64-bit integer bit pattern.
///
/// Returns: Newly created constant entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store);
/// assert(createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 42) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createIntegerConstant(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId typeEntity, ulong bits) {
	immutable entity = allocateChild(evaluation, site, block, insertBefore, null);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeEntity]))
		|| !setOwned(evaluation, entity, doir.core.components.ast.integerConstant(bits))
		|| !setOwned(evaluation, entity, doir.core.components.semantics.Comptime([typeEntity], bits, doir.core.components.semantics.ComptimeKind.integer))
		|| !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Comptime))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a floating-point constant declaration inside `block` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   block = Enclosing block entity.
///   insertBefore = Existing statement in `block`, or `invalidEntity` to append.
///   typeEntity = Floating-point type entity.
///   bits = IEEE-754 `double` bit pattern.
///
/// Returns: Newly created constant entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store);
/// assert(createFloatConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 0x3FF0_0000_0000_0000UL) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createFloatConstant(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId typeEntity, ulong bits) @trusted {
	immutable entity = allocateChild(evaluation, site, block, insertBefore, null);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	double asDouble;
	asDouble = *cast(const(double)*) &bits;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeEntity]))
		|| !setOwned(evaluation, entity, doir.core.components.ast.floatConstant(asDouble))
		|| !setOwned(evaluation, entity, doir.core.components.semantics.Comptime([typeEntity], bits, doir.core.components.semantics.ComptimeKind.float_))
		|| !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Comptime))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a byte-string constant declaration inside `block` before `insertBefore` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   block = Enclosing block entity.
///   insertBefore = Existing statement in `block`, or `invalidEntity` to append.
///   typeEntity = Byte-pointer / string type entity.
///   bytes = UTF-8 or raw byte slice to intern.
///
/// Returns: Newly created constant entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store);
/// assert(createByteConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, "hi") != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createByteConstant(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId typeEntity, const(char)[] bytes) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable textId = doir.core.strings.intern(*evaluation.strings, bytes);
	if (textId == doir.core.strings.refused) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	immutable entity = allocateChild(evaluation, site, block, insertBefore, null);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeEntity]))
		|| !setOwned(evaluation, entity, doir.core.components.ast.bytesConstant(textId))
		|| !setOwned(evaluation, entity, doir.core.components.semantics.Comptime([typeEntity], textId.value, doir.core.components.semantics.ComptimeKind.bytes))
		|| !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Comptime))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a call statement inside `block` before `insertBefore` with result type `resultType` and callee `callee` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   block = Enclosing block entity.
///   insertBefore = Existing statement in `block`, or `invalidEntity` to append.
///   resultType = Declared result type entity id.
///   callee = Callee function entity id.
///
/// Returns: Newly created call entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store);
/// assert(createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId createCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId resultType, ecrs.registry.EntityId callee) {
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable entity = allocateChild(evaluation, site, block, insertBefore, null);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([resultType]))
		|| !setOwned(evaluation, entity, doir.core.components.ast.Call([callee])))
		return ecrs.registry.invalidEntity;
	if (ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, entity) is null
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, entity)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if ((insertBefore != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*evaluation.store, insertBefore))
		|| (evaluation.program != ecrs.registry.invalidEntity && block == evaluation.program))
		if (!setOwned(evaluation, entity, doir.core.components.semantics.Runtime.init)) return ecrs.registry.invalidEntity;
	if (trackUseIndex) {
		addUseEdge(evaluation, callee, entity);
		if (evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	}
	return entity;
}

/// Appends `argument` to `call`'s `FunctionInputs` list (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   call = Target call entity id.
///   argument = Argument entity id to append.
///
/// Returns: `call` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store), arg = ecrs.context.addEntity(store);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, arg) == call);
/// assert(argumentAt(store, call, 0) == arg);
/// ---
ecrs.registry.EntityId appendArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId argument) {
	if (!checkMutationAllowed(evaluation, site, call)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	auto inputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	if (inputs is null || !fp.dynarray.pushBack(inputs.related, argument)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, call)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	if (trackUseIndex) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, call)
			&& ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, call))
			addUseEdge(evaluation, argument, call);
		if (evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	}
	return call;
}

/// Removes all arguments from `call`'s `FunctionInputs` list, updating the incremental def-use index (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   call = Target call entity id.
///
/// Returns: `call` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store), arg = ecrs.context.addEntity(store);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, arg) == call);
/// assert(clearArguments(evaluation, root, call) == call);
/// assert(argumentAt(store, call, 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId clearArguments(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call) {
	if (!checkMutationAllowed(evaluation, site, call)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	if (inputs is null) return call;
	if (trackUseIndex && ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, call)
		&& ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, call)) {
		foreach (argument; fp.dynarray.slice(inputs.related))
			removeUseEdge(evaluation, argument, call);
	}
	fp.dynarray.clear(inputs.related);
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, call)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	if (trackUseIndex) syncUseIndexGenerations(evaluation);
	return call;
}

/// Removes all parameters from `functionOwner`'s `FunctionInputs` list (function type or lowered root) (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   functionOwner = Target function type or lowered root entity id.
///
/// Returns: `functionOwner` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity);
/// immutable ty = ecrs.context.addEntity(store);
/// assert(createParameter(evaluation, root, fnType, "x", ty) != ecrs.registry.invalidEntity);
/// assert(clearParameters(evaluation, root, fnType) == fnType);
/// assert(parameterAt(store, fnType, 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId clearParameters(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId functionOwner) {
	if (!checkMutationAllowed(evaluation, site, functionOwner)) return ecrs.registry.invalidEntity;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, functionOwner)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*evaluation.store, functionOwner);
	if (inputs is null) return functionOwner;
	fp.dynarray.clear(inputs.related);
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, functionOwner)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	if (trackUseIndex) syncUseIndexGenerations(evaluation);
	return functionOwner;
}

/// Appends an existing parameter entity `parameter` to `functionOwner`'s `FunctionInputs` list (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   functionOwner = Target function type or lowered root entity id.
///   parameter = Existing parameter entity id to append.
///
/// Returns: `functionOwner` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity);
/// immutable ty = ecrs.context.addEntity(store);
/// immutable parameter = createParameter(evaluation, root, fnType, "x", ty);
/// assert(clearParameters(evaluation, root, fnType) == fnType);
/// assert(appendParameter(evaluation, root, fnType, parameter) == fnType);
/// assert(parameterAt(store, fnType, 0) == parameter);
/// ---
ecrs.registry.EntityId appendParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId functionOwner, ecrs.registry.EntityId parameter) {
	if (!checkMutationAllowed(evaluation, site, functionOwner) || parameter == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, functionOwner)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	auto inputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, functionOwner);
	if (inputs is null || !fp.dynarray.pushBack(inputs.related, parameter)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, functionOwner)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!setOwned(evaluation, parameter, doir.core.components.ast.Parent([functionOwner])))
		return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	if (trackUseIndex && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, parameter))
		syncUseIndexGenerations(evaluation);
	return functionOwner;
}

/// Sets or clears `FunctionReturn` on `functionOwner` (function type or lowered root) (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   functionOwner = Target function type or lowered root entity id.
///   returnType = Replacement return type entity id, or `invalidEntity` to clear.
///
/// Returns: `functionOwner` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "fn_t", ecrs.registry.invalidEntity);
/// immutable retType = ecrs.context.addEntity(store);
/// assert(setReturnType(evaluation, root, fnType, retType) == fnType);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionReturn)(store, fnType).type == retType);
/// ---
ecrs.registry.EntityId setReturnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId functionOwner, ecrs.registry.EntityId returnType) {
	if (!checkMutationAllowed(evaluation, site, functionOwner)) return ecrs.registry.invalidEntity;
	if (returnType == ecrs.registry.invalidEntity) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, functionOwner))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, functionOwner);
	} else if (!setOwned(evaluation, functionOwner, doir.core.components.ast.FunctionReturn([returnType]))) {
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	return functionOwner;
}

/// Creates a compile-time entity-reference constant inside `block` before `insertBefore` (for passing types, fields, or labels to builder-synthesized calls) (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing statement in `block`, or `invalidEntity` to append.
///   typeEntity = Declared type entity of the constant (such as `type` or `compiler.entity`).
///   targetEntity = Entity id stored in `ComptimeKind.entity`.
///
/// Returns: Newly created constant entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), refEnt = ecrs.context.addEntity(store);
/// immutable made = createEntityConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, refEnt);
/// assert(made != ecrs.registry.invalidEntity);
/// assert(ecrs.context.getComponent!(doir.core.components.semantics.Comptime)(store, made).entity == refEnt);
/// ---
ecrs.registry.EntityId createEntityConstant(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId typeEntity, ecrs.registry.EntityId targetEntity) {
	immutable entity = allocateChild(evaluation, site, block, insertBefore, null);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.TypeOf([typeEntity]))
		|| !setOwned(evaluation, entity, doir.core.components.semantics.Comptime([targetEntity], 0, doir.core.components.semantics.ComptimeKind.entity))
		|| !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Comptime))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Attaches `LoweredFrom([source], RegionRole.statement)` provenance onto `target` so DWARF and diagnostics track rewritten parameters and statements (`IR-Build`, `AT-Core`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   target = Rewritten target entity id.
///   source = Original source entity id.
///
/// Returns: `target` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.lowering;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable target = ecrs.context.addEntity(store), source = ecrs.context.addEntity(store);
/// assert(setLoweredFrom(evaluation, target, target, source) == target);
/// assert(ecrs.context.getComponent!(doir.core.components.lowering.LoweredFrom)(store, target).source == source);
/// ---
ecrs.registry.EntityId setLoweredFrom(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ecrs.registry.EntityId source) {
	if (!checkMutationAllowed(evaluation, site, target) || source == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, target, doir.core.components.lowering.LoweredFrom([source], doir.core.components.lowering.RegionRole.statement)))
		return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return target;
}

/// Interns a structural fixed-size array type `array(elementType, count)` in the store (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for ownership and diagnostics.
///   elementType = Element type entity id.
///   count = Number of elements in the array.
///
/// Returns: Interned array type entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable element = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, element) = doir.core.components.ast.TypeDefinition(64, 64, 0);
/// immutable arrayType = createArrayType(evaluation, element, element, 4);
/// assert(arrayType != ecrs.registry.invalidEntity);
/// assert(ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(store, arrayType).elementCount == 4);
/// ---
ecrs.registry.EntityId createArrayType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId elementType, ulong count) {
	immutable resolved = doir.core.types.demandThrough(evaluation, elementType);
	immutable elemLayout = doir.core.types.layoutOf(evaluation, resolved, doir.core.positions.end);
	if (elemLayout.isNull) return ecrs.registry.invalidEntity;
	immutable elemStride = doir.core.types.stride(elemLayout.get);
	if (count > 0 && elemStride > ulong.max / count) return ecrs.registry.invalidEntity;
	immutable totalBits = elemStride * count;
	immutable former = doir.core.resolution.compilerNamed(evaluation, "array");
	immutable keyOwner = former != ecrs.registry.invalidEntity ? former : resolved;
	return doir.core.types.constructed(
		evaluation,
		keyOwner,
		site,
		resolved,
		count,
		doir.core.components.ast.ReservedUnique.structural,
		doir.core.types.Layout(totalBits, elemLayout.get.alignment),
		doir.core.components.types.PointerKind.array,
	);
}


// --- indexed inspection ------------------------------------------------------

/// Returns the `index`-th child declaration of `block`, or `invalidEntity` if absent or out of range (`IR-Build`).
///
/// Params:
///   store = Entity store.
///   block = Block, namespace, or aggregate type entity id.
///   index = Zero-based child index.
///
/// Returns: Child entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(statementAt(store, ecrs.context.addEntity(store), 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId statementAt(ref const ecrs.context.Context store, ecrs.registry.EntityId block, size_t index) {
	const children = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (children is null || index >= fp.dynarray.size(children.related)) return ecrs.registry.invalidEntity;
	return children.related[index];
}

/// Returns the `index`-th argument of `call`, or `invalidEntity` if absent or out of range (`IR-Build`).
///
/// Params:
///   store = Entity store.
///   call = Call entity id.
///   index = Zero-based argument index.
///
/// Returns: Argument entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(argumentAt(store, ecrs.context.addEntity(store), 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId argumentAt(ref const ecrs.context.Context store, ecrs.registry.EntityId call, size_t index) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, call)) return ecrs.registry.invalidEntity;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, call);
	if (inputs is null || index >= fp.dynarray.size(inputs.related)) return ecrs.registry.invalidEntity;
	return inputs.related[index];
}

/// Returns the `index`-th parameter of `functionType`, or `invalidEntity` if absent or out of range (`IR-Build`).
///
/// Params:
///   store = Entity store.
///   functionType = Function type entity id.
///   index = Zero-based parameter index.
///
/// Returns: Parameter entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(parameterAt(store, ecrs.context.addEntity(store), 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId parameterAt(ref const ecrs.context.Context store, ecrs.registry.EntityId functionType, size_t index) {
	if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, functionType)) return ecrs.registry.invalidEntity;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, functionType);
	if (inputs is null || index >= fp.dynarray.size(inputs.related)) return ecrs.registry.invalidEntity;
	return inputs.related[index];
}


// --- deep cloning & rewriting ------------------------------------------------

/// Deeply clones `sourceBlock` and all nested declarations into `targetParent` before `insertBefore`, remapping internal references to cloned entities while leaving external references intact (`IR-Clone`, `B-Defer`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks and diagnostics.
///   sourceBlock = Existing block entity to clone.
///   targetParent = Destination enclosing block entity.
///   insertBefore = Existing child in `targetParent`, or `invalidEntity` to append.
///
/// Returns: Cloned block entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable sourceBlock = createBlock(evaluation, root, root, ecrs.registry.invalidEntity, null);
/// immutable ty = ecrs.context.addEntity(store);
/// immutable lit = createIntegerConstant(evaluation, root, sourceBlock, ecrs.registry.invalidEntity, ty, 7);
/// immutable cloned = cloneBlock(evaluation, root, sourceBlock, root, ecrs.registry.invalidEntity);
/// assert(cloned != ecrs.registry.invalidEntity);
/// assert(cloned != sourceBlock);
/// assert(statementAt(store, cloned, 0) != lit);
/// ---
ecrs.registry.EntityId cloneBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceBlock, ecrs.registry.EntityId targetParent, ecrs.registry.EntityId insertBefore) {
	if (!checkMutationAllowed(evaluation, site, targetParent)) return ecrs.registry.invalidEntity;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, sourceBlock)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IR-Clone: `clone_block` source must be a block entity", "pass a block entity created by the parser or `compiler.builder.create_block`");
		return ecrs.registry.invalidEntity;
	}
	fp.dynarray.DynamicArray!ClonePair map;
	scope(exit) fp.dynarray.free(map);
	immutable clonedRoot = allocateCloneSubtree(evaluation, site, sourceBlock, targetParent, insertBefore, map, 0);
	if (clonedRoot == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	foreach (i, pair; fp.dynarray.slice(map))
		if (!copyClonedComponents(evaluation, pair.source, pair.clone, fp.dynarray.slice(map), i == 0 ? CloneRoot.root : CloneRoot.child))
			return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return clonedRoot;
}

/// Replaces `call`'s callee with `newCallee` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   call = Target call entity.
///   newCallee = Replacement callee entity.
///
/// Returns: `call` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fnA = ecrs.context.addEntity(store), fnB = ecrs.context.addEntity(store);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fnA);
/// assert(replaceCallee(evaluation, root, call, fnB) == call);
/// ---
ecrs.registry.EntityId replaceCallee(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId newCallee) {
	if (!checkMutationAllowed(evaluation, site, call)) return ecrs.registry.invalidEntity;
	const existing = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, call);
	if (existing is null) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable oldCallee = existing.callee;
	if (!setOwned(evaluation, call, doir.core.components.ast.Call([newCallee]))) return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	if (trackUseIndex) {
		if (oldCallee != newCallee && ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, call)) {
			removeUseEdge(evaluation, oldCallee, call);
			addUseEdge(evaluation, newCallee, call);
		}
		if (evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	}
	return call;
}

/// Replaces argument `index` of `call` with `newArgument` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   call = Target call entity.
///   index = Zero-based argument index.
///   newArgument = Replacement argument entity.
///
/// Returns: `call` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store), a = ecrs.context.addEntity(store), b = ecrs.context.addEntity(store);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, a) == call);
/// assert(replaceArgument(evaluation, root, call, 0, b) == call);
/// assert(argumentAt(store, call, 0) == b);
/// ---
ecrs.registry.EntityId replaceArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, size_t index, ecrs.registry.EntityId newArgument) {
	if (!checkMutationAllowed(evaluation, site, call)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	if (inputs is null || index >= fp.dynarray.size(inputs.related)) return ecrs.registry.invalidEntity;
	immutable oldArgument = inputs.related[index];
	inputs.related[index] = newArgument;
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, call)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	if (trackUseIndex) {
		if (oldArgument != newArgument && ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, call)
			&& ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, call)) {
			removeUseEdge(evaluation, oldArgument, call);
			addUseEdge(evaluation, newArgument, call);
		}
		if (evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	}
	return call;
}

/// Replaces all argument and alias references to `oldEntity` inside `oldEntity`'s enclosing level with `newEntity` (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   oldEntity = Entity id whose uses are rewritten.
///   newEntity = Replacement entity id.
///
/// Returns: Number of uses replaced, or `fp.pointer.notFound` on error/refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store);
/// immutable first = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 1);
/// immutable second = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 2);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, first) == call);
/// assert(replaceUses(evaluation, root, first, second) == 1);
/// assert(argumentAt(store, call, 0) == second);
/// ---
size_t replaceUses(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId oldEntity, ecrs.registry.EntityId newEntity) {
	if (!checkMutationAllowed(evaluation, site, oldEntity)) return fp.pointer.notFound;
	if (oldEntity == newEntity) return 0;
	if (!ensureUseIndex(evaluation)) return fp.pointer.notFound;
	immutable targetIdx = cast(size_t) oldEntity;
	if (targetIdx >= fp.dynarray.size(evaluation.useIndex.lists)) return 0;
	const entries = fp.dynarray.slice(evaluation.useIndex.lists[targetIdx].items);
	if (entries.length == 0) return 0;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) users;
	scope(exit) fp.dynarray.free(users);
	foreach (entry; entries) {
		if (!fp.dynarray.pushBack(users, entry.user)) {
			evaluation.refused = true;
			return fp.pointer.notFound;
		}
	}
	immutable root = doir.core.modifiers.rootOf(*evaluation.store, oldEntity);
	size_t replaced = 0;
	foreach (owner; fp.dynarray.slice(users)) {
		if (root != ecrs.registry.invalidEntity && doir.core.modifiers.rootOf(*evaluation.store, owner) != root) continue;
		immutable delta = rewriteCallUses(evaluation, owner, oldEntity, newEntity);
		if (delta == fp.pointer.notFound) return fp.pointer.notFound;
		replaced += delta;
	}
	if (replaced > 0) {
		++evaluation.storeMutations;
		if (evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	}
	return replaced;
}

/// Moves `statement` from its current parent block into `targetBlock` before `insertBefore`, updating `Parent`, `Block`, and `LexicalPosition` atomically (`IR-Build`, `WF-Par`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   statement = Existing statement entity to move.
///   targetBlock = Destination block entity.
///   insertBefore = Existing child in `targetBlock`, or `invalidEntity` to append.
///
/// Returns: True on success, false on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable firstBlock = createBlock(evaluation, root, root, ecrs.registry.invalidEntity, null);
/// immutable secondBlock = createBlock(evaluation, root, root, ecrs.registry.invalidEntity, null);
/// immutable ty = ecrs.context.addEntity(store);
/// immutable stmt = createIntegerConstant(evaluation, root, firstBlock, ecrs.registry.invalidEntity, ty, 3);
/// assert(moveStatement(evaluation, root, stmt, secondBlock, ecrs.registry.invalidEntity));
/// assert(statementAt(store, secondBlock, 0) == stmt);
/// ---
bool moveStatement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) {
	if (!checkMutationAllowed(evaluation, site, statement) || !checkMutationAllowed(evaluation, site, targetBlock))
		return false;
	if (statement == targetBlock || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, targetBlock))
		return false;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable hadParent = ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, statement);
	if (const oldParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, statement)) {
		if (!detachFromBlock(evaluation, oldParent.parent, statement)) return false;
	}
	if (!insertIntoBlock(evaluation, targetBlock, statement, insertBefore)) return false;
	++evaluation.storeMutations;
	if (trackUseIndex) {
		if (hadParent) syncUseIndexGenerations(evaluation);
		else evaluation.useIndex.valid = false;
	}
	return true;
}

/// Removes `statement` from `block`'s child list and clears its `Parent` (`IR-Build`, `WF-Par`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   statement = Statement entity to remove.
///
/// Returns: True if `statement` was removed, false otherwise.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store);
/// immutable stmt = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 5);
/// assert(removeStatement(evaluation, root, root, stmt));
/// assert(statementAt(store, root, 0) == ecrs.registry.invalidEntity);
/// ---
bool removeStatement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId statement) {
	if (!checkMutationAllowed(evaluation, site, block)) return false;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	if (!detachFromBlock(evaluation, block, statement)) return false;
	if (trackUseIndex) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, statement))
			evaluation.useIndex.valid = false;
		else if (ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, statement))
			detachCallFromUseIndex(evaluation, statement);
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*evaluation.store, statement))
		cast(void) ecrs.context.removeComponent!(doir.core.components.ast.Parent)(*evaluation.store, statement);
	++evaluation.storeMutations;
	if (trackUseIndex && evaluation.useIndex.valid) syncUseIndexGenerations(evaluation);
	return true;
}

/// Applies 64-bit `flagBit` (`Flags.*` / `compiler.attributes.flag_bits`) to `target` (`IR-Build`, `M-Flag`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   target = Target entity id.
///   flagBit = Flag bit mask to set.
///
/// Returns: `target` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(applyFlag(evaluation, entity, entity, doir.core.components.ast.Flags.Terminator) == entity);
/// assert((ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags & doir.core.components.ast.Flags.Terminator) != 0);
/// ---
ecrs.registry.EntityId applyFlag(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong flagBit) {
	immutable isCallSite = ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, target)
		|| ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*evaluation.store, target);
	if (!isCallSite && flagBit != 0 && (flagBit & doir.core.modifiers.modifierFlags) == flagBit && (flagBit & (flagBit - 1)) == 0
		&& site != ecrs.registry.invalidEntity && site != target) {
		if (evaluation.readOnlyIr) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot modify IR inside a read-only check or query", "perform IR mutations in a lowering pass");
			return ecrs.registry.invalidEntity;
		}
		if (doir.core.modifiers.isOverloadSet(*evaluation.store, target)) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Overload: an overload set is a name, not a function, so it cannot take function modifiers", "apply function modifiers to an individual member function instead");
			return ecrs.registry.invalidEntity;
		}
		immutable resolved = doir.core.types.demandThrough(evaluation, target);
		if (doir.core.types.shapeOf(*evaluation.store, resolved) == doir.core.types.Shape.none) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Ctor: a type is expected here, and this is a value", "pass a type, a name bound to one, or a type former's result");
			return ecrs.registry.invalidEntity;
		}
		return doir.core.modifiers.apply(evaluation, site, resolved, flagBit) ? resolved : ecrs.registry.invalidEntity;
	}
	if (!checkMutationAllowed(evaluation, site, target)) return ecrs.registry.invalidEntity;
	if (!addOwnedFlags(evaluation, target, flagBit)) return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return target;
}

/// Attaches a synthetic source location `(file, byteStart, byteEnd)` onto `target` (`IR-Build`, `AT-Source`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   target = Target entity id.
///   file = Source file path text.
///   byteStart = Start byte offset.
///   byteEnd = End byte offset.
///
/// Returns: `target` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(setSourceLocation(evaluation, entity, entity, "gen.doir", 4, 12) == entity);
/// assert(ecrs.context.getComponent!(doir.core.components.types.SourceLocationValue)(store, entity).endByte == 12);
/// ---
ecrs.registry.EntityId setSourceLocation(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, const(char)[] file, size_t byteStart, size_t byteEnd) {
	if (!checkMutationAllowed(evaluation, site, target) || evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable fileId = doir.core.strings.intern(*evaluation.strings, file);
	if (fileId == doir.core.strings.refused) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	doir.core.components.types.SourceLocationValue location;
	location.file = fileId;
	location.startByte = byteStart;
	location.endByte = byteEnd;
	if (!setOwned(evaluation, target, location)) return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return target;
}

/// Appends an out-of-band CFG successor label `targetLabel` onto `statement` (`CFG-Edge`, `AT-Core` ID 15).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   statement = Statement or call entity id.
///   targetLabel = Label entity id reachable via the extra edge.
///
/// Returns: `statement` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable stmt = ecrs.context.addEntity(store), label = ecrs.context.addEntity(store);
/// assert(addExtraSuccessor(evaluation, stmt, stmt, label) == stmt);
/// assert(extraSuccessorAt(store, stmt, 0) == label);
/// ---
ecrs.registry.EntityId addExtraSuccessor(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetLabel) {
	if (!checkMutationAllowed(evaluation, site, statement)) return ecrs.registry.invalidEntity;
	auto extra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(*evaluation.store, statement);
	if (extra is null || !fp.dynarray.pushBack(extra.related, targetLabel)
		|| !doir.core.evaluation.wrote!(doir.core.components.lowering.ExtraSuccessor)(evaluation, statement)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	return statement;
}

/// Returns the `index`-th out-of-band CFG successor label attached to `statement`, or `invalidEntity` if out of range (`CFG-Edge`).
///
/// Params:
///   store = Entity store.
///   statement = Statement or call entity id.
///   index = Zero-based successor index.
///
/// Returns: Target label entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(extraSuccessorAt(store, ecrs.context.addEntity(store), 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId extraSuccessorAt(ref const ecrs.context.Context store, ecrs.registry.EntityId statement, size_t index) {
	const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(store, statement);
	if (extra is null || index >= fp.dynarray.size(extra.related)) return ecrs.registry.invalidEntity;
	return extra.related[index];
}

/// Returns the number of distinct live call entities referencing `target` as a callee or argument, backed by the lazy incremental def-use index (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation owning the store and incremental def-use index.
///   target = Binding or function entity id to query.
///
/// Returns: Number of distinct call users of `target` (or `0` when unused or refused).
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store), val = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 3);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, val) == call);
/// assert(useCount(evaluation, val) == 1);
/// assert(useCount(evaluation, fn) == 1);
/// ---
size_t useCount(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	if (target == ecrs.registry.invalidEntity || !ensureUseIndex(evaluation)) return 0;
	immutable slotIndex = cast(size_t) target;
	if (slotIndex >= fp.dynarray.size(evaluation.useIndex.lists)) return 0;
	return fp.dynarray.size(evaluation.useIndex.lists[slotIndex].items);
}

/// Returns the `index`-th distinct live call entity referencing `target` as a callee or argument, or `invalidEntity` if out of range (`IR-Build`).
///
/// Params:
///   evaluation = Active evaluation owning the store and incremental def-use index.
///   target = Binding or function entity id to query.
///   index = Zero-based user index.
///
/// Returns: User call entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ty = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store), val = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, ty, 7);
/// immutable call = createCall(evaluation, root, root, ecrs.registry.invalidEntity, ty, fn);
/// assert(appendArgument(evaluation, root, call, val) == call);
/// assert(useAt(evaluation, val, 0) == call);
/// assert(useAt(evaluation, val, 1) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId useAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, size_t index) {
	if (target == ecrs.registry.invalidEntity || !ensureUseIndex(evaluation)) return ecrs.registry.invalidEntity;
	immutable slotIndex = cast(size_t) target;
	if (slotIndex >= fp.dynarray.size(evaluation.useIndex.lists)) return ecrs.registry.invalidEntity;
	const items = fp.dynarray.slice(evaluation.useIndex.lists[slotIndex].items);
	return index < items.length ? items[index].user : ecrs.registry.invalidEntity;
}

/// Reports a Level-0 compiler diagnostic (`0=info`, `1=warning`, `2=error`) annotated on `target` (or `site`), usable by `I-Language` frontends and `std`-free passes (`DG-Report`, `S-Error`).
///
/// Params:
///   evaluation = Active evaluation receiving the diagnostic.
///   site = Fallback call site entity when `target` is `invalidEntity`.
///   severity = Severity code (`0=info`, `1=warning`, `2=error`).
///   message = Diagnostic headline text.
///   help = Optional help hint text (may be empty).
///   target = Annotated target entity id.
///
/// Returns: Annotated entity id (`target` if valid, else `site`).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable node = ecrs.context.addEntity(store);
/// assert(reportDiagnostic(evaluation, node, 2, "syntax error", "insert `}`", node) == node);
/// assert(fp.dynarray.size(evaluation.diagnostics) == 1);
/// ---
ecrs.registry.EntityId reportDiagnostic(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ubyte severity, const(char)[] message, const(char)[] help, ecrs.registry.EntityId target) {
	immutable annotated = target != ecrs.registry.invalidEntity ? target : site;
	immutable kind = severity == 0 ? diagnose.Kind.info : (severity == 1 ? diagnose.Kind.warning : diagnose.Kind.error);
	cast(void) doir.core.evaluation.report(evaluation, annotated, kind, message, help);
	return annotated;
}

/// Runs unified structural `IR-Invariants` verification over `scopeEntity` (or all levels when `invalidEntity`) (`IR-Invariants`, `T-Legal`).
///
/// Params:
///   evaluation = Active evaluation holding the store and diagnostics.
///   site = Call site reported if `scopeEntity` is dead.
///   scopeEntity = Root block or declaration entity to verify, or `invalidEntity`.
///
/// Returns: True if every invariant holds, false otherwise (with diagnostics recorded).
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(verifyIr(evaluation, root, root));
/// ---
bool verifyIr(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId scopeEntity) {
	doir.core.verify.VerifyOptions opts;
	opts.site = site;
	opts.targetIndex = evaluation.activeTarget;
	return doir.core.verify.verifyScope(evaluation, scopeEntity, opts);
}


// --- package Level-0 HostServices hooks (`compiler.builder.*`) ---------------

// wrapper: C-ABI hook forwarding to `createBlock`
/// Package-internal Level-0 `compiler.builder.create_block` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateBlockHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return scopeHook!createBlock(host, site, arguments, count, result);
}

// wrapper: C-ABI hook forwarding to `createNamespace`
/// Package-internal Level-0 `compiler.builder.create_namespace` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateNamespaceHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return scopeHook!createNamespace(host, site, arguments, count, result);
}

// wrapper: C-ABI hook forwarding to `createType`
/// Package-internal Level-0 `compiler.builder.create_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return scopeHook!createType(host, site, arguments, count, result);
}

/// Package-internal Level-0 `compiler.builder.create_function_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateFunctionTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable made = createFunctionType(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), args[3].entity);
	return entityAnswer(made, result);
}

/// Package-internal Level-0 `compiler.builder.create_parameter` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateParameterHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[2].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable made = createParameter(*evaluation, site, args[0].entity, bytesOf(*evaluation, args[1]), args[2].entity);
	return entityAnswer(made, result);
}

/// Package-internal Level-0 `compiler.builder.create_function` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateFunctionHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable made = createFunction(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), args[3].entity);
	return entityAnswer(made, result);
}

/// Package-internal Level-0 `compiler.builder.create_valueless` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateValuelessHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable made = createValueless(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), args[3].entity);
	return entityAnswer(made, result);
}

/// Package-internal Level-0 `compiler.builder.create_alias` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateAliasHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable made = createAlias(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), args[3].entity);
	return entityAnswer(made, result);
}

/// Package-internal Level-0 `compiler.builder.create_integer_constant` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateIntegerConstantHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[3].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createIntegerConstant(*evaluation, site, args[0].entity, args[1].entity, args[2].entity, args[3].bits), result);
}

/// Package-internal Level-0 `compiler.builder.create_float_constant` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateFloatConstantHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.entity
		|| (args[3].kind != doir.core.components.semantics.ComptimeKind.integer && args[3].kind != doir.core.components.semantics.ComptimeKind.float_))
		return doir.core.host.HookResult.pending;
	return entityAnswer(createFloatConstant(*evaluation, site, args[0].entity, args[1].entity, args[2].entity, args[3].bits), result);
}

/// Package-internal Level-0 `compiler.builder.create_byte_constant` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateByteConstantHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 5 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[4].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	const full = bytesOf(*evaluation, args[3]);
	immutable wantedLen = cast(size_t) args[4].bits;
	const clipped = wantedLen <= full.length ? full[0 .. wantedLen] : full;
	return entityAnswer(createByteConstant(*evaluation, site, args[0].entity, args[1].entity, args[2].entity, clipped), result);
}

/// Package-internal Level-0 `compiler.builder.create_call` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateCallHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createCall(*evaluation, site, args[0].entity, args[1].entity, args[2].entity, args[3].entity), result);
}

/// Package-internal Level-0 `compiler.builder.append_argument` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderAppendArgumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(appendArgument(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.clear_arguments` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderClearArgumentsHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(clearArguments(*evaluation, site, args[0].entity), result);
}

/// Package-internal Level-0 `compiler.builder.clear_parameters` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderClearParametersHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(clearParameters(*evaluation, site, args[0].entity), result);
}

/// Package-internal Level-0 `compiler.builder.append_parameter` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderAppendParameterHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(appendParameter(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.set_return_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSetReturnTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(setReturnType(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.create_entity_constant` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateEntityConstantHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createEntityConstant(*evaluation, site, args[0].entity, args[1].entity, args[2].entity, args[3].entity), result);
}

/// Package-internal Level-0 `compiler.builder.set_lowered_from` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSetLoweredFromHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(setLoweredFrom(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.array_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderArrayTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createArrayType(*evaluation, site, args[0].entity, args[1].bits), result);
}

// wrapper: C-ABI hook forwarding to `statementAt`
/// Package-internal Level-0 `compiler.builder.statement_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStatementAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count == 2 && arguments !is null && arguments[0].kind == doir.core.components.semantics.ComptimeKind.entity) {
		if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, arguments[0].entity))
			return doir.core.host.HookResult.failed;
	}
	return indexedHook!statementAt(host, arguments, count, result);
}

// wrapper: C-ABI hook forwarding to `argumentAt`
/// Package-internal Level-0 `compiler.builder.argument_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderArgumentAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return indexedHook!argumentAt(host, arguments, count, result);
}

// wrapper: C-ABI hook forwarding to `parameterAt`
/// Package-internal Level-0 `compiler.builder.parameter_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderParameterAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return indexedHook!parameterAt(host, arguments, count, result);
}

/// Package-internal Level-0 `compiler.builder.clone_block` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCloneBlockHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[2].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(cloneBlock(*evaluation, site, args[0].entity, args[1].entity, args[2].entity), result);
}

/// Package-internal Level-0 `compiler.builder.replace_callee` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderReplaceCalleeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(replaceCallee(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.replace_argument` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderReplaceArgumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.integer || args[2].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(replaceArgument(*evaluation, site, args[0].entity, cast(size_t) args[1].bits, args[2].entity), result);
}

/// Package-internal Level-0 `compiler.builder.replace_uses` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderReplaceUsesHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable replaced = replaceUses(*evaluation, site, args[0].entity, args[1].entity);
	if (replaced == fp.pointer.notFound) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], replaced, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.move_statement` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderMoveStatementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity || args[2].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable moved = moveStatement(*evaluation, site, args[0].entity, args[1].entity, args[2].entity);
	if (!moved && evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], moved ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.remove_statement` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderRemoveStatementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable removed = removeStatement(*evaluation, site, args[0].entity, args[1].entity);
	if (!removed && evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], removed ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.apply_flag` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderApplyFlagHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	return entityAnswer(applyFlag(*evaluation, site, args[0].entity, args[1].bits), result);
}

/// Package-internal Level-0 `compiler.builder.set_source_location` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSetSourceLocationHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.integer || args[3].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	return entityAnswer(setSourceLocation(*evaluation, site, args[0].entity, bytesOf(*evaluation, args[1]), cast(size_t) args[2].bits, cast(size_t) args[3].bits), result);
}

/// Package-internal Level-0 `compiler.builder.add_extra_successor` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderAddExtraSuccessorHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(addExtraSuccessor(*evaluation, site, args[0].entity, args[1].entity), result);
}

// wrapper: C-ABI hook forwarding to `extraSuccessorAt`
/// Package-internal Level-0 `compiler.builder.extra_successor_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderExtraSuccessorAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return indexedHook!extraSuccessorAt(host, arguments, count, result);
}

/// Package-internal Level-0 `compiler.builder.use_count` hook (`IR-Build`).
package(doir.core) extern(C) doir.core.host.HookResult builderUseCountHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable uses = useCount(*evaluation, args[0].entity);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], uses, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.use_at` hook (`IR-Build`).
package(doir.core) extern(C) doir.core.host.HookResult builderUseAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable user = useAt(*evaluation, args[0].entity, cast(size_t) args[1].bits);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([user], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.report_diagnostic` hook (`DG-Report`, `S-Error`).
package(doir.core) extern(C) doir.core.host.HookResult builderReportDiagnosticHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.integer
		|| args[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable reported = reportDiagnostic(*evaluation, site, cast(ubyte) args[0].bits, bytesOf(*evaluation, args[1]), bytesOf(*evaluation, args[2]), args[3].entity);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([reported], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.verify` hook (`IR-Invariants`, `T-Legal`).
package(doir.core) extern(C) doir.core.host.HookResult builderVerifyHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable ok = verifyIr(*evaluation, site, args[0].entity);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], ok ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}


// --- CST navigation & pre-resolution frontend builders (`I-Language`) --------

/// Returns the `index`-th child entity of CST node `node` from `SyntaxChildren` (`AT-Core` ID 25), or `invalidEntity` if out of bounds.
///
/// Params:
///   store = Entity store holding the CST.
///   node = Parent CST node entity.
///   index = Zero-based child index.
///
/// Returns: Child CST entity id, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable parent = ecrs.context.addEntity(store), child = ecrs.context.addEntity(store);
/// assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!(doir.core.components.types.SyntaxChildren)(store, parent).related, child));
/// assert(syntaxChildAt(store, parent, 0) == child);
/// assert(syntaxChildAt(store, parent, 1) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId syntaxChildAt(ref const ecrs.context.Context store, ecrs.registry.EntityId node, size_t index) {
	const kids = ecrs.context.findComponent!(doir.core.components.types.SyntaxChildren)(store, node);
	if (kids is null || index >= fp.dynarray.size(kids.related)) return ecrs.registry.invalidEntity;
	return kids.related[index];
}

/// Slices `[startByte, startByte + byteLength)` from the `SyntaxSource` attached to `cstRoot` and interns the result (`I-Language`).
///
/// Params:
///   evaluation = Active evaluation holding the store and string table.
///   cstRoot = CST document root entity carrying `SyntaxSource`.
///   startByte = Inclusive UTF-8 start byte offset.
///   byteLength = UTF-8 byte count to slice.
///
/// Returns: Interned `StringId`, or `doir.core.strings.unnamed` when out of bounds.
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = ecrs.context.addEntity(store);
/// ecrs.context.setComponent!(doir.core.components.types.SyntaxSource)(store, root, doir.core.components.types.SyntaxSource(doir.core.strings.unnamed, doir.core.strings.intern(strings, "alpha := 1")));
/// immutable sliced = syntaxText(evaluation, root, 0, 5);
/// assert(doir.core.strings.text(strings, sliced) == "alpha");
/// ---
doir.core.strings.StringId syntaxText(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId cstRoot, size_t startByte, size_t byteLength) {
	if (evaluation.strings is null || cstRoot == ecrs.registry.invalidEntity) return doir.core.strings.unnamed;
	const source = ecrs.context.findComponent!(doir.core.components.types.SyntaxSource)(*evaluation.store, cstRoot);
	if (source is null || source.text == doir.core.strings.unnamed) return doir.core.strings.unnamed;
	const full = doir.core.strings.text(*evaluation.strings, source.text);
	if (startByte > full.length || byteLength > full.length - startByte) return doir.core.strings.unnamed;
	immutable interned = doir.core.strings.intern(*evaluation.strings, full[startByte .. startByte + byteLength]);
	if (interned == doir.core.strings.refused) {
		evaluation.refused = true;
		return doir.core.strings.unnamed;
	}
	return interned;
}

/// Creates a pre-resolution call declaration `name : typePath = calleePath()` inside `block` (`I-Language`, `IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing child entity in `block`, or `invalidEntity` to append.
///   name = Binding name (empty or `"_"` for unnamed).
///   typePath = Unresolved declared type path (such as `"_"` or `"std.u64"`).
///   calleePath = Unresolved callee identifier or dotted path.
///
/// Returns: Created call entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable call = createLookupCall(evaluation, root, root, ecrs.registry.invalidEntity, "sum", "_", "std.integer.add");
/// assert(call != ecrs.registry.invalidEntity);
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(store, call));
/// ---
ecrs.registry.EntityId createLookupCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] typePath, const(char)[] calleePath) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable entity = allocateChild(evaluation, site, block, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!attachLookupType(evaluation, entity, typePath)) return ecrs.registry.invalidEntity;
	immutable calleeId = internRequired(evaluation, calleePath);
	if (calleeId == doir.core.strings.refused) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, doir.core.components.ast.LookupCall(calleeId))) return ecrs.registry.invalidEntity;
	if (ecrs.context.ensureComponent!(doir.core.components.ast.LookupFunctionInputs)(*evaluation.store, entity) is null
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.LookupFunctionInputs)(evaluation, entity)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return entity;
}

/// Appends unresolved argument path `argumentPath` onto pre-resolution call `call` (`I-Language`, `IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   call = Target pre-resolution call entity.
///   argumentPath = Unresolved argument binding name or dotted path.
///
/// Returns: `call` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable call = createLookupCall(evaluation, root, root, ecrs.registry.invalidEntity, "y", "_", "f");
/// assert(appendLookupArgument(evaluation, root, call, "x") == call);
/// assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionInputs)(store, call).names) == 1);
/// ---
ecrs.registry.EntityId appendLookupArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(char)[] argumentPath) {
	if (!checkMutationAllowed(evaluation, site, call) || evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable argId = internRequired(evaluation, argumentPath);
	if (argId == doir.core.strings.refused) return ecrs.registry.invalidEntity;
	auto inputs = ecrs.context.ensureComponent!(doir.core.components.ast.LookupFunctionInputs)(*evaluation.store, call);
	if (inputs is null || !fp.dynarray.pushBack(inputs.names, argId)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.LookupFunctionInputs)(evaluation, call)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	return call;
}

/// Creates a pre-resolution reference or alias declaration `name : typePath = valuePath` inside `block` (`I-Language`, `IR-Build`).
/// When `typePath == "alias"`, attaches `LookupAlias`; otherwise attaches `LookupTypeOf` and `LookupValue`.
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing child entity in `block`, or `invalidEntity` to append.
///   name = Binding name.
///   typePath = Unresolved type path or `"alias"`.
///   valuePath = Unresolved target binding path.
///
/// Returns: Created entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable aliased = createLookupReference(evaluation, root, root, ecrs.registry.invalidEntity, "i64", "alias", "std.i64");
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(store, aliased));
/// ---
ecrs.registry.EntityId createLookupReference(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] typePath, const(char)[] valuePath) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable entity = allocateChild(evaluation, site, block, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable valueId = internRequired(evaluation, valuePath);
	if (valueId == doir.core.strings.refused) return ecrs.registry.invalidEntity;
	if (typePath == "alias")
		return setOwned(evaluation, entity, doir.core.components.ast.LookupAlias(valueId)) ? entity : ecrs.registry.invalidEntity;
	if (!attachLookupType(evaluation, entity, typePath)) return ecrs.registry.invalidEntity;
	return setOwned(evaluation, entity, doir.core.components.ast.LookupValue(valueId)) ? entity : ecrs.registry.invalidEntity;
}

/// Creates a pre-resolution literal declaration `name : typePath = literalText` inside `block`, decoding `literalText` with DOIR's literal parser (`V-Literal`, `I-Language`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing child entity in `block`, or `invalidEntity` to append.
///   name = Binding name.
///   typePath = Unresolved type path.
///   literalText = Raw DOIR literal spelling.
///
/// Returns: Created constant entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable lit = createLookupLiteral(evaluation, root, root, ecrs.registry.invalidEntity, "c", "std.u64", "42");
/// assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, lit).integerValue == 42);
/// ---
ecrs.registry.EntityId createLookupLiteral(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] typePath, const(char)[] literalText) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	doir.core.components.ast.ConstantVal value;
	if (!doir.core.syntax.parser.parseLiteral(literalText, *evaluation.strings, value)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "V-Literal: malformed constant literal passed to `compiler.builder.create_lookup_literal`", "pass a valid DOIR integer, float, character, or string literal");
		return ecrs.registry.invalidEntity;
	}
	immutable entity = allocateChild(evaluation, site, block, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!attachLookupType(evaluation, entity, typePath)) return ecrs.registry.invalidEntity;
	if (!setOwned(evaluation, entity, value) || !addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Comptime))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a pre-resolution block, namespace, aggregate type, or function body `name : typePath = { ... }` inside `block` (`I-Language`, `IR-Build`).
/// Pass `typePath == ""` when attaching an inline function type entity via `setTypeEntity`.
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing child entity in `block`, or `invalidEntity` to append.
///   name = Binding name.
///   typePath = `"namespace"`, `"type"`, `"block"`, function type name, or `""`.
///
/// Returns: Created block entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable ns = createLookupBlock(evaluation, root, root, ecrs.registry.invalidEntity, "math", "namespace");
/// assert((ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, ns).flags & doir.core.components.ast.Flags.Namespace) != 0);
/// ---
ecrs.registry.EntityId createLookupBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] typePath) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable entity = allocateChild(evaluation, site, block, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!ensureOwnedBlock(evaluation, entity)) return ecrs.registry.invalidEntity;
	if (typePath == "namespace") {
		if (!addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Namespace)) return ecrs.registry.invalidEntity;
		return entity;
	}
	if (typePath == "type") {
		if (!attachLookupType(evaluation, entity, typePath) || !setOwned(evaluation, entity, doir.core.components.ast.TypeDefinition.init))
			return ecrs.registry.invalidEntity;
		return entity;
	}
	if (typePath.length > 0 && !attachLookupType(evaluation, entity, typePath))
		return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a pre-resolution valueless declaration `name : typePath` (field, prototype, or error sentinel) inside `block` (`I-Language`, `IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   block = Enclosing block entity.
///   insertBefore = Existing child entity in `block`, or `invalidEntity` to append.
///   name = Binding name.
///   typePath = Unresolved type path, or `""` when set via `setTypeEntity`.
///
/// Returns: Created valueless entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable field = createLookupValueless(evaluation, root, root, ecrs.registry.invalidEntity, "x", "i64");
/// assert((ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, field).flags & doir.core.components.ast.Flags.Valueless) != 0);
/// ---
ecrs.registry.EntityId createLookupValueless(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] typePath) {
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable entity = allocateChild(evaluation, site, block, insertBefore, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (typePath.length > 0 && !attachLookupType(evaluation, entity, typePath)) return ecrs.registry.invalidEntity;
	if (!addOwnedFlags(evaluation, entity, doir.core.components.ast.Flags.Valueless)) return ecrs.registry.invalidEntity;
	return entity;
}

/// Creates a pre-resolution function type `(params...) -> returnTypePath` either as a named `type` declaration in a block or as an anonymous in-place part owned by `parent` (`I-Language`, `IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   parent = Enclosing block (for a named `type` declaration when `name` is non-empty) or owning declaration entity (when `name` is empty for an in-place function type).
///   insertBefore = Insertion anchor inside `parent`, or `invalidEntity`.
///   name = Declaration name (empty creates an owned in-place function type part).
///   returnTypePath = Unresolved return type path, or `""` for `void`.
///
/// Returns: Created function type entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createLookupFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "f_t", "i64");
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupFunctionReturn)(store, fnType));
/// ---
ecrs.registry.EntityId createLookupFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name, const(char)[] returnTypePath) {
	if (evaluation.strings is null || !checkMutationAllowed(evaluation, site, parent)) return ecrs.registry.invalidEntity;
	immutable inPlace = name.length == 0 && !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, parent);
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	if (inPlace || (name.length == 0 && insertBefore == parent)) {
		entity = doir.core.evaluation.createEntity(evaluation, site);
		if (entity == ecrs.registry.invalidEntity) {
			evaluation.refused = true;
			return ecrs.registry.invalidEntity;
		}
		if (!setOwned(evaluation, entity, doir.core.components.ast.Parent([parent]))) return ecrs.registry.invalidEntity;
		++evaluation.storeMutations;
	} else {
		entity = allocateChild(evaluation, site, parent, insertBefore, name);
		if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	}
	if (!attachLookupType(evaluation, entity, "type")
		|| !setOwned(evaluation, entity, doir.core.components.ast.TypeDefinition.init))
		return ecrs.registry.invalidEntity;
	if (ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, entity) is null
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, entity)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (returnTypePath.length > 0) {
		immutable retId = internRequired(evaluation, returnTypePath);
		if (retId == doir.core.strings.refused || !setOwned(evaluation, entity, doir.core.components.ast.LookupFunctionReturn(retId)))
			return ecrs.registry.invalidEntity;
	}
	return entity;
}

/// Appends a pre-resolution parameter `(name: typePath [= defaultText])` to `functionType` (`I-Language`, `IR-Build`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   functionType = Target function type entity.
///   name = Parameter name.
///   typePath = Unresolved type path (including `"deduced type"`), or `""` when set via `setTypeEntity`.
///   defaultText = Optional default literal or identifier spelling (empty for none).
///
/// Returns: Created parameter entity id, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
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
/// immutable root = doir.core.builders.createRoot(store).block;
/// immutable fnType = createLookupFunctionType(evaluation, root, root, ecrs.registry.invalidEntity, "f_t", "");
/// immutable parameter = createLookupParameter(evaluation, root, fnType, "a", "i64", "7");
/// assert(parameterAt(store, fnType, 0) == parameter);
/// ---
ecrs.registry.EntityId createLookupParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId functionType, const(char)[] name, const(char)[] typePath, const(char)[] defaultText) {
	if (!checkMutationAllowed(evaluation, site, functionType) || evaluation.strings is null) return ecrs.registry.invalidEntity;
	immutable parameter = doir.core.evaluation.createEntity(evaluation, site);
	if (parameter == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!attachOptionalName(evaluation, parameter, name)
		|| !setOwned(evaluation, parameter, doir.core.components.ast.Parent([functionType]))
		|| !addOwnedFlags(evaluation, parameter, doir.core.components.ast.Flags.Valueless))
		return ecrs.registry.invalidEntity;
	if (typePath.length > 0 && !attachLookupType(evaluation, parameter, typePath))
		return ecrs.registry.invalidEntity;
	if (defaultText.length > 0) {
		doir.core.components.ast.ConstantVal litVal;
		if (doir.core.syntax.parser.parseLiteral(defaultText, *evaluation.strings, litVal)) {
			if (!setOwned(evaluation, parameter, litVal) || !addOwnedFlags(evaluation, parameter, doir.core.components.ast.Flags.Comptime))
				return ecrs.registry.invalidEntity;
		} else {
			immutable defId = internRequired(evaluation, defaultText);
			if (defId == doir.core.strings.refused || !setOwned(evaluation, parameter, doir.core.components.ast.LookupValue(defId)))
				return ecrs.registry.invalidEntity;
		}
	}
	auto inputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, functionType);
	if (inputs is null || !fp.dynarray.pushBack(inputs.related, parameter)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, functionType)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.storeMutations;
	return parameter;
}

/// Replaces any `LookupTypeOf` on `target` with direct `TypeOf([typeEntity])` (for inline function types or `compiler.error_type`, `S-Error`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   target = Target declaration or parameter entity.
///   typeEntity = Concrete type entity (such as an in-place function type or `compiler.error_type`).
///
/// Returns: `target` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable target = ecrs.context.addEntity(store), ty = ecrs.context.addEntity(store);
/// assert(setTypeEntity(evaluation, target, target, ty) == target);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, target).type == ty);
/// ---
ecrs.registry.EntityId setTypeEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ecrs.registry.EntityId typeEntity) {
	if (!checkMutationAllowed(evaluation, site, target) || typeEntity == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(*evaluation.store, target))
		cast(void) ecrs.context.removeComponent!(doir.core.components.ast.LookupTypeOf)(*evaluation.store, target);
	if (!setOwned(evaluation, target, doir.core.components.ast.TypeOf([typeEntity])))
		return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return target;
}

/// Attaches `SourceAnnotation`, `SourceLocationValue`, and relative `SourceSpan` onto `target` from byte range `[byteStart, byteEnd)` inside `cstRoot`'s `SyntaxSource` (`AT-Source`, `I-Language`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for freeze checks.
///   target = Target entity id.
///   cstRoot = CST root entity carrying `SyntaxSource`.
///   byteStart = Inclusive start byte offset relative to `cstRoot`'s source text.
///   byteEnd = Exclusive end byte offset relative to `cstRoot`'s source text.
///
/// Returns: `target` on success, or `invalidEntity` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.source;
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = ecrs.context.addEntity(store), decl = ecrs.context.addEntity(store);
/// ecrs.context.setComponent!(doir.core.components.types.SyntaxSource)(store, root, doir.core.components.types.SyntaxSource(doir.core.strings.intern(strings, "a.doirp"), doir.core.strings.intern(strings, "x := 1\ny := 2\n")));
/// assert(setSourceSpan(evaluation, decl, decl, root, 7, 13) == decl);
/// assert(ecrs.context.getComponent!(doir.core.components.source.SourceAnnotation)(store, decl).location.start.line == 2);
/// ---
ecrs.registry.EntityId setSourceSpan(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ecrs.registry.EntityId cstRoot, size_t byteStart, size_t byteEnd) {
	if (!checkMutationAllowed(evaluation, site, target) || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const source = ecrs.context.findComponent!(doir.core.components.types.SyntaxSource)(*evaluation.store, cstRoot);
	if (source is null) return target;
	const text = source.text != doir.core.strings.unnamed ? doir.core.strings.text(*evaluation.strings, source.text) : "";
	immutable clampedStart = byteStart <= text.length ? byteStart : text.length;
	immutable validEnd = byteEnd >= clampedStart && byteEnd <= text.length;
	immutable clampedEnd = validEnd ? byteEnd : clampedStart;
	immutable startLc = computeLineColumn(text, clampedStart, source.baseLine, source.baseColumn);
	immutable endPos = clampedEnd > clampedStart ? clampedEnd - 1 : clampedStart;
	immutable endLc = computeLineColumn(text, endPos, source.baseLine, source.baseColumn);
	const fileName = source.file != doir.core.strings.unnamed ? doir.core.strings.text(*evaluation.strings, source.file) : "";
	if (!setOwned(evaluation, target, doir.core.components.source.SourceAnnotation(diagnose.LineColumnRange(fileName, startLc, endLc))))
		return ecrs.registry.invalidEntity;
	immutable absStart = source.baseByteOffset + clampedStart;
	immutable absEnd = source.baseByteOffset + clampedEnd;
	if (!setOwned(evaluation, target, doir.core.components.types.SourceLocationValue(source.file, absStart, absEnd, startLc.line, startLc.column)))
		return ecrs.registry.invalidEntity;
	size_t parentAbsStart = 0;
	if (const par = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, target))
		if (const parLoc = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, par.parent))
			parentAbsStart = parLoc.startByte;
	immutable relOff = absStart >= parentAbsStart ? cast(uint) (absStart - parentAbsStart) : 0u;
	if (!setOwned(evaluation, target, doir.core.components.source.SourceSpan(relOff, cast(uint) (absEnd - absStart))))
		return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	return target;
}

// wrapper: C-ABI hook forwarding to `syntaxChildAt`
/// Package-internal Level-0 `compiler.builder.syntax_child_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSyntaxChildAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	return indexedHook!syntaxChildAt(host, arguments, count, result);
}

/// Package-internal Level-0 `compiler.builder.syntax_text` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSyntaxTextHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.integer || args[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable id = syntaxText(*evaluation, args[0].entity, cast(size_t) args[1].bits, cast(size_t) args[2].bits);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], id.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.string_equal` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStringEqualHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null) return doir.core.host.HookResult.pending;
	immutable eq = bytesOf(*evaluation, args[0]) == bytesOf(*evaluation, args[1]);
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], eq ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.string_concat` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStringConcatHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || evaluation.strings is null) return doir.core.host.HookResult.pending;
	auto joined = fp.string.joined(bytesOf(*evaluation, args[0]), bytesOf(*evaluation, args[1]));
	if (joined.isNull) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	scope(exit) fp.string.free(joined.get);
	immutable id = internRequired(*evaluation, fp.string.slice(joined.get));
	if (id == doir.core.strings.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], id.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.string_from_u64` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStringFromU64Hook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.integer || evaluation.strings is null)
		return doir.core.host.HookResult.pending;
	char[24] digits;
	size_t pos = digits.length;
	ulong remaining = args[0].bits;
	do {
		digits[--pos] = cast(char) ('0' + (remaining % 10));
		remaining /= 10;
	} while (remaining != 0);
	immutable id = internRequired(*evaluation, digits[pos .. $]);
	if (id == doir.core.strings.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], id.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.string_length` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStringLengthHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || args is null) return doir.core.host.HookResult.pending;
	const text = bytesOf(*evaluation, args[0]);
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], text.length, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.string_byte_at` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderStringByteAtHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	const text = bytesOf(*evaluation, args[0]);
	immutable index = cast(size_t) args[1].bits;
	immutable byteValue = index < text.length ? cast(ulong) cast(ubyte) text[index] : 0UL;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], byteValue, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.builder.create_lookup_call` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupCallHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 5 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupCall(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3]), bytesOf(*evaluation, args[4])), result);
}

/// Package-internal Level-0 `compiler.builder.append_lookup_argument` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderAppendLookupArgumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(appendLookupArgument(*evaluation, site, args[0].entity, bytesOf(*evaluation, args[1])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_reference` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupReferenceHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 5 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupReference(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3]), bytesOf(*evaluation, args[4])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_literal` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupLiteralHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 5 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupLiteral(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3]), bytesOf(*evaluation, args[4])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_block` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupBlockHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupBlock(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_valueless` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupValuelessHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupValueless(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_function_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupFunctionTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupFunctionType(*evaluation, site, args[0].entity, args[1].entity, bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3])), result);
}

/// Package-internal Level-0 `compiler.builder.create_lookup_parameter` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderCreateLookupParameterHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(createLookupParameter(*evaluation, site, args[0].entity, bytesOf(*evaluation, args[1]), bytesOf(*evaluation, args[2]), bytesOf(*evaluation, args[3])), result);
}

/// Package-internal Level-0 `compiler.builder.set_type_entity` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSetTypeEntityHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity || args[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(setTypeEntity(*evaluation, site, args[0].entity, args[1].entity), result);
}

/// Package-internal Level-0 `compiler.builder.set_source_span` hook.
package(doir.core) extern(C) doir.core.host.HookResult builderSetSourceSpanHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 4 || args is null || args[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| args[2].kind != doir.core.components.semantics.ComptimeKind.integer
		|| args[3].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	return entityAnswer(setSourceSpan(*evaluation, site, args[0].entity, args[1].entity, cast(size_t) args[2].bits, cast(size_t) args[3].bits), result);
}

/// Package-internal Level-0 `compiler.builder.parse_peg_cst` hook (`P-Full` only).
package(doir.core) extern(C) doir.core.host.HookResult builderParsePegCstHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* args, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || args is null) return doir.core.host.HookResult.pending;
	if (evaluation.parsePegCstHook is null) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "I-Language: compiler.builder.parse_peg_cst requires the full DOIR compiler (P-Full)", "build with full `doir` rather than standalone `doir-core`");
		return doir.core.host.HookResult.failed;
	}
	const pegSource = bytesOf(*evaluation, args[0]);
	const input = bytesOf(*evaluation, args[1]);
	immutable root = evaluation.parsePegCstHook(evaluation.parsePegCstContext, *evaluation, site, pegSource, input);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	return entityAnswer(root, result);
}


// --- helpers -----------------------------------------------------------------

/// Package-internal entity mapping pair used while cloning detached function bodies (`FP-Bind`, `IR-Clone`).
package(doir.core) struct ClonePair {
	ecrs.registry.EntityId source; /// Original source entity id.
	ecrs.registry.EntityId clone; /// Replacement target entity id.
}

/// Deep-clones all statements of `sourceBlock` into freshly created `targetBlock` while remapping entities via `substitutions` (`FP-Bind`, `IR-Clone`).
package(doir.core) bool cloneDetachedBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceBlock, ecrs.registry.EntityId targetBlock, const(ClonePair)[] substitutions) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, sourceBlock)) return false;
	if (!ensureOwnedBlock(evaluation, targetBlock)) return false;
	fp.dynarray.DynamicArray!ClonePair map;
	scope(exit) fp.dynarray.free(map);
	foreach (pair; substitutions)
		if (!fp.dynarray.pushBack(map, pair)) {
			evaluation.refused = true;
			return false;
		}
	immutable startIdx = fp.dynarray.size(map);
	if (!fp.dynarray.pushBack(map, ClonePair(sourceBlock, targetBlock))) {
		evaluation.refused = true;
		return false;
	}
	immutable childCount = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, sourceBlock).related);
	foreach (i; 0 .. childCount) {
		immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, sourceBlock).related[i];
		if (allocateDetachedCloneSubtree(evaluation, site, child, targetBlock, map, 1) == ecrs.registry.invalidEntity)
			return false;
	}
	auto pairs = fp.dynarray.slice(map);
	foreach (i; startIdx + 1 .. pairs.length)
		if (!copyClonedComponents(evaluation, pairs[i].source, pairs[i].clone, pairs, CloneRoot.child))
			return false;
	return true;
}

private doir.core.evaluation.Evaluation* evaluationOf(void* host) @trusted {
	assert(host !is null, "Level-0 builder hook called without an evaluation");
	return cast(doir.core.evaluation.Evaluation*) host;
}

private const(char)[] bytesOf(ref const doir.core.evaluation.Evaluation evaluation, doir.core.components.semantics.Comptime value) {
	if (value.kind != doir.core.components.semantics.ComptimeKind.bytes || evaluation.strings is null) return null;
	immutable id = doir.core.strings.StringId(cast(uint) value.bits);
	if (id == doir.core.strings.unnamed || id == doir.core.strings.refused) return null;
	return doir.core.strings.text(*evaluation.strings, id);
}

private doir.core.host.HookResult entityAnswer(ecrs.registry.EntityId entity, doir.core.components.semantics.Comptime* result) @trusted {
	if (entity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult scopeHook(alias builderFn)(void* host, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return entityAnswer(builderFn(*evaluation, site, arguments[0].entity, arguments[1].entity, bytesOf(*evaluation, arguments[2])), result);
}

private doir.core.host.HookResult indexedHook(alias queryFn)(void* host, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (!doir.core.evaluation.recordRead(*evaluation, arguments[0].entity)) return doir.core.host.HookResult.failed;
	immutable entity = queryFn(*evaluation.store, arguments[0].entity, cast(size_t) arguments[1].bits);
	if (entity != ecrs.registry.invalidEntity && !doir.core.evaluation.recordRead(*evaluation, entity))
		return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

private bool isWithinRewriteScope(ref const ecrs.context.Context store, ecrs.registry.EntityId target, ecrs.registry.EntityId scopeRoot) {
	ecrs.registry.EntityId cursor = target;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (cursor == scopeRoot) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
	}
	return false;
}

private bool checkMutationAllowed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	if (evaluation.readOnlyIr) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: `compiler.builder` mutations are forbidden inside a read-only check or query", "perform IR mutations inside a lowering pass or mutable build phase");
		return false;
	}
	if (target == ecrs.registry.invalidEntity) return false;
	immutable targetRoot = doir.core.modifiers.rootOf(*evaluation.store, target);
	if (evaluation.rewriteRoot != ecrs.registry.invalidEntity) {
		if (!isWithinRewriteScope(*evaluation.store, target, evaluation.rewriteRoot) && targetRoot != ecrs.registry.invalidEntity) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: `compiler.builder` cannot mutate an entity outside the active rewrite scope", "only mutate entities inside the level or block being lowered");
			return false;
		}
		return true;
	}
	if (targetRoot != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*evaluation.store, targetRoot)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: `compiler.builder` cannot mutate a frozen level or imported module", "mutate only unfrozen declarations in the active level");
		return false;
	}
	return true;
}

private bool setOwned(C)(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, C value) {
	alias Mutable = std.traits.Unqual!C;
	Mutable mutableValue = value;
	if (!ecrs.context.setComponent!Mutable(*evaluation.store, entity, mutableValue) || !doir.core.evaluation.wrote!Mutable(evaluation, entity)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private doir.core.strings.StringId internRequired(ref doir.core.evaluation.Evaluation evaluation, const(char)[] text) {
	if (evaluation.strings is null) return doir.core.strings.refused;
	immutable id = doir.core.strings.intern(*evaluation.strings, text);
	if (id == doir.core.strings.refused) evaluation.refused = true;
	return id;
}

private bool attachLookupType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] typePath) {
	immutable typeId = internRequired(evaluation, typePath.length > 0 ? typePath : "_");
	if (typeId == doir.core.strings.refused) return false;
	return setOwned(evaluation, entity, doir.core.components.ast.LookupTypeOf(typeId));
}

private diagnose.LineColumn computeLineColumn(const(char)[] text, size_t offset, uint baseLine, uint baseColumn) {
	size_t line = baseLine == 0 ? 1 : baseLine;
	size_t column = baseColumn == 0 ? 1 : baseColumn;
	immutable limit = offset <= text.length ? offset : text.length;
	for (size_t i = 0; i < limit; ++i) {
		if (text[i] == '\n') {
			++line;
			column = 1;
		} else if (text[i] == '\r') {
			if (i + 1 < limit && text[i + 1] == '\n') ++i;
			++line;
			column = 1;
		} else {
			++column;
		}
	}
	return diagnose.LineColumn(line, column);
}

private bool ensureOwnedBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (ecrs.context.ensureComponent!(doir.core.components.ast.Block)(*evaluation.store, entity) is null
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, entity)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private bool addOwnedFlags(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ulong flags) {
	if (!doir.core.builders.addFlags(*evaluation.store, entity, flags)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, entity)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private bool attachOptionalName(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] name) {
	if (name.length == 0 || name == "_" || evaluation.strings is null) return true;
	immutable id = doir.core.strings.intern(*evaluation.strings, name);
	if (id == doir.core.strings.refused) {
		evaluation.refused = true;
		return false;
	}
	return setOwned(evaluation, entity, doir.core.components.ast.Name(id));
}

private ecrs.registry.EntityId allocateChild(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, const(char)[] name) {
	if (!checkMutationAllowed(evaluation, site, parent)) return ecrs.registry.invalidEntity;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, parent)) return ecrs.registry.invalidEntity;
	immutable trackUseIndex = beginUseIndexMutation(evaluation);
	immutable entity = doir.core.evaluation.createEntity(evaluation, site);
	if (entity == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!attachOptionalName(evaluation, entity, name) || !insertIntoBlock(evaluation, parent, entity, insertBefore))
		return ecrs.registry.invalidEntity;
	++evaluation.storeMutations;
	if (trackUseIndex) syncUseIndexGenerations(evaluation);
	return entity;
}

private bool insertIntoBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, ecrs.registry.EntityId child, ecrs.registry.EntityId insertBefore) {
	auto store = evaluation.store;
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, parent);
	if (block is null) return false;
	auto existing = fp.dynarray.slice(block.related);
	size_t insertAt = existing.length;
	if (insertBefore != ecrs.registry.invalidEntity) {
		foreach (i, item; existing)
			if (item == insertBefore) {
				insertAt = i;
				break;
			}
	}
	if (!fp.dynarray.pushBack(block.related, child)) {
		evaluation.refused = true;
		return false;
	}
	auto updated = fp.dynarray.slice(block.related);
	for (size_t i = updated.length; i-- > insertAt + 1;)
		updated[i] = updated[i - 1];
	updated[insertAt] = child;
	if (!setOwned(evaluation, child, doir.core.components.ast.Parent([parent]))
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, parent))
		return false;
	if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, parent)) {
		cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, parent);
		++evaluation.nameIndexEpoch;
	}
	return assignLexicalPosition(evaluation, parent, updated, insertAt, child);
}

private bool assignLexicalPosition(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, const(ecrs.registry.EntityId)[] siblings, size_t insertAt, ecrs.registry.EntityId child) {
	if (evaluation.positions is null) return true;
	auto store = evaluation.store;
	doir.core.positions.Position parentPos = doir.core.positions.root;
	if (const pPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, parent))
		parentPos = pPos.at;
	doir.core.positions.Position before = doir.core.positions.end;
	if (insertAt > 0) {
		if (const prevPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, siblings[insertAt - 1]))
			before = prevPos.at;
	}
	doir.core.positions.Position after = doir.core.positions.end;
	if (insertAt + 1 < siblings.length) {
		if (const nextPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, siblings[insertAt + 1]))
			after = nextPos.at;
	}
	immutable pos = doir.core.positions.between(*evaluation.positions, parentPos, before, after);
	if (pos == doir.core.positions.refused) {
		evaluation.refused = true;
		return false;
	}
	return setOwned(evaluation, child, doir.core.components.source.LexicalPosition(pos));
}

private bool detachFromBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockEntity, ecrs.registry.EntityId statement) {
	auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*evaluation.store, blockEntity);
	if (block is null) return false;
	auto items = fp.dynarray.slice(block.related);
	size_t found = items.length;
	foreach (i, item; items)
		if (item == statement) {
			found = i;
			break;
		}
	if (found == items.length) return false;
	for (size_t i = found; i + 1 < items.length; ++i)
		items[i] = items[i + 1];
	cast(void) fp.dynarray.removeLast(block.related);
	if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*evaluation.store, blockEntity)) {
		cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*evaluation.store, blockEntity);
		++evaluation.nameIndexEpoch;
	}
	return doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, blockEntity);
}

private ecrs.registry.EntityId remapClone(const(ClonePair)[] map, ecrs.registry.EntityId entity) {
	foreach (pair; map)
		if (pair.source == entity) return pair.clone;
	return entity;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
private ecrs.registry.EntityId allocateDetachedCloneSubtree(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId source, ecrs.registry.EntityId parent, ref fp.dynarray.DynamicArray!ClonePair map, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return ecrs.registry.invalidEntity;
	immutable clone = doir.core.evaluation.createEntity(evaluation, site);
	if (clone == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	auto parentBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*evaluation.store, parent);
	if (parentBlock is null || !fp.dynarray.pushBack(parentBlock.related, clone)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!setOwned(evaluation, clone, doir.core.components.ast.Parent([parent]))
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, parent))
		return ecrs.registry.invalidEntity;
	if (!fp.dynarray.pushBack(map, ClonePair(source, clone))) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, source)) {
		if (!ensureOwnedBlock(evaluation, clone)) return ecrs.registry.invalidEntity;
		immutable childCount = fp.dynarray.size(block.related);
		foreach (i; 0 .. childCount) {
			immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, source).related[i];
			if (allocateDetachedCloneSubtree(evaluation, site, child, clone, map, depth + 1) == ecrs.registry.invalidEntity)
				return ecrs.registry.invalidEntity;
		}
	}
	return clone;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
private ecrs.registry.EntityId allocateCloneSubtree(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId source, ecrs.registry.EntityId parent, ecrs.registry.EntityId insertBefore, ref fp.dynarray.DynamicArray!ClonePair map, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return ecrs.registry.invalidEntity;
	immutable clone = allocateChild(evaluation, site, parent, insertBefore, null);
	if (clone == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!fp.dynarray.pushBack(map, ClonePair(source, clone))) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, source)) {
		if (!ensureOwnedBlock(evaluation, clone)) return ecrs.registry.invalidEntity;
		immutable childCount = fp.dynarray.size(block.related);
		foreach (i; 0 .. childCount) {
			immutable child = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, source).related[i];
			if (allocateCloneSubtree(evaluation, site, child, clone, ecrs.registry.invalidEntity, map, depth + 1) == ecrs.registry.invalidEntity)
				return ecrs.registry.invalidEntity;
		}
	}
	return clone;
}

private enum CloneRoot : ubyte { child, root }

private bool copyClonedComponents(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId source, ecrs.registry.EntityId clone, const(ClonePair)[] map, CloneRoot role) {
	auto store = evaluation.store;
	if (role != CloneRoot.root) {
		if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, source))
			if (!setOwned(evaluation, clone, *name)) return false;
	}
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, source))
		if (!setOwned(evaluation, clone, doir.core.components.ast.TypeOf([remapClone(map, typeOf.type)]))) return false;
	if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, source))
		if (!setOwned(evaluation, clone, doir.core.components.ast.Alias([remapClone(map, alias_.target)]))) return false;
	if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, source))
		if (!setOwned(evaluation, clone, doir.core.components.ast.Call([remapClone(map, call.callee)]))) return false;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, source)) {
		auto outInputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*store, clone);
		if (outInputs is null) { evaluation.refused = true; return false; }
		foreach (item; fp.dynarray.slice(inputs.related))
			if (!fp.dynarray.pushBack(outInputs.related, remapClone(map, item))) { evaluation.refused = true; return false; }
		if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, clone)) { evaluation.refused = true; return false; }
	}
	if (const constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, source))
		if (!setOwned(evaluation, clone, *constant)) return false;
	if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, source))
		if (!setOwned(evaluation, clone, *flags)) return false;
	return copyClonedExtraComponents(evaluation, source, clone, map);
}

private bool copyClonedExtraComponents(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId source, ecrs.registry.EntityId clone, const(ClonePair)[] map) {
	auto store = evaluation.store;
	if (const comptime = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, source)) {
		doir.core.components.semantics.Comptime copy = *comptime;
		copy.entity = remapClone(map, copy.entity);
		if (!setOwned(evaluation, clone, copy)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, source))
		if (!setOwned(evaluation, clone, doir.core.components.semantics.Runtime.init)) return false;
	if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, source)) {
		immutable hasType = ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(*store, source);
		immutable isPlaceholder = evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, lookup.name) == "_";
		if (!hasType || isPlaceholder)
			if (!setOwned(evaluation, clone, *lookup)) return false;
	}
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, source)) {
		if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, source))
			if (!setOwned(evaluation, clone, *lookup)) return false;
	}
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Alias)(*store, source)) {
		if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, source))
			if (!setOwned(evaluation, clone, *lookup)) return false;
		if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*store, source))
			if (!setOwned(evaluation, clone, *lookup)) return false;
	}
	if (!ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*store, source)) {
		if (const lookupInputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, source)) {
			auto outLookup = ecrs.context.ensureComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, clone);
			if (outLookup is null) { evaluation.refused = true; return false; }
			foreach (nameId; fp.dynarray.slice(lookupInputs.names))
				if (!fp.dynarray.pushBack(outLookup.names, nameId)) { evaluation.refused = true; return false; }
			if (!doir.core.evaluation.wrote!(doir.core.components.ast.LookupFunctionInputs)(evaluation, clone)) { evaluation.refused = true; return false; }
		}
	}
	if (const location = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*store, source))
		if (!setOwned(evaluation, clone, *location)) return false;
	if (const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, source)) {
		auto outExtra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, clone);
		if (outExtra is null) { evaluation.refused = true; return false; }
		foreach (label; fp.dynarray.slice(extra.related))
			if (!fp.dynarray.pushBack(outExtra.related, remapClone(map, label))) { evaluation.refused = true; return false; }
		if (!doir.core.evaluation.wrote!(doir.core.components.lowering.ExtraSuccessor)(evaluation, clone)) { evaluation.refused = true; return false; }
	}
	return true;
}

private bool beginUseIndexMutation(ref doir.core.evaluation.Evaluation evaluation) {
	if (isUseIndexCurrent(evaluation)) return true;
	evaluation.useIndex.valid = false;
	return false;
}

private void syncUseIndexGenerations(ref doir.core.evaluation.Evaluation evaluation) {
	auto store = evaluation.store;
	immutable callId = ecrs.registry.componentId!(doir.core.components.ast.Call)();
	immutable inputsId = ecrs.registry.componentId!(doir.core.components.ast.FunctionInputs)();
	immutable parentId = ecrs.registry.componentId!(doir.core.components.ast.Parent)();
	evaluation.useIndex.syncedCallGen = callId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, callId);
	evaluation.useIndex.syncedInputsGen = inputsId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, inputsId);
	evaluation.useIndex.syncedParentGen = parentId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, parentId);
	evaluation.useIndex.syncedEntityCount = ecrs.context.entityCount(*store);
}

private bool isUseIndexCurrent(ref const doir.core.evaluation.Evaluation evaluation) {
	if (!evaluation.useIndex.valid) return false;
	auto store = evaluation.store;
	immutable callId = ecrs.registry.componentId!(doir.core.components.ast.Call)();
	immutable inputsId = ecrs.registry.componentId!(doir.core.components.ast.FunctionInputs)();
	immutable parentId = ecrs.registry.componentId!(doir.core.components.ast.Parent)();
	immutable callGen = callId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, callId);
	immutable inputsGen = inputsId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, inputsId);
	immutable parentGen = parentId == fp.pointer.notFound ? 0 : ecrs.context.generation(*store, parentId);
	return evaluation.useIndex.syncedCallGen == callGen
		&& evaluation.useIndex.syncedInputsGen == inputsGen
		&& evaluation.useIndex.syncedParentGen == parentGen
		&& evaluation.useIndex.syncedEntityCount == ecrs.context.entityCount(*store);
}

private bool ensureUseListCapacity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	immutable needed = cast(size_t) target + 1;
	immutable current = fp.dynarray.size(evaluation.useIndex.lists);
	if (needed <= current) return true;
	if (fp.dynarray.growToSize(evaluation.useIndex.lists, needed) is null) {
		evaluation.refused = true;
		return false;
	}
	foreach (i; current .. needed)
		evaluation.useIndex.lists[i] = doir.core.evaluation.UseList.init;
	return true;
}

private void addUseEdge(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ecrs.registry.EntityId user) {
	if (target == ecrs.registry.invalidEntity || user == ecrs.registry.invalidEntity) return;
	if (!ensureUseListCapacity(evaluation, target)) {
		evaluation.useIndex.valid = false;
		return;
	}
	auto list = &evaluation.useIndex.lists[cast(size_t) target];
	foreach (ref entry; fp.dynarray.slice(list.items)) {
		if (entry.user == user) {
			++entry.count;
			return;
		}
	}
	if (!fp.dynarray.pushBack(list.items, doir.core.evaluation.UseEntry(user, 1))) {
		evaluation.refused = true;
		evaluation.useIndex.valid = false;
	}
}

private void removeUseEdge(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ecrs.registry.EntityId user) {
	if (target == ecrs.registry.invalidEntity || user == ecrs.registry.invalidEntity) return;
	immutable slotIndex = cast(size_t) target;
	if (slotIndex >= fp.dynarray.size(evaluation.useIndex.lists)) return;
	auto list = &evaluation.useIndex.lists[slotIndex];
	auto items = fp.dynarray.slice(list.items);
	foreach (i, ref entry; items) {
		if (entry.user != user) continue;
		if (entry.count > 1) {
			--entry.count;
			return;
		}
		if (i + 1 < items.length) list.items[i] = items[$ - 1];
		fp.dynarray.removeLast(list.items);
		return;
	}
}

private void detachCallFromUseIndex(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return;
	removeUseEdge(evaluation, call.callee, statement);
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement))
		foreach (argument; fp.dynarray.slice(inputs.related))
			removeUseEdge(evaluation, argument, statement);
}

private bool ensureUseIndex(ref doir.core.evaluation.Evaluation evaluation) {
	if (isUseIndexCurrent(evaluation)) return true;
	auto store = evaluation.store;
	foreach (ref list; fp.dynarray.slice(evaluation.useIndex.lists))
		fp.dynarray.clear(list.items);
	evaluation.useIndex.valid = true;
	immutable callId = ecrs.registry.componentId!(doir.core.components.ast.Call)();
	if (auto storage = callId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, callId)) {
		foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
			if (owner == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*store, owner)) continue;
			const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, owner);
			if (call !is null) addUseEdge(evaluation, call.callee, owner);
			if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, owner))
				foreach (argument; fp.dynarray.slice(inputs.related))
					addUseEdge(evaluation, argument, owner);
			if (evaluation.refused) {
				evaluation.useIndex.valid = false;
				return false;
			}
		}
	}
	syncUseIndexGenerations(evaluation);
	return evaluation.useIndex.valid;
}

private size_t rewriteCallUses(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId owner, ecrs.registry.EntityId oldEntity, ecrs.registry.EntityId newEntity) {
	auto store = evaluation.store;
	size_t replaced = 0;
	if (const existingCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, owner)) {
		if (existingCall.callee == oldEntity) {
			auto call = ecrs.context.findForWriting!(doir.core.components.ast.Call)(*store, owner);
			call.callee = newEntity;
			if (!doir.core.evaluation.wrote!(doir.core.components.ast.Call)(evaluation, owner)) {
				evaluation.refused = true;
				return fp.pointer.notFound;
			}
			removeUseEdge(evaluation, oldEntity, owner);
			addUseEdge(evaluation, newEntity, owner);
			++replaced;
		}
	}
	if (const existingInputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, owner)) {
		bool hasOld = false;
		foreach (argument; fp.dynarray.slice(existingInputs.related)) {
			if (argument == oldEntity) {
				hasOld = true;
				break;
			}
		}
		if (hasOld) {
			auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*store, owner);
			foreach (ref argument; fp.dynarray.slice(inputs.related)) {
				if (argument != oldEntity) continue;
				argument = newEntity;
				removeUseEdge(evaluation, oldEntity, owner);
				addUseEdge(evaluation, newEntity, owner);
				++replaced;
			}
			if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, owner)) {
				evaluation.refused = true;
				return fp.pointer.notFound;
			}
		}
	}
	return replaced;
}


// --- tests -------------------------------------------------------------------

@system unittest { // programmatic IR construction, clone_block internal remapping, move/remove, and M-Freeze enforcement (IR-Build, IR-Clone, CFG-Edge)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable root = doir.core.builders.createRoot(store).block;
	immutable u64Type = ecrs.context.addEntity(store);
	immutable addFn = ecrs.context.addEntity(store);
	immutable srcBlock = createBlock(evaluation, root, root, ecrs.registry.invalidEntity, "src");
	immutable litA = createIntegerConstant(evaluation, root, srcBlock, ecrs.registry.invalidEntity, u64Type, 10);
	immutable litB = createIntegerConstant(evaluation, root, srcBlock, ecrs.registry.invalidEntity, u64Type, 20);
	immutable call = createCall(evaluation, root, srcBlock, ecrs.registry.invalidEntity, u64Type, addFn);
	assert(appendArgument(evaluation, root, call, litA) == call, "appends first argument");
	assert(appendArgument(evaluation, root, call, litB) == call, "appends second argument");
	assert(addExtraSuccessor(evaluation, root, call, litA) == call, "adds extra CFG successor");

	// Deep clone remaps internal arguments & extra successors while keeping external callee/types intact.
	immutable cloned = cloneBlock(evaluation, root, srcBlock, root, srcBlock);
	assert(cloned != ecrs.registry.invalidEntity, "clones block");
	assert(statementAt(store, root, 0) == cloned, "insertBefore placed clone ahead of srcBlock");
	immutable clonedLitA = statementAt(store, cloned, 0);
	immutable clonedLitB = statementAt(store, cloned, 1);
	immutable clonedCall = statementAt(store, cloned, 2);
	assert(clonedLitA != litA, "cloned constant is fresh entity");
	assert(argumentAt(store, clonedCall, 0) == clonedLitA, "cloned call remaps internal arg 0");
	assert(argumentAt(store, clonedCall, 1) == clonedLitB, "cloned call remaps internal arg 1");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Call)(store, clonedCall).callee == addFn, "cloned call keeps external callee");
	assert(extraSuccessorAt(store, clonedCall, 0) == clonedLitA, "cloned extra successor remaps internal entity");

	// Lexical positions strictly order cloned ahead of srcBlock (C-Order).
	immutable clonedPos = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, cloned).at;
	immutable srcPos = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, srcBlock).at;
	assert(doir.core.positions.compare(positions, clonedPos, srcPos) < 0, "cloned block precedes srcBlock in lexical order");

	// Read-only mode blocks mutations with M-Freeze.
	evaluation.readOnlyIr = true;
	assert(createBlock(evaluation, root, root, ecrs.registry.invalidEntity, "bad") == ecrs.registry.invalidEntity, "readOnlyIr refuses builder mutation");
	assert(fp.dynarray.size(evaluation.diagnostics) > 0, "readOnlyIr records M-Freeze diagnostic");
}

@system unittest { // incremental def-use index tracks duplicate operands, callee/arg rewrites, statement removal, reportDiagnostic, and verifyIr (IR-Build, IR-Invariants)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable root = doir.core.builders.createRoot(store).block;
	immutable u64Type = ecrs.context.addEntity(store);
	immutable fnA = ecrs.context.addEntity(store);
	immutable fnB = ecrs.context.addEntity(store);
	immutable firstValue = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, 1);
	immutable secondValue = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, 2);
	immutable c1 = createCall(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, fnA);
	assert(appendArgument(evaluation, root, c1, firstValue) == c1, "appends first value");
	assert(appendArgument(evaluation, root, c1, firstValue) == c1, "appends duplicate value");
	assert(useCount(evaluation, firstValue) == 1, "deduplicates call using firstValue twice");
	assert(useAt(evaluation, firstValue, 0) == c1, "useAt returns c1");
	assert(useCount(evaluation, fnA) == 1, "tracks callee uses");

	// Replacing one of two duplicate arguments keeps c1 in firstValue's use list and adds it to secondValue's.
	assert(replaceArgument(evaluation, root, c1, 0, secondValue) == c1, "replaces arg 0 with secondValue");
	assert(useCount(evaluation, firstValue) == 1, "firstValue still used by arg 1");
	assert(useCount(evaluation, secondValue) == 1, "secondValue now used by arg 0");

	// Replacing the second occurrence removes c1 from firstValue's use list.
	assert(replaceArgument(evaluation, root, c1, 1, secondValue) == c1, "replaces arg 1 with secondValue");
	assert(useCount(evaluation, firstValue) == 0, "firstValue has zero uses left");
	assert(useCount(evaluation, secondValue) == 1, "secondValue still lists c1 once");

	// replaceUses rewrites callees as well as arguments in O(uses).
	assert(replaceUses(evaluation, root, secondValue, firstValue) == 2, "rewrites both arg occurrences to firstValue");
	assert(useCount(evaluation, secondValue) == 0, "secondValue cleared after replaceUses");
	assert(useCount(evaluation, firstValue) == 1, "firstValue regains c1");
	assert(replaceCallee(evaluation, root, c1, fnB) == c1, "replaces callee incrementally");
	assert(useCount(evaluation, fnA) == 0, "old callee use count cleared");
	assert(useCount(evaluation, fnB) == 1, "new callee use count updated");
	assert(verifyIr(evaluation, root, root), "well-formed builder block verifies");

	// Removing the call detaches all of its uses.
	assert(removeStatement(evaluation, root, root, c1), "removes c1");
	assert(useCount(evaluation, firstValue) == 0, "removed call detaches arg uses");
	assert(useCount(evaluation, fnB) == 0, "removed call detaches callee uses");
	assert(reportDiagnostic(evaluation, root, 1, "warning text", "hint text", firstValue) == firstValue, "reports Level-0 diagnostic");
	assert(fp.dynarray.size(evaluation.diagnostics) == 1, "diagnostic recorded");
}

@system unittest { // direct store Call additions invalidate stale useIndex before subsequent createCall + replaceUses
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable root = doir.core.builders.createRoot(store).block;
	immutable u64Type = ecrs.context.addEntity(store);
	immutable fnA = ecrs.context.addEntity(store);
	immutable firstValue = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, 1);
	immutable secondValue = createIntegerConstant(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, 2);
	immutable seedCall = createCall(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, fnA);
	assert(appendArgument(evaluation, root, seedCall, firstValue) == seedCall, "seeds initial call");
	assert(useCount(evaluation, firstValue) == 1, "builds and syncs useIndex");

	// Simulate an out-of-builder pass (such as lowering) adding a Call directly to the store.
	immutable directCall = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent(store, directCall, doir.core.components.ast.Parent([root])), "attaches Parent");
	assert(ecrs.context.setComponent(store, directCall, doir.core.components.ast.Call([fnA])), "attaches Call");
	auto directInputs = ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(store, directCall);
	assert(directInputs !is null, "creates FunctionInputs");
	assert(fp.dynarray.pushBack(directInputs.related, firstValue), "records firstValue argument");

	// A subsequent builder mutation must not stamp the stale useIndex as current.
	immutable newCall = createCall(evaluation, root, root, ecrs.registry.invalidEntity, u64Type, fnA);
	assert(newCall != ecrs.registry.invalidEntity, "creates call while useIndex is stale");
	assert(appendArgument(evaluation, root, newCall, secondValue) == newCall, "appends arg while useIndex is stale");
	assert(replaceUses(evaluation, root, firstValue, secondValue) == 2, "rebuilds useIndex and rewrites both calls");
	assert(argumentAt(store, directCall, 0) == secondValue, "directCall operand was rewritten");
}
