/// The builders that write the parser's components (`doir.core.components.ast`) into the libECRS store, one call per declaration form of `doir.peg`.
/// The parser resolves no names: a name it reads becomes a `Lookup*` component holding the interned path, which name resolution replaces with the entity-valued component it stands for.
///
/// A refused allocation is reported through each builder's result: `false`, `invalidEntity`, or a `BlockBuilder` whose `block` is `invalidEntity`.
/// The entity being built may then hold some of its components, but no block gains a declaration that `pushDeclaration` could not finish.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.core.components.ast;
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto six = pushConstant(root, doir.core.strings.intern(strings, "six"), doir.core.strings.intern(strings, "std.u8"), doir.core.components.ast.integerConstant(6));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, six).integerValue == 6);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, six).parent == root.block);
/// ---
module doir.core.builders;

static import doir.core.components.ast;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- builders ----------------------------------------------------------------

/// A cursor over one block being filled: every `push` call appends a declaration to it.
struct BlockBuilder {
	ecrs.context.Context* store = null; /// The store the block lives in.
	ecrs.registry.EntityId block = ecrs.registry.invalidEntity; /// The block entity.
}


/// Adds `flags` to entity `e`'s flag set, adding the set if it has none.
/// The parser uses it for `export` and the `inline`, `flatten` and `tail` call prefixes.
/// Returns false if the store refused the set, leaving `e` as it was.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   flags = The flag bitmask.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(addFlags(store, entity, doir.core.components.ast.Flags.Export));
/// assert(addFlags(store, entity, doir.core.components.ast.Flags.Tail));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Tail));
/// ---
bool addFlags(ref ecrs.context.Context store, ecrs.registry.EntityId entity, ulong flags) {
	assert(entity != ecrs.registry.invalidEntity, "building on no entity");
	auto set = ecrs.context.ensureComponent!(doir.core.components.ast.Flags)(store, entity);
	if (set is null) return false;
	set.flags |= flags;
	assert((ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags & flags) == flags, "flags that did not stick");
	return true;
}

/// Starts a file's root block, a fresh entity with an empty `Block` and no `Parent`.
/// On a refused allocation its `block` is `invalidEntity`, and `store` gains no entity with a `Block`: at most an orphan with no components, if its removal is refused too.
///
/// Params:
///   store = The ECRS entity store.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, root.block));
/// ---
BlockBuilder createRoot(ref ecrs.context.Context store) {
	immutable entity = ecrs.context.addEntity(store);
	if (entity == ecrs.registry.invalidEntity) return BlockBuilder.init;
	if (ecrs.context.addComponent!(doir.core.components.ast.Block)(store, entity) !is null) {
		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, entity), "a root with a parent (WF-Par)");
		return BlockBuilder(&store, entity);
	}
	cast(void) ecrs.context.removeEntity(store, entity); // if refused, an orphan nothing reaches
	return BlockBuilder.init;
}

/// Appends a fresh declaration to `b`'s block, with `Name` unless `name` is `unnamed` (a `_` declaration) and `Parent` set to the block (`WF-Par`).
/// Every `pushX` is this followed by `attachX`.
/// On a refused allocation returns `invalidEntity`, leaving the block as it was.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto entity = pushDeclaration(root, doir.core.strings.unnamed);
/// assert(!ecrs.context.hasComponent!(doir.core.components.ast.Name)(store, entity));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related[0] == entity);
/// ---
ecrs.registry.EntityId pushDeclaration(ref BlockBuilder builder, doir.core.strings.StringId name) {
	assert(builder.store !is null, "pushing onto something that is not a block");
	assert(builder.block != ecrs.registry.invalidEntity, "pushing onto something that is not a block");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(*builder.store, builder.block), "pushing onto something that is not a block");

	auto store = builder.store;
	immutable entity = ecrs.context.addEntity(*store);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if ((name == doir.core.strings.unnamed || ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, entity, doir.core.components.ast.Name(name)))
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, entity, doir.core.components.ast.Parent([builder.block]))
		&& fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, builder.block).related, entity)) {
		assert(*fp.dynarray.back(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, builder.block).related) == entity, "a declaration missing from the end of its block");
		assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(*store, entity).parent == builder.block, "a declaration under another parent (WF-Par)");
		return entity;
	}
	cast(void) ecrs.context.removeEntity(*store, entity); // if refused, an orphan nothing reaches
	return ecrs.registry.invalidEntity;
}

// wrapper: picks the component a type named or given by entity sets, for callers generic over both
/// Gives `e` its declared type: a name to resolve, or an entity already known, such as a function type written in place.
/// Returns false if the store refused it, leaving `e` as it was.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(setType(store, entity, doir.core.strings.StringId(0)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(store, entity).name == doir.core.strings.StringId(0));
/// ---
bool setType(ref ecrs.context.Context store, ecrs.registry.EntityId entity, doir.core.strings.StringId type) {
	assert(entity != ecrs.registry.invalidEntity, "building on no entity");
	immutable set = ecrs.context.setComponent!(doir.core.components.ast.LookupTypeOf)(store, entity, doir.core.components.ast.LookupTypeOf(type));
	assert(!set || ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(store, entity).name == type, "a type name that did not stick");
	return set;
}

// wrapper: as above
/// Ditto
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on allocation refusal.
bool setType(ref ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId type) {
	assert(entity != ecrs.registry.invalidEntity, "a type that is no entity");
	assert(type != ecrs.registry.invalidEntity, "a type that is no entity");

	immutable set = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, entity, doir.core.components.ast.TypeOf([type]));
	assert(!set || ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, entity).related[0] == type, "a type that did not stick");
	return set;
}


// --- values ------------------------------------------------------------------

/// Makes `e` the literal `six : std.u8 = 6`, `Comptime` from the start (`C-Constant`).
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///   value = The value to record or inspect.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachConstant(store, entity, doir.core.strings.StringId(0), doir.core.components.ast.integerConstant(6)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, entity).integerValue == 6);
/// ---
bool attachConstant(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type, doir.core.components.ast.ConstantVal value) {
	immutable attached = setType(store, entity, type) && ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(store, entity, value) && addFlags(store, entity, doir.core.components.ast.Flags.Comptime);
	assert(!attached || ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, entity), "a constant without its value");
	return attached;
}

/// Appends the literal `six : std.u8 = 6` to `b`'s block; see `attachConstant`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///   value = The value to record or inspect.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto entity = pushConstant(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1), doir.core.components.ast.integerConstant(6));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags == doir.core.components.ast.Flags.Comptime);
/// ---
ecrs.registry.EntityId pushConstant(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type, doir.core.components.ast.ConstantVal value) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachConstant(*builder.store, entity, type, value);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` the declaration `x : std.u8` with no value, such as a field, a prototype or a parameter.
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachValueless(store, entity, doir.core.strings.StringId(0)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags == doir.core.components.ast.Flags.Valueless);
/// ---
bool attachValueless(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type) {
	immutable attached = setType(store, entity, type) && addFlags(store, entity, doir.core.components.ast.Flags.Valueless);
	assert(!attached || !ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, entity), "a valueless declaration with a value");
	return attached;
}

/// Appends `x : std.u8`, a declaration with no value, to `b`'s block; see `attachValueless`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto entity = pushValueless(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, entity).flags == doir.core.components.ast.Flags.Valueless);
/// ---
ecrs.registry.EntityId pushValueless(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachValueless(*builder.store, entity, type);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` the declaration `x : T = y`, a value written as a bare name (`A-Bind`).
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///   target = The target entity or name.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachReference(store, entity, doir.core.strings.StringId(0), doir.core.strings.StringId(1)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupValue)(store, entity).name == doir.core.strings.StringId(1));
/// ---
bool attachReference(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type, doir.core.strings.StringId target) {
	assert(target != doir.core.strings.unnamed, "a reference to no name");
	immutable attached = setType(store, entity, type) && ecrs.context.setComponent!(doir.core.components.ast.LookupValue)(store, entity, doir.core.components.ast.LookupValue(target));
	assert(!attached || ecrs.context.getComponent!(doir.core.components.ast.LookupValue)(store, entity).name == target, "a reference that lost its target");
	return attached;
}

/// Appends `x : T = y` to `b`'s block; see `attachReference`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///   target = The target entity or name.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto entity = pushReference(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1), doir.core.strings.StringId(2));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupValue)(store, entity).name == doir.core.strings.StringId(2));
/// ---
ecrs.registry.EntityId pushReference(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type, doir.core.strings.StringId target) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachReference(*builder.store, entity, type, target);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` the call `sum : std.u8 = std.add(a, b)`, its callee and arguments all names (`WF-Arg`).
/// A prefix (`inline`, `flatten`, `tail`) is added with `addFlags`.
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///   callee = The callee entity or name.
///   arguments = The call argument entities or names.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// immutable doir.core.strings.StringId[2] arguments = [doir.core.strings.StringId(2), doir.core.strings.StringId(3)];
/// assert(attachCall(store, entity, doir.core.strings.StringId(0), doir.core.strings.StringId(1), arguments[]));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupCall)(store, entity).name == doir.core.strings.StringId(1));
/// ---
bool attachCall(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type, doir.core.strings.StringId callee, const(doir.core.strings.StringId)[] arguments) {
	if (!setType(store, entity, type) || !ecrs.context.setComponent!(doir.core.components.ast.LookupCall)(store, entity, doir.core.components.ast.LookupCall(callee))) return false;
	auto inputs = ecrs.context.addComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity);
	if (inputs is null) return false;
	foreach (argEntity; arguments)
		if (!fp.dynarray.pushBack(inputs.names, argEntity)) return false;
	assert(fp.dynarray.size(inputs.names) == arguments.length, "a call with another number of arguments");
	return true;
}

/// Appends the call `sum : std.u8 = std.add(a, b)` to `b`'s block; see `attachCall`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///   callee = The callee entity or name.
///   arguments = The call argument entities or names.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// immutable doir.core.strings.StringId[2] arguments = [doir.core.strings.StringId(3), doir.core.strings.StringId(4)];
/// auto entity = pushCall(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1), doir.core.strings.StringId(2), arguments[]);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity).names[1] == doir.core.strings.StringId(4));
/// ---
ecrs.registry.EntityId pushCall(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type, doir.core.strings.StringId callee, const(doir.core.strings.StringId)[] arguments) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachCall(*builder.store, entity, type, callee, arguments);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` the block-valued declaration `then : block = { ... }` or `add : add_t = { ... }`, a block binding or a function body by its resolved type.
/// Returns a builder for its contents.
/// On a refused allocation its `block` is `invalidEntity`, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// auto body_ = attachBlock(store, entity, doir.core.strings.StringId(0));
/// assert(body_.block == entity);
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity));
/// ---
BlockBuilder attachBlock(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type) {
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity), "a second block on one declaration");
	immutable ok = setType(store, entity, type) && ecrs.context.addComponent!(doir.core.components.ast.Block)(store, entity) !is null;
	return ok ? BlockBuilder(&store, entity) : BlockBuilder.init;
}

/// Appends a block-valued declaration to `b`'s block and returns a builder for its contents; see `attachBlock`.
/// On a refused allocation its `block` is `invalidEntity`.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto body_ = pushBlock(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// auto inner = pushValueless(body_, doir.core.strings.StringId(2), doir.core.strings.StringId(3));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, inner).parent == body_.block);
/// ---
BlockBuilder pushBlock(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type) {
	immutable entity = pushDeclaration(builder, name);
	return entity == ecrs.registry.invalidEntity ? BlockBuilder.init : attachBlock(*builder.store, entity, type);
}


// --- types -------------------------------------------------------------------

/// Makes `e` the aggregate type `vec3 : type = { x : f32 ; ... }`, its layout left for the layout queries.
/// Returns a builder for its fields.
/// On a refused allocation its `block` is `invalidEntity`, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// cast(void) attachAggregate(store, entity, doir.core.strings.StringId(0));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, entity).unique == doir.core.components.ast.ReservedUnique.structural);
/// ---
BlockBuilder attachAggregate(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type) {
	immutable ok = attachBlock(store, entity, type).block != ecrs.registry.invalidEntity && ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, entity) !is null;
	return ok ? BlockBuilder(&store, entity) : BlockBuilder.init;
}

/// Appends an aggregate type to `b`'s block and returns a builder for its fields; see `attachAggregate`.
/// On a refused allocation its `block` is `invalidEntity`.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto vec = pushAggregate(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, vec.block).unique == doir.core.components.ast.ReservedUnique.structural);
/// ---
BlockBuilder pushAggregate(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type) {
	immutable entity = pushDeclaration(builder, name);
	return entity == ecrs.registry.invalidEntity ? BlockBuilder.init : attachAggregate(*builder.store, entity, type);
}

/// Makes `e` a builtin type, `type : type = {}` in the builtin block: an empty aggregate carrying its reserved discriminator and `Comptime | AlwaysComptime` (Part I §7, `M-Distinct`).
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///   unique = The type discriminator.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachBuiltinType(store, entity, entity, doir.core.components.ast.ReservedUnique.type));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, entity).type == entity);
/// ---
bool attachBuiltinType(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type, doir.core.components.ast.ReservedUnique unique) {
	assert(unique != doir.core.components.ast.ReservedUnique.structural, "a builtin type's identity outside the reserved ones");
	assert(unique < doir.core.components.ast.ReservedUnique.firstFresh, "a builtin type's identity outside the reserved ones");

	if (attachAggregate(store, entity, type).block == ecrs.registry.invalidEntity) return false;
	ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(store, entity).unique = unique;
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, entity).unique == unique, "a builtin type that lost its identity");
	return addFlags(store, entity, doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime);
}

/// Appends a builtin type to `b`'s block; see `attachBuiltinType`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///   unique = The type discriminator.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto typeEntity = pushBuiltinType(root, doir.core.strings.StringId(0), doir.core.strings.StringId(0), doir.core.components.ast.ReservedUnique.deducedType);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, typeEntity).unique == doir.core.components.ast.ReservedUnique.deducedType);
/// ---
ecrs.registry.EntityId pushBuiltinType(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type, doir.core.components.ast.ReservedUnique unique) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachBuiltinType(*builder.store, entity, type, unique);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` a function type such as `(a: std.u8, b: std.u8) -> std.u8`, with no parameters and no return type yet, for `pushParameter` and `setReturnType` to fill in.
/// Returns false on a refused allocation, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachFunctionType(store, entity, doir.core.strings.StringId(0)));
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity));
/// ---
bool attachFunctionType(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, T type) {
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity), "a second function type on one entity");
	return setType(store, entity, type) && ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, entity) !is null && ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(store, entity) !is null;
}

/// Appends the named function type `add_t : type = (a: std.u8, b: std.u8) -> std.u8` to `b`'s block; see `attachFunctionType`.
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto functionType = pushFunctionType(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, functionType));
/// ---
ecrs.registry.EntityId pushFunctionType(T)(ref BlockBuilder builder, doir.core.strings.StringId name, T type) {
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && attachFunctionType(*builder.store, entity, type);
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// `x : (a: T) -> U = ...`: a function type written in place, the declared type of `owner`, which it takes as its `Parent` (`WF-Par`).
/// Set it as `owner`'s type with `setType`.
/// On a refused allocation returns `invalidEntity`.
///
/// Params:
///   store = The ECRS entity store.
///   owner = The owning entity id.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto declEntity = pushDeclaration(root, doir.core.strings.StringId(0));
/// auto functionType = createFunctionType(store, declEntity, doir.core.strings.StringId(1));
/// assert(setType(store, declEntity, functionType));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, functionType).parent == declEntity);
/// ---
ecrs.registry.EntityId createFunctionType(T)(ref ecrs.context.Context store, ecrs.registry.EntityId owner, T type) {
	assert(owner != ecrs.registry.invalidEntity, "a function type written in place of no declaration");
	immutable entity = ecrs.context.addEntity(store);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (attachInPlaceFunctionType(store, entity, owner, type)) return entity;
	cast(void) ecrs.context.removeEntity(store, entity); // if refused, an orphan nothing reaches
	return ecrs.registry.invalidEntity;
}

/// Makes `e` a function type written in place as `owner`'s type; see `createFunctionType`, which is this on a fresh entity.
/// A reparse uses it to keep the entity's id.
/// Returns false if the store refused it, possibly leaving `e` with some of the components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   owner = The owning entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto owner = ecrs.context.addEntity(store), functionType = ecrs.context.addEntity(store);
/// assert(attachInPlaceFunctionType(store, functionType, owner, doir.core.strings.StringId(1)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, functionType).parent == owner);
/// ---
bool attachInPlaceFunctionType(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId owner, T type) {
	assert(entity != ecrs.registry.invalidEntity, "a function type that owns itself (WF-Par)");
	assert(owner != ecrs.registry.invalidEntity, "a function type that owns itself (WF-Par)");
	assert(entity != owner, "a function type that owns itself (WF-Par)");

	return ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, entity, doir.core.components.ast.Parent([owner])) && attachFunctionType(store, entity, type);
}

/// Appends parameter `name : type` to function type `functionType` (`R-Param`) and returns it, valueless; give it a default with `setDefault`.
/// A deduced parameter passes `deducedTypeName`, interned, as its type.
/// On a refused allocation returns `invalidEntity`, leaving `functionType` as it was.
///
/// Params:
///   store = The ECRS entity store.
///   functionType = The function type entity id.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// assert(attachFunctionType(store, entity, doir.core.strings.StringId(2)));
/// auto argEntity = pushParameter(store, entity, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, entity).related[0] == argEntity);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, argEntity).parent == entity);
/// ---
ecrs.registry.EntityId pushParameter(T)(ref ecrs.context.Context store, ecrs.registry.EntityId functionType, doir.core.strings.StringId name, T type) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, functionType), "a parameter of something that is not a function type (R-Param)");
	immutable entity = ecrs.context.addEntity(store);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (attachParameter(store, entity, functionType, name, type)) return entity;
	cast(void) ecrs.context.removeEntity(store, entity); // if refused, an orphan nothing reaches
	return ecrs.registry.invalidEntity;
}

/// Makes `e` the next parameter of `functionType`; see `pushParameter`, which is this on a fresh entity.
/// A reparse uses it to keep the entity's id.
/// Returns false if the store refused it, leaving `functionType`'s inputs as they were but possibly leaving `e` with some of the components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///   functionType = The function type entity id.
///   name = The interned identifier name.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto functionType = ecrs.context.addEntity(store), parameter = ecrs.context.addEntity(store);
/// assert(attachFunctionType(store, functionType, doir.core.strings.StringId(0)));
/// assert(attachParameter(store, parameter, functionType, doir.core.strings.StringId(1), doir.core.strings.StringId(2)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[0] == parameter);
/// ---
bool attachParameter(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId functionType, doir.core.strings.StringId name, T type) {
	assert(entity != ecrs.registry.invalidEntity, "a parameter of something that is not a function type (R-Param)");
	assert(entity != functionType, "a parameter of something that is not a function type (R-Param)");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, functionType), "a parameter of something that is not a function type (R-Param)");

	immutable attached = (name == doir.core.strings.unnamed || ecrs.context.setComponent!(doir.core.components.ast.Name)(store, entity, doir.core.components.ast.Name(name)))
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, entity, doir.core.components.ast.Parent([functionType]))
		&& attachValueless(store, entity, type)
		&& fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.FunctionInputs)(store, functionType).related, entity);
	assert(!attached || *fp.dynarray.back(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related) == entity, "a parameter missing from the end of its inputs (R-Param)");
	return attached;
}

/// Gives parameter `p` the default `= 5` or `= y` (`F-Default`), replacing its `Valueless`.
/// Returns false if the store refused it, leaving `p` as it was.
///
/// Params:
///   store = The ECRS entity store.
///   parameter = The parameter entity id.
///   value = The value to record or inspect.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto functionType = ecrs.context.addEntity(store);
/// assert(attachFunctionType(store, functionType, doir.core.strings.StringId(2)));
/// auto parameter = pushParameter(store, functionType, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(setDefault(store, parameter, doir.core.components.ast.integerConstant(5)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, parameter).flags == doir.core.components.ast.Flags.Comptime);
/// ---
bool setDefault(ref ecrs.context.Context store, ecrs.registry.EntityId parameter, doir.core.components.ast.ConstantVal value) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, parameter), "a default for something that is not a parameter (F-Default)");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Flags)(store, parameter), "a default for something that is not a parameter (F-Default)");

	if (!ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(store, parameter, value)) return false;
	auto set = &ecrs.context.getForWriting!(doir.core.components.ast.Flags)(store, parameter);
	set.flags = (set.flags & ~doir.core.components.ast.Flags.Valueless) | doir.core.components.ast.Flags.Comptime;
	assert(!(set.flags & doir.core.components.ast.Flags.Valueless), "a parameter with a default that is still valueless");
	return true;
}

/// Ditto
///
/// Params:
///   store = The ECRS entity store.
///   parameter = The parameter entity id.
///   value = The value to record or inspect.
///
/// Returns: True on success, or false on allocation refusal.
bool setDefault(ref ecrs.context.Context store, ecrs.registry.EntityId parameter, doir.core.strings.StringId value) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, parameter), "a default for something that is not a parameter (F-Default)");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Flags)(store, parameter), "a default for something that is not a parameter (F-Default)");

	if (!ecrs.context.setComponent!(doir.core.components.ast.LookupValue)(store, parameter, doir.core.components.ast.LookupValue(value))) return false;
	ecrs.context.getForWriting!(doir.core.components.ast.Flags)(store, parameter).flags &= ~doir.core.components.ast.Flags.Valueless;
	assert(!(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, parameter).flags & doir.core.components.ast.Flags.Valueless), "a parameter with a default that is still valueless");
	return true;
}

// wrapper: picks the component a type named or given by entity sets, for callers generic over both
/// Gives function type `functionType` the return type written after `->`; without one it returns `void`.
/// Returns false if the store refused it, leaving `functionType` as it was.
///
/// Params:
///   store = The ECRS entity store.
///   functionType = The function type entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto functionType = ecrs.context.addEntity(store);
/// assert(attachFunctionType(store, functionType, doir.core.strings.StringId(1)));
/// assert(setReturnType(store, functionType, doir.core.strings.StringId(2)));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionReturn)(store, functionType).name == doir.core.strings.StringId(2));
/// ---
bool setReturnType(ref ecrs.context.Context store, ecrs.registry.EntityId functionType, doir.core.strings.StringId type) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, functionType), "a return type for something that is not a function type");
	return ecrs.context.setComponent!(doir.core.components.ast.LookupFunctionReturn)(store, functionType, doir.core.components.ast.LookupFunctionReturn(type));
}

// wrapper: as above
/// Ditto
///
/// Params:
///   store = The ECRS entity store.
///   functionType = The function type entity id.
///   type = The type reference or entity id.
///
/// Returns: True on success, or false on allocation refusal.
bool setReturnType(ref ecrs.context.Context store, ecrs.registry.EntityId functionType, ecrs.registry.EntityId type) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, functionType), "a return type for something that is not a function type");
	assert(type != ecrs.registry.invalidEntity, "a return type for something that is not a function type");
	assert(type != functionType, "a return type for something that is not a function type");

	return ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(store, functionType, doir.core.components.ast.FunctionReturn([type]));
}


// --- aliases and namespaces --------------------------------------------------

/// Appends the alias `color : alias = vec3` to `b`'s block; it carries no type (`WF-Kind`).
/// Returns `invalidEntity` on a refused allocation.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///   target = The target entity or name.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto entity = pushAlias(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
/// assert(!ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(store, entity));
/// ---
ecrs.registry.EntityId pushAlias(ref BlockBuilder builder, doir.core.strings.StringId name, doir.core.strings.StringId target) {
	assert(target != doir.core.strings.unnamed, "an alias of no name");
	immutable entity = pushDeclaration(builder, name);
	immutable ok = entity != ecrs.registry.invalidEntity && ecrs.context.setComponent!(doir.core.components.ast.LookupAlias)(*builder.store, entity, doir.core.components.ast.LookupAlias(target));
	return ok ? entity : ecrs.registry.invalidEntity;
}

/// Makes `e` the namespace `math : namespace = { ... }`, which carries no type (`WF-Kind`).
/// Returns a builder for its contents.
/// On a refused allocation its `block` is `invalidEntity`, `e` then holding some of its components.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto entity = ecrs.context.addEntity(store);
/// auto math = attachNamespace(store, entity);
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, math.block).flags == doir.core.components.ast.Flags.Namespace);
/// ---
BlockBuilder attachNamespace(ref ecrs.context.Context store, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "building on no entity");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity), "a namespace over a declaration that has a block");
	immutable ok = addFlags(store, entity, doir.core.components.ast.Flags.Namespace) && ecrs.context.addComponent!(doir.core.components.ast.Block)(store, entity) !is null;
	return ok ? BlockBuilder(&store, entity) : BlockBuilder.init;
}

/// Appends a namespace to `b`'s block and returns a builder for its contents; see `attachNamespace`.
/// Reopening one is another call with the same name (`R-Merge`).
/// On a refused allocation its `block` is `invalidEntity`.
///
/// Params:
///   builder = The block or declaration builder.
///   name = The interned identifier name.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = createRoot(store);
/// auto math = pushNamespace(root, doir.core.strings.StringId(0));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, math.block).parent == root.block);
/// ---
BlockBuilder pushNamespace(ref BlockBuilder builder, doir.core.strings.StringId name) {
	immutable entity = pushDeclaration(builder, name);
	return entity == ecrs.registry.invalidEntity ? BlockBuilder.init : attachNamespace(*builder.store, entity);
}


@system unittest {
	static import doir.core.strings;
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	// identity : type = (T: deduced type, value: T) -> T ; id : identity
	auto root = createRoot(store);
	auto functionType = pushFunctionType(root, doir.core.strings.intern(strings, "identity"), doir.core.strings.intern(strings, "type"));
	auto typeEntity = pushParameter(store, functionType, doir.core.strings.intern(strings, "T"), doir.core.strings.intern(strings, doir.core.components.ast.deducedTypeName));
	auto value = pushParameter(store, functionType, doir.core.strings.intern(strings, "value"), doir.core.strings.intern(strings, "T"));
	assert(setReturnType(store, functionType, doir.core.strings.intern(strings, "T")), "setReturnType(store, functionType, doir.core.strings.intern(s...");

	const id = pushValueless(root, doir.core.strings.intern(strings, "id"), doir.core.strings.intern(strings, "identity"));
	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[0 .. 2] == [typeEntity, value], "ecrs.context.getComponent!(doir.core.components.ast.FunctionI...");

	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(store, typeEntity).name) == "deduced type", "doir.core.strings.text(strings, ecrs.context.getComponent!(do...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related[0 .. 2] == [functionType, id], "ecrs.context.getComponent!(doir.core.components.ast.Block)(st...");


	// Attaching to a declared entity matches pushing the same form.
	auto later = pushDeclaration(root, doir.core.strings.intern(strings, "later"));
	const inner = attachBlock(store, later, doir.core.strings.intern(strings, "block"));
	assert(inner.block == later, "inner.block == later");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related[2] == later, "ecrs.context.getComponent!(doir.core.components.ast.Block)(st...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(store, later).name == doir.core.strings.intern(strings, "block"), "ecrs.context.getComponent!(doir.core.components.ast.LookupTyp...");


	// Renumbering rewrites every entity-valued component (E-Remap).
	assert(ecrs.context.swapEntities(store, functionType, value), "ecrs.context.swapEntities(store, functionType, value)");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, functionType).parent == value, "ecrs.context.getComponent!(doir.core.components.ast.Parent)(s...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, value).related[0 .. 2] == [typeEntity, functionType], "ecrs.context.getComponent!(doir.core.components.ast.FunctionI...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related[0] == value, "ecrs.context.getComponent!(doir.core.components.ast.Block)(st...");

	assert(ecrs.context.swapEntities(store, functionType, value), "ecrs.context.swapEntities(store, functionType, value)");


	// Builtin types are distinct by discriminator, deduced type included.
	auto builtin = createRoot(store);
	auto type = pushBuiltinType(builtin, doir.core.strings.intern(strings, "type"), doir.core.strings.intern(strings, "type"), doir.core.components.ast.ReservedUnique.type);
	auto deduced = pushBuiltinType(builtin, doir.core.strings.intern(strings, "deduced_type"), doir.core.strings.intern(strings, "type"), doir.core.components.ast.ReservedUnique.deducedType);
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, type).unique != ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(store, deduced).unique, "ecrs.context.getComponent!(doir.core.components.ast.TypeDefin...");


	// A `_` parameter has no name; a default replaces Valueless.
	auto anonymous = pushParameter(store, functionType, doir.core.strings.unnamed, doir.core.strings.intern(strings, "std.u8"));
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Name)(store, anonymous), "!ecrs.context.hasComponent!(doir.core.components.ast.Name)(st...");

	assert(setDefault(store, anonymous, doir.core.strings.intern(strings, "zero")), "setDefault(store, anonymous, doir.core.strings.intern(strings...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, anonymous).flags == doir.core.components.ast.Flags.None, "ecrs.context.getComponent!(doir.core.components.ast.Flags)(st...");


	// Types may be given resolved, as entities; a literal default makes the parameter comptime (C-Constant, F-Default).
	auto typed = pushValueless(root, doir.core.strings.intern(strings, "typed"), type);
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, typed).type == type, "ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(s...");

	assert(setReturnType(store, functionType, type), "setReturnType(store, functionType, type)");

	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionReturn)(store, functionType).type == type, "ecrs.context.getComponent!(doir.core.components.ast.FunctionR...");

	auto five = pushParameter(store, functionType, doir.core.strings.intern(strings, "five"), doir.core.strings.intern(strings, "std.u8"));
	assert(setDefault(store, five, doir.core.components.ast.integerConstant(5)), "setDefault(store, five, doir.core.components.ast.integerConst...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, five).flags == doir.core.components.ast.Flags.Comptime, "ecrs.context.getComponent!(doir.core.components.ast.Flags)(st...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, five).integerValue == 5, "ecrs.context.getComponent!(doir.core.components.ast.ConstantV...");


	// Aliases and namespaces carry no type (WF-Kind); a namespace's contents go in its own block.
	auto color = pushAlias(root, doir.core.strings.intern(strings, "color"), doir.core.strings.intern(strings, "vec3"));
	assert(ecrs.context.getComponent!(doir.core.components.ast.LookupAlias)(store, color).name == doir.core.strings.intern(strings, "vec3"), "ecrs.context.getComponent!(doir.core.components.ast.LookupAli...");

	assert(!ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(store, color), "!ecrs.context.hasComponent!(doir.core.components.ast.LookupTy...");

	auto math = pushNamespace(root, doir.core.strings.intern(strings, "math"));
	auto pi = pushValueless(math, doir.core.strings.intern(strings, "pi"), doir.core.strings.intern(strings, "std.f64"));
	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, math.block).flags == doir.core.components.ast.Flags.Namespace, "ecrs.context.getComponent!(doir.core.components.ast.Flags)(st...");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, pi).parent == math.block, "ecrs.context.getComponent!(doir.core.components.ast.Parent)(s...");

	assert(!ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(store, math.block), "!ecrs.context.hasComponent!(doir.core.components.ast.LookupTy...");


	// A refused allocation is reported, and leaves the block or the function type without the declaration.
	static import fp.dynarray;
	bool refusedOnce = false;
	foreach (nameCount; 0 .. 8) {
		immutable declarations = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related);
		immutable parameters = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related);
		auto previous = fp.testing.limitAllocations(nameCount);
		immutable defaultEntity = pushDeclaration(root, doir.core.strings.intern(strings, "refused"));
		immutable parameter = pushParameter(store, functionType, doir.core.strings.intern(strings, "refused"), doir.core.strings.intern(strings, "std.u8"));
		fp.testing.restoreAllocator(previous);
		assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root.block).related) == declarations + (defaultEntity != ecrs.registry.invalidEntity), "fp.dynarray.size(ecrs.context.getComponent!(doir.core.compone...");

		assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related) == parameters + (parameter != ecrs.registry.invalidEntity), "fp.dynarray.size(ecrs.context.getComponent!(doir.core.compone...");

		refusedOnce |= defaultEntity == ecrs.registry.invalidEntity || parameter == ecrs.registry.invalidEntity;
	}
	assert(refusedOnce, "refusedOnce");


	// A refused root leaves at most an orphan without a `Block`, when its removal is refused too.
	for (size_t nameCount = 0;; ++nameCount) {
		assert(nameCount < 100, "n < 100");

		auto fresh = ecrs.context.create();
		scope(exit) ecrs.context.free(fresh);
		auto previous = fp.testing.limitAllocations(nameCount);
		const made = createRoot(fresh);
		fp.testing.restoreAllocator(previous);
		if (made.block != ecrs.registry.invalidEntity) break;
		assert(made.store is null, "made.store is null");

		assert(ecrs.context.entityCount(fresh) <= 1 || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(fresh, 1), "ecrs.context.entityCount(fresh) <= 1 || !ecrs.context.hasComp...");

	}
}
