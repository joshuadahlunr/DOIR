/// The rules `tests/doir_check.py` checks by walking a file's tree, as queries over the store (`roadmap.md` Phase 3): `WF-Term`, a block or body ends with a terminator call; `WF-Order`, a value is not read above the line that binds it; `D-Return`, a `_` destination does not receive a `_` return; `B-Tail`, a tail call sits in a function body and ends its block; `L-Scan`, `L-Sema` and `L-Bind`, the calls that shape the tower or name its checks and passes sit at level scope; and, for a program, `L-Entry`, its root ends with a terminator.
///
/// A block's checks are a system over every block (`BlockChecks`), which the engine runs as one memoized query per block, in no order (`L-Sema`; `doir.schedules.runSystem`), so an edit re-runs the checks of the blocks whose entities it changed, and a reused memo reports its diagnostics again (`doir.query.report`).
/// Checking after an edit visits only the blocks the edit reached, and those whose checks report diagnostics.
/// What `doir_check` passes down its recursion, whether a block runs and which outer names it may read, is a query of its own (`ContextOf`), each block's derived from its parent's.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import diagnose;
/// static import doir.query;
/// static import doir.source;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// engine.diagnostics = &manager;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "y : T = std.copy(T, v)\nv : T = 5\n") == 0);
/// assert(check(engine, file));
/// assert(fp.dynarray.size(manager.diagnostics) == 1); // WF-Order
/// ---
module doir.checks;

static import diagnose;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.parser;
static import doir.names;
static import doir.query;
static import doir.schedules;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.sorting;
static import std.typecons;

@nogc nothrow:


// --- declarations ------------------------------------------------------------

// Calls a block ends with (`WF-Term`), qualified or not.
private static immutable string[8] terminators = ["std.return", "std.block_result", "std.halt", "return", "block_result", "halt", "compiler.return", "compiler.block_result"];

// How to fix a `WF-Term` error, for a block or the program's root.
private enum terminatorHint = "end it with a call that leaves it: `std.return` to return from a function, `std.block_result` to give the block its value, `std.halt`, or a tail call, as in `_ : _ = std.return(result)`";

// Types whose names are not values, so they may be read above their declaration; a label may be named before it is placed (B-Label).
private static immutable string[4] nonValueTypes = ["type", "namespace", "alias", "std.label"];

// Types whose block value is not a function body.
private static immutable string[3] blockTypes = ["block", "namespace", "type"];

// Calls that shape the tower or name its checks and passes without running, each with its rule (`L-Scan`, `L-Sema`, `L-Bind`).
private struct LevelCall { string callee, rule; }
private static immutable LevelCall[6] levelCalls = [
	LevelCall("compiler.levels.make", "L-Scan"),
	LevelCall("compiler.levels.this_file", "L-Scan"),
	LevelCall("compiler.levels.lower_to", "L-Scan"),
	LevelCall("compiler.levels.bundle", "L-Scan"),
	LevelCall("compiler.levels.check", "L-Sema"),
	LevelCall("compiler.levels.bind_pass", "L-Bind"),
];

// A declaration as `doir_check` sees it.
private struct Decl {
	ecrs.registry.EntityId entity;
	doir.core.strings.StringId name; // `unnamed` for `_`
	const(char)[] typeName; // `function` for a function type written in place; empty for none
	bool complete; // it has a type and a value, as the declarations `doir_check` walks do
	bool isFunction, isValue;
}

private const(char)[] nameText(ref doir.query.QueryEngine engine, doir.core.strings.StringId id) {
	assert(engine.strings !is null, "naming with no strings");
	assert(id != doir.core.strings.refused, "the text of a name that was never interned");
	return id == doir.core.strings.unnamed ? "_" : doir.core.strings.text(*engine.strings, id);
}

private bool functionType(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	return entity != ecrs.registry.invalidEntity
		&& ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*engine.store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*engine.store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*engine.store, entity);
}

// The function type `e` declares: written in place as its type, or its value.
private ecrs.registry.EntityId ownFunctionType(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "the function type of no declaration");
	if (!ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(*engine.store, entity))
		if (auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*engine.store, entity))
			if (functionType(engine, type.type)) return type.type;
	return functionType(engine, entity) ? entity : ecrs.registry.invalidEntity;
}

private bool among(const(char)[] word, const(string)[] words) {
	foreach (walk; words) {
		if (walk == word) return true;
	}
	return false;
}

private Decl declOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	auto store = engine.store;
	Decl declaration = Decl(entity);
	if (auto count = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity)) declaration.name = count.value;
	immutable inPlace = ownFunctionType(engine, entity) != ecrs.registry.invalidEntity && !functionType(engine, entity);
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	// The parser writes `namespace` as a flag, not a type it looks up.
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace)) declaration.typeName = "namespace";
	else if (inPlace) declaration.typeName = "function";
	else if (auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, entity)) declaration.typeName = nameText(engine, target.name);
	else if (ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, entity)) declaration.typeName = "alias";
	immutable valueless = flags !is null && (flags.flags & doir.core.components.ast.Flags.Valueless);
	declaration.complete = declaration.typeName.length && !valueless;
	immutable block = ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity);
	declaration.isFunction = ownFunctionType(engine, entity) != ecrs.registry.invalidEntity || (block && !among(declaration.typeName, blockTypes[]));
	declaration.isValue = !declaration.isFunction && !among(declaration.typeName, nonValueTypes[]);
	assert(!(declaration.isFunction && declaration.isValue), "a declaration both a function and a plain value");
	assert(!declaration.complete || declaration.typeName.length, "a complete declaration with no type");
	return declaration;
}

private const(ecrs.registry.EntityId)[] entriesOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block) {
	auto second = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, block);
	return second is null ? null : fp.dynarray.slice(second.related);
}

// The complete declarations of `block`, as an fp dynarray, reading each; null on refusal.
private std.typecons.Nullable!(fp.dynarray.DynamicArray!Decl) declarationsOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block) {
	assert(block != ecrs.registry.invalidEntity, "the declarations of no block");
	fp.dynarray.DynamicArray!Decl out_;
	if (!doir.query.read(engine, block)) return typeof(return).init;
	foreach (entity; entriesOf(engine, block)) {
		if (!doir.query.read(engine, entity)) {
			fp.dynarray.free(out_);
			return typeof(return).init;
		}
		const declaration = declOf(engine, entity);
		if (declaration.complete && !fp.dynarray.pushBack(out_, declaration)) {
			fp.dynarray.free(out_);
			return typeof(return).init;
		}
	}
	assert(fp.dynarray.size(out_) <= entriesOf(engine, block).length, "more declarations than the block has entries");
	return std.typecons.nullable(out_);
}

// The index of the first complete declaration of `decls` named `name`, or `fp.pointer.notFound`.
private size_t indexOf(const(Decl)[] decls, doir.core.strings.StringId name) {
	assert(decls.length < fp.pointer.allocationRefused, "an index that could read as a sentinel");
	if (name == doir.core.strings.unnamed) return fp.pointer.notFound;
	foreach (i, ref declaration; decls) {
		if (declaration.name == name) return i;
	}
	return fp.pointer.notFound;
}

// Calls `f` with each name `d`'s value reads, not descending into blocks: callee, arguments, a reference's target, and a function type's parameters and return.
private bool forEachRead(alias f)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	auto store = engine.store;
	bool each(doir.core.strings.StringId id) {
		return id == doir.core.strings.unnamed || nameText(engine, id) == "_" || f(id);
	}
	if (auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, entity)) {
		if (!each(call.name)) return false;
		if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, entity))
			foreach (first; fp.dynarray.slice(inputs.names)) {
				if (!each(first)) return false;
			}
	}
	if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entity)) {
		if (!each(value.name)) return false;
	}
	if (auto first = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*store, entity)) {
		if (!each(first.name)) return false;
	}
	if (functionType(engine, entity)) {
		foreach (parentEntity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, entity).related)) {
			if (auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, parentEntity)) {
				if (!each(target.name)) return false;
			}
			if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, parentEntity)) {
				if (!each(value.name)) return false;
			}
		}
		if (auto record = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, entity)) {
			if (!each(record.name)) return false;
		}
	}
	return true;
}

// The names `e`'s value passes as call arguments or reads plainly: where a block binding it names is executed.
private bool forEachArgument(alias f)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	auto store = engine.store;
	if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, entity))
		foreach (first; fp.dynarray.slice(inputs.names)) {
			if (!f(first)) return false;
		}
	if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entity)) {
		if (!f(value.name)) return false;
	}
	return true;
}


// --- the walk's context ------------------------------------------------------

private enum : ubyte { executed = 1, ordered = 2, inFunction = 4, levelScope = 8 }

/// Where a block sits in the walk `doir_check` makes: whether it runs, whether its reads are ordered, whether a function body encloses it, whether it is at level scope, and, for a block spliced into its parent, the parent whose bindings it may read and the index past which they are not yet bound.
struct Context {
	mixin ecrs.relation.Relates!"outer";
	uint deadline; /// The parent's declarations from this index on are bound after the block runs.
	ubyte flags; /// Of `executed`, `ordered`, `inFunction` and `levelScope`.
}

// Where one entry of a block sits, as `ChildContexts` lists them; `spliced` makes the block its `outer`.
private struct Placement {
	uint deadline;
	ubyte flags;
	bool spliced;
}

private struct Placements {
	fp.dynarray.DynamicArray!Placement items; // one per entry of the block, in order
}

// A name passed as an argument by the declaration at `index`, for finding a block binding's first use.
private struct Use {
	doir.core.strings.StringId name;
	uint index;
}

private size_t indexOfEntity(const(ecrs.registry.EntityId)[] entries, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "the index of no entity");
	foreach (i, entry; entries) {
		if (entry == entity) return i;
	}
	return fp.pointer.notFound;
}

// The index of `e` among `block`'s entries, found by its order key, or `fp.pointer.notFound`.
private size_t entryIndex(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, ecrs.registry.EntityId entity) {
	auto entries = entriesOf(engine, block);
	auto at = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*engine.store, entity);
	if (at !is null) {
		size_t low = 0, high = entries.length;
		while (low < high) {
			immutable middle = (low + high) / 2;
			auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*engine.store, entries[middle]);
			if (key is null) break;
			if (doir.core.positions.compare(engine.positions, key.at, at.at) < 0) low = middle + 1;
			else high = middle;
		}
		if (low < entries.length && entries[low] == entity) return low;
	}
	immutable found = indexOfEntity(entries, entity);
	assert(found == fp.pointer.notFound || entries[found] == entity, "an entry index naming another entry");
	return found;
}

// The contexts of every entry of a block, computed together so a block with many children reads its declarations once, not once per child.
private struct ChildContexts {
	alias Key = ecrs.relation.Relation!1;
	alias Value = Placements;

	static Placements compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow @trusted {
		immutable parent = key.related[0];
		auto outerContext = doir.query.query!ContextOf(engine, ContextOf.Key([parent]));
		if (outerContext is null) return Placements.init;
		immutable parentEntity = *outerContext;
		const foundDecls = declarationsOf(engine, parent);
		bool refused = foundDecls.isNull;
		auto decls = refused ? fp.dynarray.DynamicArray!Decl.init : foundDecls.get;
		scope(exit) fp.dynarray.free(decls);
		fp.dynarray.DynamicArray!Use uses;
		scope(exit) fp.dynarray.free(uses);
		foreach (i, ref other; fp.dynarray.slice(decls)) {
			if (refused) break;
			cast(void) forEachArgument!((id) {
				refused = !fp.dynarray.pushBack(uses, Use(id, cast(uint) i));
				return !refused;
			})(engine, other.entity);
		}
		Placements out_;
		if (!refused) {
			std.algorithm.sorting.sort!((ref first, ref second) => first.name.value != second.name.value ? first.name.value < second.name.value : first.index < second.index)(fp.dynarray.slice(uses));
			immutable count = entriesOf(engine, parent).length;
			refused = count && !fp.dynarray.reserve(out_.items, count);
		}
		if (refused) {
			fp.lifecycle.endLifetime(out_);
			doir.query.fail(engine);
			return Placements.init;
		}
		immutable inside = parentEntity.flags & inFunction;
		size_t next = 0; // the declarations are the complete entries, in order
		foreach (entity; entriesOf(engine, parent)) {
			uint index = uint.max;
			if (next < fp.dynarray.size(decls) && decls[next].entity == entity) index = cast(uint) next++;
			Placement placed;
			if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*engine.store, entity)) {
				const declaration = declOf(engine, entity);
				if (declaration.isFunction) placed = Placement(0, executed | ordered | inFunction);
				else if (declaration.typeName == "namespace") placed = Placement(index, cast(ubyte) (ordered | inside | (parentEntity.flags & levelScope)), true);
				else {
					immutable runs = (parentEntity.flags & executed) && declaration.typeName != "type";
					immutable ubyte flags = cast(ubyte) ((runs ? executed | ordered : 0) | inside);
					// A block binding runs where it is first passed to a primitive, and reads its parent's bindings as they are there.
					immutable use = firstUse(fp.dynarray.slice(uses), declaration.name);
					placed = use == uint.max ? Placement(0, flags) : Placement(use, flags, true);
				}
			}
			cast(void) fp.dynarray.pushBack(out_.items, placed); // reserved
		}
		assert(next == fp.dynarray.size(decls), "complete declarations out of their block's order");
		assert(fp.dynarray.size(out_.items) == entriesOf(engine, parent).length, "a placement per entry, it is not");
		return out_;
	}
}

// The index of the first declaration passing `name` as an argument, from `uses` sorted by name then index, or `uint.max`.
private uint firstUse(const(Use)[] uses, doir.core.strings.StringId name) {
	if (name == doir.core.strings.unnamed) return uint.max;
	size_t low = 0, high = uses.length;
	while (low < high) {
		immutable middle = (low + high) / 2;
		if (uses[middle].name.value < name.value) low = middle + 1;
		else high = middle;
	}
	assert(low == 0 || uses[low - 1].name.value < name.value, "a search that stopped past its name; are the uses sorted?");
	if (low < uses.length && uses[low].name == name) return uses[low].index;
	return uint.max;
}

/// The query of a block's `Context`, keyed by the block: a file's root runs, ordered, at level scope, and every other block's comes from its parent's, as `doir_check.check_block` passes it down.
struct ContextOf {
	alias Key = ecrs.relation.Relation!1; /// The block: a file's root, or a block-valued declaration.
	alias Value = Context; /// Where it sits.

	/// Computes it; a refused allocation fails the query, as `doir.query.fail` does.
	///
	/// Params:
	///   engine = Input `engine`.
	///   key = Input `key`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import doir.query;
	/// static import doir.source;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// engine.strings = &strings;
	/// immutable file = doir.source.addFile(engine, strings, "a.doir");
	/// cast(void) doir.source.commit(engine, strings, file, "x : T = 1\n");
	/// assert(doir.query.query!ContextOf(engine, ContextOf.Key([doir.source.rootOf(engine, file)])).flags == 15 - 4);
	/// ---
	static Context compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		immutable entry = key.related[0];
		auto store = engine.store;
		if (!doir.query.read(engine, entry)) return Context.init;
		if (ecrs.context.hasComponent!(doir.components.source.InFile)(*store, entry)) return Context([ecrs.registry.invalidEntity], 0, executed | ordered | levelScope);
		const parentOf = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entry);
		if (parentOf is null) return Context.init;
		immutable parent = parentOf.parent;
		auto placements = doir.query.query!ChildContexts(engine, ChildContexts.Key([parent]));
		if (placements is null || !doir.query.read(engine, parent)) return Context.init;
		immutable i = entryIndex(engine, parent, entry);
		if (i == fp.pointer.notFound || i >= fp.dynarray.size(placements.items)) return Context.init;
		immutable placed = placements.items[i];
		return Context([placed.spliced ? parent : ecrs.registry.invalidEntity], placed.deadline, placed.flags);
	}
}




// --- resolution --------------------------------------------------------------

// The declaration `name`'s dotted segments reach from block `start`, through namespaces but the last; `ecrs.registry.invalidEntity` if none.
private ecrs.registry.EntityId lookupPath(ref doir.query.QueryEngine engine, ecrs.registry.EntityId start, const(char)[] name) {
	assert(start != ecrs.registry.invalidEntity, "looking up nothing, or from no block");
	assert(name.length > 0, "looking up nothing, or from no block");
	ecrs.registry.EntityId at = start;
	for (;;) {
		size_t dot = 0;
		while (dot < name.length && name[dot] != '.') ++dot;
		immutable id = doir.core.strings.find(*engine.strings, name[0 .. dot]);
		if (id == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
		immutable next = doir.names.entryNamed(engine, at, id);
		if (next == ecrs.registry.invalidEntity || dot == name.length) return next;
		if (!doir.query.read(engine, next)) return ecrs.registry.invalidEntity;
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, next);
		if (flags is null || !(flags.flags & doir.core.components.ast.Flags.Namespace)) return ecrs.registry.invalidEntity;
		at = next;
		name = name[dot + 1 .. $];
	}
}

// `name` looked up from block `from` in each enclosing namespace, innermost first, then the file's root (R-Unqual, as `doir_check` approximates it).
private ecrs.registry.EntityId resolve(ref doir.query.QueryEngine engine, ecrs.registry.EntityId from, const(char)[] name) {
	auto store = engine.store;
	size_t climbed = 0;
	for (ecrs.registry.EntityId at = from; at != ecrs.registry.invalidEntity;) {
		// Parents nest no deeper than the parser builds, so a longer climb is a cycle of parents (WF-Par).
		assert(++climbed <= doir.core.limits.maxNesting + 2, "a chain of parents deeper than any parse, or a cycle (WF-Par)");
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, at);
		immutable scope_ = ecrs.context.hasComponent!(doir.components.source.InFile)(*store, at) || (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace));
		if (scope_) {
			immutable found = lookupPath(engine, at, name);
			if (found != ecrs.registry.invalidEntity) return found;
		}
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		at = parent is null ? ecrs.registry.invalidEntity : parent.parent;
	}
	return ecrs.registry.invalidEntity;
}

// The function type a call to `callee` from `from` calls: the declaration's own, or that of the type it is declared with.
private ecrs.registry.EntityId signatureOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId from, const(char)[] callee) {
	immutable target = resolve(engine, from, callee);
	if (target == ecrs.registry.invalidEntity || !doir.query.read(engine, target)) return ecrs.registry.invalidEntity;
	immutable own = ownFunctionType(engine, target);
	if (own != ecrs.registry.invalidEntity) return own;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*engine.store, target);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*engine.store, target);
	if (type is null || parent is null) return ecrs.registry.invalidEntity;
	immutable named = resolve(engine, parent.parent, nameText(engine, type.name));
	if (named == ecrs.registry.invalidEntity || !doir.query.read(engine, named)) return ecrs.registry.invalidEntity;
	return ownFunctionType(engine, named);
}


// --- the checks --------------------------------------------------------------

// Whether `block`'s last entry calls a terminator, or is a tail call (`WF-Term`, B-Tail).
private bool endsWithTerminator(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block) {
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(*engine.store, block), "WF-Term asked of a declaration with no block");
	auto entries = entriesOf(engine, block);
	if (entries.length == 0 || !doir.query.read(engine, entries[$ - 1])) return false;
	immutable last = entries[$ - 1];
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, last);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail)) return true;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*engine.store, last);
	return call !is null && among(nameText(engine, call.name), terminators[]);
}


/// Where a block comes in the order checks report in: by file, then in preorder by lexical position (`doir.core.positions`), as `doir_check` walks a file.
struct BlockOrder {
	mixin ecrs.relation.Relates!"root"; /// The root block of the block's file.
	doir.core.positions.Position at; /// The block's position in the file: `positions.root` for the root block, `positions.none` for a declaration with none.
}

// Reports an error at `subject`, joining its message and hint from pieces and freeing them; a refused join fails the running queries.
// False on refusal.
private bool reportJoined(ref doir.query.QueryEngine engine, ecrs.registry.EntityId subject, std.typecons.Nullable!(fp.string.String) message, std.typecons.Nullable!(fp.string.String) hint, const(doir.core.diagnostics.Related)[] related = null) {
	assert(subject != ecrs.registry.invalidEntity, "reporting at no declaration");
	scope(exit) {
		if (!message.isNull) fp.string.free(message.get);
		if (!hint.isNull) fp.string.free(hint.get);
	}
	if (message.isNull || hint.isNull) {
		doir.query.fail(engine);
		return false;
	}
	return doir.query.report(engine, subject, diagnose.Kind.error, fp.string.slice(message.get), fp.string.slice(hint.get), related);
}

private struct DeclSlot {
	size_t index;
	doir.core.strings.StringId name;
}

private struct ByDeclName {
	alias Slot = DeclSlot;
	alias Key = doir.core.strings.StringId;

	@nogc nothrow:
	ref const(Key) keyOf(return ref const Slot slot) const { return slot.name; }
	size_t hash(ref const Key key) const { return key.value * 0x9e37_79b9_7f4a_7c15UL; }
	bool equal(ref const Key first, ref const Key second) const { return first == second; }
}

private struct DeclLookup {
	const(Decl)[] decls;
	fp.hashtable.HashTable!DeclSlot byName;
}

private std.typecons.Nullable!DeclLookup buildDeclLookup(const(Decl)[] decls) {
	DeclLookup lookup;
	lookup.decls = decls;
	if (decls.length <= 16) return std.typecons.nullable(lookup);
	lookup.byName = fp.hashtable.create!DeclSlot();
	if (lookup.byName.isNull) return typeof(return).init;
	foreach (i, ref declaration; decls) {
		if (declaration.name == doir.core.strings.unnamed) continue;
		if (fp.hashtable.find(ByDeclName(), lookup.byName, declaration.name) !is null) continue;
		if (fp.hashtable.insert(ByDeclName(), lookup.byName, DeclSlot(i, declaration.name)) is null) {
			fp.hashtable.free(lookup.byName);
			return typeof(return).init;
		}
	}
	return std.typecons.nullable(lookup);
}

private size_t lookupIndex(ref const DeclLookup lookup, doir.core.strings.StringId name) {
	if (name == doir.core.strings.unnamed) return fp.pointer.notFound;
	if (!lookup.byName.isNull) {
		auto slot = fp.hashtable.find(ByDeclName(), lookup.byName, name);
		return slot is null ? fp.pointer.notFound : slot.index;
	}
	return indexOf(lookup.decls, name);
}

// `WF-Order` for `decls[i]`: each read must be bound earlier in `own` or `outer`.
// Clears `passed` on failure; false on refusal.
private bool checkOrder(ref doir.query.QueryEngine engine, ref const DeclLookup own, ref const DeclLookup outer, size_t i, Context context, bool inNamespace, ref bool passed) {
	const decls = own.decls;
	const outerDecls = outer.decls;
	assert(i < decls.length, "WF-Order asked of a declaration past its block, or a block that does not run in order");
	assert((context.flags & ordered), "WF-Order asked of a declaration past its block, or a block that does not run in order");
	assert(context.deadline <= outerDecls.length || context.outer == ecrs.registry.invalidEntity || context.deadline == uint.max, "deadline past the enclosing block's declarations");
	const declaration = &decls[i];
	return forEachRead!((id) {
		immutable j = lookupIndex(own, id);
		if (j != fp.pointer.notFound) {
			if (j <= i || !decls[j].isValue) return true;
			const name = nameText(engine, id);
			const doir.core.diagnostics.Related[1] bound = [doir.core.diagnostics.Related([decls[j].entity], "it gets its value here, after it is used")];
			passed = false;
			return reportJoined(engine, declaration.entity, fp.string.joined("WF-Order: '", name, "' is used before the declaration that gives it a value"), fp.string.joined("a block runs from top to bottom, so move the declaration of '", name, "' above this statement"), bound[]);
		}
		immutable k = lookupIndex(outer, id);
		if (k == fp.pointer.notFound || !outerDecls[k].isValue || k <= context.deadline) return true;
		const name = nameText(engine, id);
		const doir.core.diagnostics.Related[1] bound = [doir.core.diagnostics.Related([outerDecls[k].entity], inNamespace ? "it gets its value here, after the namespace" : "it gets its value here, after the block runs")];
		passed = false;
		return reportJoined(engine, declaration.entity,
			fp.string.joined("WF-Order: '", name, inNamespace ? "' is used in a namespace before the enclosing block gives it a value" : "' is used in a block that runs before the enclosing block gives it a value"),
			fp.string.joined(inNamespace ? "a namespace binds in source order, so move the declaration of '" : "a spliced block runs where it is called, so move the declaration of '", name, inNamespace ? "' above the namespace" : "' above the statement that runs the block"), bound[]);
	})(engine, declaration.entity);
}

private bool checkDeclaration(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, ref const DeclLookup ownLookup, ref const DeclLookup outerLookup, size_t i, Context context, bool inNamespace, ref bool passed) {
	const decls = ownLookup.decls;
	const declaration = &decls[i];
	// WF-Term is syntactic: a body or block binding ends properly wherever it is declared.
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*engine.store, declaration.entity) && declaration.typeName != "namespace" && declaration.typeName != "type" && !endsWithTerminator(engine, declaration.entity)) {
		passed = false;
		// Messages name no lines: a memo outlives edits that move its declarations, and the annotations are located when reported.
		if (!doir.query.report(engine, declaration.entity, diagnose.Kind.error, "WF-Term: the block's last statement does not say where control goes next", terminatorHint)) return false;
	}
	const called = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*engine.store, declaration.entity);
	// L-Scan, L-Sema, L-Bind: the scan reads these calls before anything runs, so only a file root or namespace may hold them.
	if (called !is null && !(context.flags & levelScope)) {
		const callee = nameText(engine, called.name);
		foreach (ref contextItem; levelCalls) {
			if (callee != contextItem.callee) continue;
			passed = false;
			const doir.core.diagnostics.Related[1] enclosing = [doir.core.diagnostics.Related([block], "this block or function body encloses the call; only a file root or namespace is read without running it")];
			if (!reportJoined(engine, declaration.entity, fp.string.joined(contextItem.rule, ": '", callee, "' is called where the compiler cannot find it without running code"), fp.string.joined("the levels are read from the source before anything runs, so move this call to the file root or into a namespace"), enclosing[])) return false;
		}
	}
	// B-Tail: a tail call returns from the function enclosing it, so it needs one, and ends its block.
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, declaration.entity);
	if (called !is null && flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail)) {
		if (!(context.flags & inFunction)) {
			passed = false;
			if (!doir.query.report(engine, declaration.entity, diagnose.Kind.error, "B-Tail: this tail call is outside every function body, so it has nothing to return from", "move it into a function body, or drop `tail` to make it a plain call")) return false;
		} else if (i + 1 < decls.length) {
			passed = false;
			const doir.core.diagnostics.Related[1] after = [doir.core.diagnostics.Related([decls[i + 1].entity], "this statement follows the tail call, so it never runs")];
			if (!doir.query.report(engine, declaration.entity, diagnose.Kind.error, "B-Tail: this tail call ends its block, but statements follow it", "make the tail call the block's last statement, or drop `tail` to make it a plain call", after[])) return false;
		}
	}
	if ((context.flags & ordered) && !checkOrder(engine, ownLookup, outerLookup, i, context, inNamespace, passed)) return false;
	// D-Return: a `_` destination receiving a `_` return leaves the return type unsolved, control flow included (B-If).
	if (called !is null && declaration.typeName == "_") {
		const callee = nameText(engine, called.name);
		immutable functionType = signatureOf(engine, block, callee);
		const returned = functionType == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*engine.store, functionType);
		if (returned !is null && nameText(engine, returned.name) == "_") {
			passed = false;
			if (!reportJoined(engine, declaration.entity, fp.string.joined("D-Return: this declaration's type cannot be worked out, since both it and the return type of '", callee, "' are `_`"), fp.string.joined("write the type in place of `_`, as in `x : std.u8 = ...`, or give '", callee, "' a return type after its `->`"))) return false;
		}
	}
	return true;
}

/// The checks of each block, as a system the engine runs as one memoized query per block (`doir.schedules.Memo`), in no order (`L-Sema`): `WF-Term` for the blocks its declarations hold, `WF-Order` for the names they read, and `D-Return`, `B-Tail`, `L-Scan`, `L-Sema` and `L-Bind` for their calls.
/// A block passes if none of them reports; their diagnostics go through `doir.query.report`.
struct BlockChecks {
	alias Tag = doir.core.components.ast.Block; /// The domain: every block, a file's root or a block-valued declaration.
	alias Order = BlockOrder; /// The order checks report in.

	/// Where `block` comes in that order.
	///
	/// Params:
	///   engine = Input `engine`.
	///   block = Input `block`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import doir.core.components.ast;
	/// static import doir.query;
	/// static import doir.source;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// immutable file = doir.source.addFile(engine, strings, "a.doir");
	/// cast(void) doir.source.commit(engine, strings, file, "n : namespace = {\n\tx : T = 1\n}\n");
	/// immutable root = doir.source.rootOf(engine, file);
	/// immutable count = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
	/// auto top = BlockChecks.orderOf(engine, root), inner = BlockChecks.orderOf(engine, count);
	/// assert(top.root == root);
	/// assert(inner.root == root);
	/// assert(BlockChecks.compare(engine, top, inner) < 0);
	/// ---
	static BlockOrder orderOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block) @nogc nothrow {
		auto store = engine.store;
		ecrs.registry.EntityId root = block;
		size_t climbed = 0;
		while (!ecrs.context.hasComponent!(doir.components.source.InFile)(*store, root)) {
			assert(++climbed <= doir.core.limits.maxNesting + 2, "a chain of parents deeper than any parse, or a cycle (WF-Par)");
			const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, root);
			if (parent is null) break;
			root = parent.parent;
		}
		if (root == block) return BlockOrder([root], doir.core.positions.root);
		auto at = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, block);
		return BlockOrder([root], at is null ? doir.core.positions.end : at.at);
	}

	/// Compares two blocks' places in the order, as `doir.core.positions.compare` does positions.
	///
	/// Params:
	///   engine = Input `engine`.
	///   first = Input `first`.
	///   second = Input `second`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import doir.query;
	/// static import doir.core.positions;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// immutable first = BlockOrder([1], doir.core.positions.root), second = BlockOrder([2], doir.core.positions.root);
	/// assert(BlockChecks.compare(engine, first, second) < 0);
	/// assert(BlockChecks.compare(engine, first, first) == 0);
	/// ---
	static int compare(ref doir.query.QueryEngine engine, ref const BlockOrder first, ref const BlockOrder second) @nogc nothrow {
		assert(first.root != ecrs.registry.invalidEntity, "ordering a block of no file");
		assert(second.root != ecrs.registry.invalidEntity, "ordering a block of no file");
		if (first.root != second.root) return first.root < second.root ? -1 : 1;
		return doir.core.positions.compare(engine.positions, first.at, second.at);
	}

	/// Checks `block`; a refused allocation fails the query running it, as `doir.query.fail` does.
	///
	/// Params:
	///   engine = Input `engine`.
	///   block = Input `block`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import doir.query;
	/// static import doir.schedules;
	/// static import doir.source;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// engine.strings = &strings;
	/// immutable file = doir.source.addFile(engine, strings, "a.doir");
	/// cast(void) doir.source.commit(engine, strings, file, "f : () -> void = {\n\tx : T = 1\n}\n");
	/// alias Checked = doir.schedules.Memo!BlockChecks;
	/// assert(!*doir.query.query!Checked(engine, Checked.Key([doir.source.rootOf(engine, file)]))); // WF-Term
	/// ---
	static bool run(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block) @nogc nothrow @trusted {
		version(unittest) core.atomic.atomicOp!"+="(checkRuns, 1);
		auto found = doir.query.query!ContextOf(engine, ContextOf.Key([block]));
		if (found is null) return false;
		immutable context = *found;
		const ownResult = declarationsOf(engine, block);
		bool refused = ownResult.isNull;
		auto own = refused ? fp.dynarray.DynamicArray!Decl.init : ownResult.get;
		scope(exit) fp.dynarray.free(own);
		fp.dynarray.DynamicArray!Decl outer;
		scope(exit) fp.dynarray.free(outer);
		if (!refused && context.outer != ecrs.registry.invalidEntity) {
			auto outerResult = declarationsOf(engine, context.outer);
			if (outerResult.isNull) refused = true;
			else {
				outer = outerResult.get;
				outerResult.nullify();
			}
		}
		if (refused) {
			doir.query.fail(engine);
			return false;
		}
		auto decls = fp.dynarray.slice(own);
		DeclLookup ownLookup, outerLookup;
		ownLookup.decls = decls;
		outerLookup.decls = fp.dynarray.slice(outer);
		scope(exit) {
			fp.hashtable.free(ownLookup.byName);
			fp.hashtable.free(outerLookup.byName);
		}
		if (context.flags & ordered) {
			auto builtOwn = buildDeclLookup(decls);
			if (builtOwn.isNull) {
				doir.query.fail(engine);
				return false;
			}
			ownLookup = builtOwn.get;
			builtOwn.nullify();
			if (decls.length > 16) {
				auto builtOuter = buildDeclLookup(fp.dynarray.slice(outer));
				if (builtOuter.isNull) {
					doir.query.fail(engine);
					return false;
				}
				outerLookup = builtOuter.get;
				builtOuter.nullify();
			}
		}
		const blockFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, block);
		immutable inNamespace = blockFlags !is null && (blockFlags.flags & doir.core.components.ast.Flags.Namespace);
		bool passed = true;
		foreach (i; 0 .. decls.length) {
			if (!checkDeclaration(engine, block, ownLookup, outerLookup, i, context, inNamespace, passed)) return false;
		}
		return passed;
	}
}

// `L-Entry` as the last step of `check`: a program's root ends with a terminator, which `WF-Term` does not ask of a file's root.
private struct ProgramEnd {
	ecrs.registry.EntityId root;
	bool program;

	@nogc nothrow:
	bool opCall(ref doir.query.QueryEngine engine) {
		assert(root != ecrs.registry.invalidEntity, "L-Entry asked of no root");
		if (!program || endsWithTerminator(engine, root)) return true;
		auto entries = entriesOf(engine, root);
		return doir.query.report(engine, entries.length ? entries[$ - 1] : root, diagnose.Kind.error, "WF-Term: the program's last statement does not say where control goes next (L-Entry)", terminatorHint);
	}
}

/// Runs the checks of every block in the store (`BlockChecks`), `file`'s among them, reporting their diagnostics, fresh or remembered, to `engine.diagnostics` in each file's preorder: a schedule of the system, then `L-Entry`; `file` must have been committed.
/// After an edit it visits only the blocks the edit reached and those whose checks report diagnostics (`doir.schedules.runSystem`).
/// With `program`, it also checks that the root ends with a terminator (`L-Entry`).
/// Whether a file is checked as a library or as an entry-point program whose root must end with a terminator (`L-Entry`).
enum CheckKind : ubyte {
	library, /// File root needs no terminator.
	program, /// File root must end with a terminator (`L-Entry`).
}

/// Runs `BlockChecks` over the store's blocks, and `L-Entry` on `file`'s root when `kind` is `CheckKind.program`, reporting each diagnostic to `engine.diagnostics`.
/// `engine.strings` must be set.
///
/// A revision reports its diagnostics once: to report them again, as after a refused check, call `doir.query.beginRevision` first.
///
/// Params:
///   engine = Query engine whose store holds `file`.
///   file = File entity to check.
///   kind = Whether to enforce `L-Entry` on `file`'s root.
///
/// Returns: False if an allocation was refused, which loses some diagnostics.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import diagnose;
/// static import doir.query;
/// static import doir.source;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// engine.diagnostics = &manager;
/// immutable file = doir.source.addFile(engine, strings, "p.doir");
/// cast(void) doir.source.commit(engine, strings, file, "x : T = 1\n");
/// assert(check(engine, file, CheckKind.program));
/// assert(fp.dynarray.size(manager.diagnostics) == 1); // L-Entry
/// ---
bool check(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, CheckKind kind = CheckKind.library) {
	assert(engine.strings !is null, "the engine needs its strings");
	immutable root = doir.source.rootOf(engine, file);
	if (root == ecrs.registry.invalidEntity) return true;
	return ecrs.schedules.sequential(engine, doir.schedules.System!BlockChecks(), ProgramEnd(root, kind == CheckKind.program)) && !engine.refused;
}

/// `check` of `file` as a schedule over the engine, so a file's checks are a step of an `ecrs.schedules` schedule, such as the commit and checks an edit runs.
///
/// Examples:
/// ---
/// Checking checks = Checking(1);
/// auto copy = checks;
/// ---
struct Checking {
	ecrs.registry.EntityId file; /// The file to check.
	CheckKind kind = CheckKind.library; /// Whether it is a program, whose root must end with a terminator (`L-Entry`).

	@nogc nothrow:
	/// Checks the file, as `check` does.
	///
	/// Params:
	///   engine = Query engine whose store holds `file`.
	///
	/// Returns: False if an allocation was refused.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// static import ecrs.context;
	/// static import diagnose;
	/// static import doir.query;
	/// static import doir.source;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// engine.strings = &strings;
	/// diagnose.Manager manager;
	/// scope(exit) diagnose.free(manager);
	/// engine.diagnostics = &manager;
	/// immutable file = doir.source.addFile(engine, strings, "p.doir");
	/// cast(void) doir.source.commit(engine, strings, file, "x : T = 1\n");
	/// assert(Checking(file, CheckKind.program)(engine));
	/// assert(fp.dynarray.size(manager.diagnostics) == 1); // L-Entry
	/// ---
	bool opCall(ref doir.query.QueryEngine engine) { return check(engine, file, kind); }
}

/// Ditto
///

version(unittest) {
	static import bc.threadpool;
	static import core.atomic;
	static import doir.components.query;
	static import fp.pointer;

	// How many times a block's checks have run, for tests that an edit re-runs only what it reaches.
	private shared size_t checkRuns;
}

@system unittest { // an edit in one namespace re-runs only its checks, on one thread or workers, with edges from the start or built later
	auto pool = bc.threadpool.create(2);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	foreach (deferred; [false, true])
	foreach (workers; [null, pool]) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		engine.workers = workers;
		engine.edgesMissing = deferred;
		immutable file = doir.source.addFile(engine, strings, "n.doir");
		static immutable text = "a : namespace = {\n\tx : T = 1\n\ty : T = 2\n}\nb : namespace = {\n\tz : T = 3\n}\n";
		immutable before = core.atomic.atomicLoad(checkRuns);
		assert(doir.source.commit(engine, strings, file, text) == 0, "doir.source.commit(engine, strings, file, text) == 0");
		assert(check(engine, file), "check(engine, file)");
		immutable first = core.atomic.atomicLoad(checkRuns);
		assert(workers !is null || first == before + 3, "workers !is null || first == before + 3"); // the root, a and b; workers also count attempts they hand back
		assert(!deferred || doir.query.buildDependents(engine), "!deferred || doir.query.buildDependents(engine)");
		immutable second = entriesOf(engine, doir.source.rootOf(engine, file))[1];
		immutable verified = ecrs.context.getComponent!(doir.components.query.Verification)(store, doir.query.find!(doir.schedules.Memo!BlockChecks)(engine, doir.schedules.Memo!BlockChecks.Key([second]))).revision;
		assert(doir.source.commitEdit(engine, strings, file, 27, 28, "5") == 0, "doir.source.commitEdit(engine, strings, file, 27, 28, \"5\"...");
		assert(check(engine, file), "check(engine, file)");
		assert(core.atomic.atomicLoad(checkRuns) == first + 1, "core.atomic.atomicLoad(checkRuns) == first + 1");
		// b's checks were not even visited.
		assert(ecrs.context.getComponent!(doir.components.query.Verification)(store, doir.query.find!(doir.schedules.Memo!BlockChecks)(engine, doir.schedules.Memo!BlockChecks.Key([second]))).revision == verified, "ecrs.context.getComponent!(doir.components.query.Verifica...");
	}
}

@system unittest { // the corpus cases for these rules: each reject case reports its rule, the accept cases nothing
	static struct Case { string text; string tag; size_t annotations = 1; } // annotations: of the diagnostic the tag names
	static immutable Case[] cases = [
		Case("address_t : type = (T: deduced type, function: T) -> _\naddress : address_t\nf : (v: std.u8) -> std.u8 = {\n\t_ : _ = std.return(v)\n}\n_ : _ = address(f)\n", "D-Return"),
		Case("flow : namespace = {\n\texport if : (condition: std.u1, then: block, else: block) -> _\n}\nc : std.u1 = 1\na : block = { _ : _ = std.block_result(std.nothing) ; }\nb : block = { _ : _ = std.block_result(std.nothing) ; }\n_ : _ = flow.if(c, a, b)\n", "D-Return"),
		Case("lib : namespace = {\n\tmake : (T: type) -> _\n\tf : () -> void = {\n\t\tt : type = std.u8\n\t\t_ : _ = make(t)\n\t\t_ : _ = std.return(std.nothing)\n\t}\n}\n", "D-Return"),
		Case("c : std.u1 = 1\na : block = { _ : _ = std.block_result(std.nothing) ; }\nb : block = { _ : _ = std.block_result(std.nothing) ; }\n_ : void = std.if(c, a, b)\n", null),
		Case("y : std.u8 = std.copy(std.u8, v)\nv : std.u8 = 5\n", "WF-Order", 2),
		Case("ns : namespace = {\n\tf : () -> void = {\n\t\tx : std.u8 = 1\n\t}\n}\n", "WF-Term"),
		Case("outer : block = {\n\tr : T = std.copy(T, late)\n\t_ : _ = std.block_result(r)\n}\n_ : _ = std.if(c, outer, outer)\nlate : T = 1\n", "WF-Order", 2),
		Case("g : (v: std.u8) -> std.u8 = {\n\t_ : _ = std.return(v)\n}\nx : std.u8 = 7\n_ : _ = tail g(x)\n", "B-Tail"),
		Case("g : (v: std.u8) -> std.u8 = {\n\t_ : _ = std.return(v)\n}\nf : (v: std.u8) -> std.u8 = {\n\tr : std.u8 = tail g(v)\n\t_ : _ = std.return(r)\n}\n", "B-Tail", 2),
		Case("g : (v: std.u8) -> std.u8 = {\n\t_ : _ = std.return(v)\n}\nf : (v: std.u8) -> std.u8 = {\n\t_ : _ = tail g(v)\n}\n", null),
		Case("ns : namespace = {\n\tt : compiler.level = compiler.levels.make(ns)\n}\n", null),
		Case("f : () -> compiler.level = {\n\tt : compiler.level = compiler.levels.make(extra)\n\t_ : _ = std.return(t)\n}\n", "L-Scan", 2),
		Case("edge : block = {\n\t_ : compiler.level = compiler.levels.lower_to(a, b, passes)\n\t_ : _ = std.block_result(std.nothing)\n}\n", "L-Scan", 2),
		Case("analysis : block = {\n\t_ : compiler.level = compiler.levels.check(t, arity)\n\t_ : _ = std.block_result(std.nothing)\n}\n", "L-Sema", 2),
		Case("setup : block = {\n\t_ : (e: std.meta.entity) -> std.u8 = compiler.levels.bind_pass(f, name)\n\t_ : _ = std.block_result(std.nothing)\n}\n", "L-Bind", 2),
		Case("ns : namespace = {\n\ty : T = std.copy(T, late)\n}\nlate : T = 1\n", "WF-Order", 2),
		Case("slices : block = {\n\t_ : compiler.level = compiler.levels.bundle(fat, a, b)\n\t_ : _ = std.block_result(std.nothing)\n}\n", "L-Scan", 2),
		Case("ns : namespace = {\n\tf : () -> compiler.pointer_sized = {\n\t\tx : compiler.pointer_sized = 1\n\t\t_ : _ = compiler.return(x)\n\t}\n}\n", null),
	];
	foreach (test; cases) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		engine.diagnostics = &manager;
		immutable file = doir.source.addFile(engine, strings, "c.doir");
		assert(doir.source.commit(engine, strings, file, test.text) == 0, "doir.source.commit(engine, strings, file, test.text) == 0");
		assert(check(engine, file), "check(engine, file)");
		if (test.tag is null) {
			assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");
			continue;
		}
		assert(fp.dynarray.size(manager.diagnostics) >= 1, "fp.dynarray.size(manager.diagnostics) >= 1");
		bool tagged = false;
		foreach (ref declaration; fp.dynarray.slice(manager.diagnostics)) {
			auto member = fp.string.slice(declaration.message);
			// Each points at its declaration with a hint saying how to fix it, and at each other item involved.
			assert(fp.dynarray.size(declaration.annotations) >= 1, "fp.dynarray.size(d.annotations) >= 1");
			foreach (ref first; fp.dynarray.slice(declaration.annotations)) assert(fp.string.size(first.message), "fp.string.size(a.message)");
			if (member.length > test.tag.length && member[0 .. test.tag.length] == test.tag) {
				tagged = true;
				assert(fp.dynarray.size(declaration.annotations) == test.annotations, "fp.dynarray.size(d.annotations) == test.annotations");
			}
		}
		assert(tagged, "tagged");

		// A second revision with nothing changed reports the same diagnostics again, from the memos.
		immutable before = fp.dynarray.size(manager.diagnostics);
		diagnose.clear(manager);
		doir.query.beginRevision(engine);
		assert(check(engine, file), "check(engine, file)");
		assert(fp.dynarray.size(manager.diagnostics) == before, "fp.dynarray.size(manager.diagnostics) == before");
	}

	// Every case, each in a namespace of its own, many times over: workers report what one thread does, in the same order.
	fp.string.String text;
	scope(exit) fp.string.free(text);
	foreach (copy; 0 .. 16)
		foreach (i, test; cases) {
			assert(fp.string.append(text, "n", copy, "_", i, " : namespace = {\n"), "fp.string.append(text, \"n\", copy, \"_\", i, \" : namespace =...");
			foreach (contextItem; test.text) {
				char[2] pair = ['\t', contextItem];
				immutable startsLine = fp.string.size(text) == 0 || text[fp.string.size(text) - 1] == '\n';
				assert(fp.string.concatenate(text, startsLine ? pair[] : pair[1 .. 2]), "fp.string.concatenate(text, startsLine ? pair[] : pair[1 ...");
			}
			assert(fp.string.concatenate(text, "}\n"), "fp.string.concatenate(text, \"}\\n\")");
		}
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	fp.string.String[2] reports;
	scope(exit) foreach (ref record; reports) fp.string.free(record);
	foreach (run, workers; [null, pool]) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		engine.workers = workers;
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		engine.diagnostics = &manager;
		immutable file = doir.source.addFile(engine, strings, "all.doir");
		assert(doir.source.commit(engine, strings, file, fp.string.slice(text)) == 0, "doir.source.commit(engine, strings, file, fp.string.slice...");
		// The first revision runs every check; the second re-validates them all.
		foreach (revision; 0 .. 2) {
			doir.query.beginRevision(engine);
			assert(check(engine, file), "check(engine, file)");
			assert(fp.dynarray.size(manager.diagnostics) > 16, "fp.dynarray.size(manager.diagnostics) > 16");
			foreach (ref declaration; fp.dynarray.slice(manager.diagnostics)) {
				assert(fp.string.concatenate(reports[run], fp.string.slice(declaration.message)), "fp.string.concatenate(reports[run], fp.string.slice(d.mes...");
				assert(fp.string.concatenate(reports[run], "\n"), "fp.string.concatenate(reports[run], \"\\n\")");
			}
			diagnose.clear(manager);
		}
	}
	assert(fp.string.slice(reports[0]) == fp.string.slice(reports[1]), "fp.string.slice(reports[0]) == fp.string.slice(reports[1])");

	// Edits that add, move and remove diagnostics: checking after each reports what checking the same text afresh does.
	static import doir.simulation;
	static struct Edit { string find, replacement; }
	static immutable Edit[] edits = [
		Edit("std.copy(std.u8, v)", "std.copy(std.u8, 5)"),
		Edit("n3_5 : namespace = {\n", "n3_5 : namespace = {\n\tg : () -> void = {\n\t\tx : std.u8 = 1\n\t}\n"),
		Edit("\t\t_ : _ = std.return(v)\n", ""),
		Edit("std.copy(std.u8, 5)", "std.copy(std.u8, v)"),
		Edit("n2_6 : namespace = {\n\touter : block = {\n\t\tr : T = std.copy(T, late)", "n2_6 : namespace = {\n\touter : block = {\n\t\tr : T = std.copy(T, early)"),
		Edit("\t\tx : std.u8 = 1\n", "\t\tx : std.u8 = 1\n\t\t_ : _ = std.return(std.nothing)\n"),
		// A whole namespace goes, blocks and diagnostic with it, and comes back.
		Edit("n1_5 : namespace = {\n\tns : namespace = {\n\t\tf : () -> void = {\n\t\t\tx : std.u8 = 1\n\t\t}\n\t}\n}\n", ""),
		Edit("n1_6 : namespace = {\n", "n1_5 : namespace = {\n\tns : namespace = {\n\t\tf : () -> void = {\n\t\t\tx : std.u8 = 1\n\t\t}\n\t}\n}\nn1_6 : namespace = {\n"),
	];
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;
	engine.workers = pool;
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	engine.diagnostics = &manager;
	immutable file = doir.source.addFile(engine, strings, "all.doir");
	assert(doir.source.commit(engine, strings, file, fp.string.slice(text)) == 0, "doir.source.commit(engine, strings, file, fp.string.slice...");
	assert(check(engine, file), "check(engine, file)");
	foreach (edit; edits) {
		immutable at = fp.string.find(fp.string.slice(text), edit.find, 0);
		assert(at != fp.pointer.notFound, "at != fp.pointer.notFound");
		auto next = fp.string.joined(fp.string.slice(text)[0 .. at], edit.replacement, fp.string.slice(text)[at + edit.find.length .. $]).get(fp.string.String.init);
		assert(!next.isNull, "!next.isNull");
		fp.string.free(text);
		text = next;
		next = fp.string.String.init;
		diagnose.clear(manager);
		assert(doir.source.commitEdit(engine, strings, file, at, at + edit.find.length, edit.replacement) != fp.pointer.allocationRefused, "doir.source.commitEdit(engine, strings, file, at, at + ed...");
		assert(check(engine, file), "check(engine, file)");

		auto freshStore = ecrs.context.create();
		scope(exit) ecrs.context.free(freshStore);
		auto fresh = doir.query.create(freshStore);
		scope(exit) doir.query.free(fresh);
		fresh.strings = &strings;
		diagnose.Manager expected;
		scope(exit) diagnose.free(expected);
		fresh.diagnostics = &expected;
		immutable freshFile = doir.source.addFile(fresh, strings, "all.doir");
		assert(doir.source.commit(fresh, strings, freshFile, fp.string.slice(text)) != fp.pointer.allocationRefused, "doir.source.commit(fresh, strings, freshFile, fp.string.s...");
		assert(check(fresh, freshFile), "check(fresh, freshFile)");
		assert(doir.simulation.sameDiagnostics(manager, expected), "doir.simulation.sameDiagnostics(manager, expected)");
	}
}

@system unittest { // L-Entry points at the program's last statement; ContextOf finds an entry with no order key by scanning; a refused allocation anywhere fails the check
	static import doir.components.source;
	static import fp.testing;
	static immutable program = "x : T = 1\ny : T = 2\n";
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		engine.diagnostics = &manager;
		immutable file = doir.source.addFile(engine, strings, "p.doir");
		assert(doir.source.commit(engine, strings, file, program) == 0, "doir.source.commit(engine, strings, file, program) == 0");
		assert(check(engine, file, CheckKind.program), "program check completes");
		assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
		auto declaration = &manager.diagnostics[0];
		assert(fp.string.slice(declaration.message)[0 .. 8] == "WF-Term:", "fp.string.slice(d.message)[0 .. 8] == \"WF-Term:\"");
		assert(fp.dynarray.size(declaration.annotations) == 1, "fp.dynarray.size(d.annotations) == 1");
		assert(fp.string.slice(declaration.annotations[0].message) == terminatorHint, "fp.string.slice(d.annotations[0].message) == terminatorHint");
		assert(declaration.annotations[0].range.lineColumn.start.line == 2, "d.annotations[0].range.lineColumn.start.line == 2");
	}

	{
		// A name longer than any fixed buffer is spelled out whole in the message and the hint (WF-Order).
		char[300] name;
		name[] = 'n';
		auto text = fp.string.joined("f : () -> void = {\n\tv : T = std.copy(T, ", name[], ")\n\t", name[], " : T = 1\n\t_ : _ = std.return(std.nothing)\n}\n").get;
		scope(exit) fp.string.free(text);
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		diagnose.Manager manager;
		scope(exit) diagnose.free(manager);
		engine.diagnostics = &manager;
		immutable file = doir.source.addFile(engine, strings, "long.doir");
		assert(doir.source.commit(engine, strings, file, fp.string.slice(text)) == 0, "doir.source.commit(engine, strings, file, fp.string.slice...");
		assert(check(engine, file), "check(engine, file)");
		assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
		auto declaration = &manager.diagnostics[0];
		auto message = fp.string.slice(declaration.message), hint = fp.string.slice(declaration.annotations[0].message);
		assert(message.length == "WF-Order: '' is used before the declaration that gives it a value".length + name.length, "message.length == \"WF-Order: '' is used before the declar...");
		assert(fp.string.find(message, "\0") == fp.pointer.notFound, "fp.string.find(message, \"\\0\") == fp.pointer.notFound");
		assert(fp.string.endsWith(message, "' is used before the declaration that gives it a value"), "fp.string.endsWith(message, \"' is used before the declara...");
		assert(fp.string.endsWith(hint, "' above this statement"), "fp.string.endsWith(hint, \"' above this statement\")");
		assert(fp.dynarray.size(declaration.annotations) == 2, "fp.dynarray.size(d.annotations) == 2");
		assert(fp.string.slice(declaration.annotations[1].message) == "it gets its value here, after it is used", "fp.string.slice(d.annotations[1].message) == \"it gets its...");
	}

	static immutable nested = "a : namespace = {\n\tx : T = 1\n\tf : () -> void = {\n\t\tv : T = x\n\t\tb : block = { _ : _ = std.block_result(v) ; }\n\t\t_ : _ = std.return(std.nothing)\n\t}\n}\ny : T = std.copy(T, x)\n";
	Context[2] contexts;
	foreach (stripped; [false, true]) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "n.doir");
		assert(doir.source.commit(engine, strings, file, nested) == 0, "doir.source.commit(engine, strings, file, nested) == 0");
		immutable first = entriesOf(engine, doir.source.rootOf(engine, file))[0];
		if (stripped) {
			assert(ecrs.context.removeComponent!(doir.core.components.source.LexicalPosition)(store, first), "ecrs.context.removeComponent!(doir.core.components.source...");
		}
		const context = doir.query.query!ContextOf(engine, ContextOf.Key([first]));
		assert(context !is null, "context !is null");
		contexts[stripped] = *context;
	}
	assert(contexts[0] == contexts[1], "contexts[0] == contexts[1]");
	{
		// A block whose parent does not list it has no context.
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "o.doir");
		assert(doir.source.commit(engine, strings, file, nested) == 0, "doir.source.commit(engine, strings, file, nested) == 0");
		immutable orphan = ecrs.context.addEntity(store);
		assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, orphan, doir.core.components.ast.Parent([doir.source.rootOf(engine, file)])), "ecrs.context.setComponent!(doir.core.components.ast.Paren...");
		assert(*doir.query.query!ContextOf(engine, ContextOf.Key([orphan])) == Context.init, "*doir.query.query!ContextOf(engine, ContextOf.Key([orphan...");
	}

	for (size_t budget = 0;; ++budget) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "r.doir");
		assert(doir.source.commit(engine, strings, file, nested) == 0, "doir.source.commit(engine, strings, file, nested) == 0");
		auto allocator = fp.testing.limitAllocations(budget);
		immutable passed = check(engine, file, CheckKind.program);
		fp.testing.restoreAllocator(allocator);
		if (passed) break;
		assert(engine.refused, "engine.refused");
	}
}
