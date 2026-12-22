/// Positioned effect logs (`C-Order`, `M-Lexical`, `L-Freeze`).
/// Comptime-mutable state, a declaration's flags, an overload set's members and the targets `compile_for` gave it, is a log of ⟨position, effect⟩ entries, never overwritten in place.
/// A read at position k folds the entries before k in position order, so demand may evaluate a forward-referenced declaration early (`R-Order`) without an earlier read seeing its effects.
///
/// `freezeLevel` folds each log once into the plain component that cross-level queries read by entity alone: `FrozenFlags`, `Overloads` and `On`.
/// The parser's `Flags` stays as it wrote it, the base every fold starts from, so a re-freeze after an edit drops an effect whose line was removed.
///
/// Each entry is owned by the query that wrote it, a comptime evaluation keyed by ⟨entity, position⟩, so a re-run replaces only its own entries.
/// Logs hold entity ids only through `E-Remap` hooks, so renumbering covers them.
///
/// Examples:
/// ---
/// static import ecrs.relation;
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.positions;
/// static import doir.core.components.ast;
/// struct Modify {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		immutable target = key.related[0];
/// 		return applyFlags(engine, target, doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end), doir.core.components.ast.Flags.ReadOnly);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Modify(engine, Modify.Key([target])));
/// assert(flagsAt(engine, target, doir.core.positions.root).get == 0);
/// assert(flagsAt(engine, target, doir.core.positions.end).get == doir.core.components.ast.Flags.ReadOnly);
/// ---
module doir.effects;

static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.engine.logs;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:



// --- writing effects ---------------------------------------------------------

/// Adds `flags` to declaration `entity` at position `at` on behalf of the running query, a comptime evaluation, which owns the effect (`M-Lexical`, `C-Order`).
/// Reads at or before `at` do not see it.
/// Returns false on a refused allocation, which fails the running queries (`doir.query.fail`).
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///   at = Input `at`.
///   flags = Input `flags`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.relation;
/// static import doir.query;
/// static import doir.core.positions;
/// static import doir.core.components.ast;
/// struct Pure {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		return applyFlags(engine, key.related[0], doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end), doir.core.components.ast.Flags.Pure);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Pure(engine, Pure.Key([entity])));
/// assert(flagsAt(engine, entity, doir.core.positions.end).get == doir.core.components.ast.Flags.Pure);
/// ---
bool applyFlags(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at, ulong flags) {
	assert(at != doir.core.positions.end, "at != doir.core.positions.end");
	return doir.engine.logs.append!(doir.core.components.effects.FlagsLog, ulong)(engine, entity, at, flags);
}

/// Adds `member` to overload set `set` at position `at` on behalf of the running query (`TF-Overload`, `C-Order`).
/// Returns false on a refused allocation, as `applyFlags` does.
///
/// Params:
///   engine = Input `engine`.
///   set = Input `set`.
///   at = Input `at`.
///   member = Input `member`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import doir.core.components.effects;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import ecrs.relation;
/// static import doir.query;
/// static import doir.core.positions;
/// struct Add {
/// 	alias Key = ecrs.relation.Relation!2;
/// 	alias Value = bool;
/// 	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		return addOverload(engine, key.related[0], doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end), key.related[1]);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable set = ecrs.context.addEntity(store), f = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Add(engine, Add.Key([set, f])));
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members;
/// scope(exit) fp.dynarray.free(members);
/// assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, doir.core.positions.end, members));
/// assert(fp.dynarray.slice(members) == [f]);
/// ---
bool addOverload(ref doir.query.QueryEngine engine, ecrs.registry.EntityId set, doir.core.positions.Position at, ecrs.registry.EntityId member) {
	assert(at != doir.core.positions.end, "at != doir.core.positions.end");
	return doir.engine.logs.append!(doir.core.components.effects.OverloadsLog, ecrs.relation.Relation!1)(engine, set, at, ecrs.relation.Relation!1([member]));
}

/// Makes declaration `entity` live on `target` from position `at` on behalf of the running query (`T-Live`, `C-Order`).
/// Returns false on a refused allocation, as `applyFlags` does.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///   at = Input `at`.
///   target = Input `target`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import doir.core.components.effects;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import ecrs.relation;
/// static import doir.query;
/// static import doir.core.positions;
/// struct Live {
/// 	alias Key = ecrs.relation.Relation!2;
/// 	alias Value = bool;
/// 	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		return liveOn(engine, key.related[0], doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end), key.related[1]);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store), gpu = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Live(engine, Live.Key([entity, gpu])));
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) targets;
/// scope(exit) fp.dynarray.free(targets);
/// assert(entitiesAt!(doir.core.components.effects.OnLog)(engine, entity, doir.core.positions.end, targets));
/// assert(fp.dynarray.slice(targets) == [gpu]);
/// ---
bool liveOn(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at, ecrs.registry.EntityId target) {
	assert(at != doir.core.positions.end, "at != doir.core.positions.end");
	return doir.engine.logs.append!(doir.core.components.effects.OnLog, ecrs.relation.Relation!1)(engine, entity, at, ecrs.relation.Relation!1([target]));
}


// --- positioned reads --------------------------------------------------------

/// The flags of declaration `entity` as a read at `at` sees them: the parser's `Flags` with every modifier strictly before `at` (`M-Lexical`, `L-Freeze`); `none` sees every modifier.
/// Inside a query, records the reads it makes; a modifier owned by a query still running is a cycle (`Q-Cycle`), reported.
/// Returns null if the answer may be incomplete: a refused allocation, which fails the running queries (`doir.query.fail`), or a modifier's query that could not be brought up to date, which is reported.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///   at = Input `at`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.positions;
/// static import doir.core.builders;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(doir.core.builders.addFlags(store, entity, doir.core.components.ast.Flags.Export));
/// assert(flagsAt(engine, entity, doir.core.positions.end).get == doir.core.components.ast.Flags.Export);
/// ---
std.typecons.Nullable!ulong flagsAt(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at) {
	const own = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, entity);
	ulong out_ = own is null ? 0 : own.flags;
	if (!doir.engine.logs.fold!(doir.core.components.effects.FlagsLog, ulong)(engine, entity, at, (ref const ulong flags) { out_ |= flags; })) return typeof(return).init;
	return typeof(return)(out_);
}

private struct ByEntityId {
	alias Slot = ecrs.registry.EntityId;
	alias Key = ecrs.registry.EntityId;

	@nogc nothrow:
	ref const(ecrs.registry.EntityId) keyOf(return ref const ecrs.registry.EntityId slot) const { return slot; }
	size_t hash(ref const ecrs.registry.EntityId entity) const { return entity * 0x9e37_79b9_7f4a_7c15UL; }
	bool equal(ref const ecrs.registry.EntityId first, ref const ecrs.registry.EntityId second) const { return first == second; }
}

/// Appends to `out_` the entities log `L` holds for `entity` as a read at `at` sees them, in position order, each once: the members of overload set `entity` for `OverloadsLog` (`TF-Overload`), or the targets `compile_for` gave declaration `entity` for `OnLog` (`T-Live`) (`C-Order`).
/// Records reads as `flagsAt` does, and returns false where it returns null or an append is refused.
///
/// Params:
///   L = Input `L`.
///   engine = Input `engine`.
///   entity = Input `entity`.
///   at = Input `at`.
///   out_ = Input `out_`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import doir.core.components.effects;
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.query;
/// static import doir.core.positions;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members;
/// scope(exit) fp.dynarray.free(members);
/// assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, ecrs.context.addEntity(store), doir.core.positions.end, members));
/// assert(fp.dynarray.size(members) == 0);
/// ---
bool entitiesAt(L)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) out_) if (is(L == doir.core.components.effects.OverloadsLog) || is(L == doir.core.components.effects.OnLog)) {
	fp.hashtable.HashTable!(ecrs.registry.EntityId) seen;
	scope(exit) fp.hashtable.free(seen);
	bool appended = true;
	immutable folded = doir.engine.logs.fold!(L, ecrs.relation.Relation!1)(engine, entity, at, (ref const ecrs.relation.Relation!1 effect) {
		if (!appended) return;
		immutable member = effect.related[0];
		if (!seen.isNull) {
			if (fp.hashtable.find(ByEntityId(), seen, member) !is null) return;
			if (fp.hashtable.insert(ByEntityId(), seen, member) is null) {
				doir.query.fail(engine);
				appended = false;
				return;
			}
		} else {
			foreach (existing; fp.dynarray.slice(out_))
				if (existing == member) return;
			if (fp.dynarray.size(out_) >= 16) {
				seen = fp.hashtable.create!(ecrs.registry.EntityId)();
				if (seen.isNull) {
					doir.query.fail(engine);
					appended = false;
					return;
				}
				foreach (existing; fp.dynarray.slice(out_)) {
					if (fp.hashtable.insert(ByEntityId(), seen, existing) is null) {
						doir.query.fail(engine);
						appended = false;
						return;
					}
				}
				if (fp.hashtable.insert(ByEntityId(), seen, member) is null) {
					doir.query.fail(engine);
					appended = false;
					return;
				}
			}
		}
		if (fp.dynarray.pushBack(out_, member)) return;
		doir.query.fail(engine);
		appended = false;
	});
	return folded && appended;
}


// --- freezing ----------------------------------------------------------------

/// The flags of a frozen declaration, read by entity alone (`L-Freeze`): its `FrozenFlags`, or the parser's `Flags` if no freeze has folded a modifier into it.
/// Records the read of `entity`.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.builders;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(doir.core.builders.addFlags(store, entity, doir.core.components.ast.Flags.Export));
/// assert(flags(engine, entity) == doir.core.components.ast.Flags.Export);
/// ---
ulong flags(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	cast(void) doir.query.read(engine, entity); // a refusal fails the running queries, discarding this answer
	if (auto frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(*engine.store, entity)) return frozen.flags;
	if (auto own = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, entity)) return own.flags;
	return 0;
}

// Takes over folded `value` as `e`'s frozen `C`; outside a query, an input commit marking a differing value changed.
// Returns false on refusal, releasing `value`.
private bool writeFrozen(C)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, ref C value) {
	immutable inside = doir.query.currentQuery(engine) != ecrs.registry.invalidEntity;
	bool changed = true;
	auto slot = ecrs.context.findForWriting!C(*engine.store, entity);
	if (slot !is null) {
		changed = !fp.lifecycle.equal(*slot, value);
		fp.lifecycle.endLifetime(*slot);
	} else slot = inside ? doir.query.produce!C(engine, entity) : ecrs.context.addComponent!C(*engine.store, entity);
	if (slot is null) {
		if (!inside) doir.query.fail(engine);
		fp.lifecycle.endLifetime(value);
		return false;
	}
	*slot = value;
	return !changed || inside || doir.query.markChanged(engine, entity);
}

/// Folds every log on `entity` into the plain component cross-level queries read: `FrozenFlags`, `Overloads` and `On` (`L-Freeze`).
/// A log-less `entity` gets none.
/// Outside a query it is an input commit: call it after `beginRevision`, and it marks `entity` changed when a folded value differs from the last freeze.
/// Inside a query, such as an import (`I-Import`), the components it adds are that query's.
/// Returns false if a fold was incomplete or an allocation was refused, which fails the running queries (see `flagsAt`); `entity` may then hold some of its frozen components, from this freeze or the last.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import doir.core.components.effects;
/// static import ecrs.context;
/// static import doir.query;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(freezeEntity(engine, entity));
/// assert(!ecrs.context.hasComponent!(doir.core.components.effects.FrozenFlags)(store, entity));
/// ---
bool freezeEntity(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	if (ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(*engine.store, entity)) {
		immutable flags = flagsAt(engine, entity, doir.core.positions.end);
		if (flags.isNull) return false;
		auto frozen = doir.core.components.effects.FrozenFlags(flags.get);
		if (!writeFrozen(engine, entity, frozen)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.effects.OverloadsLog)(*engine.store, entity)) {
		doir.core.components.effects.Overloads members;
		if (!entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, entity, doir.core.positions.end, members.related)) {
			fp.lifecycle.endLifetime(members);
			return false;
		}
		if (!writeFrozen(engine, entity, members)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.effects.OnLog)(*engine.store, entity)) {
		doir.core.components.effects.On targets;
		if (!entitiesAt!(doir.core.components.effects.OnLog)(engine, entity, doir.core.positions.end, targets.related)) {
			fp.lifecycle.endLifetime(targets);
			return false;
		}
		if (!writeFrozen(engine, entity, targets)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.effects.AlignmentLog)(*engine.store, entity)) {
		ulong alignBits = 0;
		if (!doir.engine.logs.fold!(doir.core.components.effects.AlignmentLog, ulong)(engine, entity, doir.core.positions.end, (ref const ulong bits) {
			if (bits > alignBits) alignBits = bits;
		}))
			return false;
		auto frozenAlign = doir.core.components.effects.FrozenAlignment(alignBits);
		if (!writeFrozen(engine, entity, frozenAlign)) return false;
	}
	return true;
}

/// Freezes `root` and every declaration below it, its blocks' contents and function types' parameters, as `freezeEntity` does (`L-Freeze`): once a level's comptime has terminated, every other reader sees one final answer.
/// Returns false on the first entity `freezeEntity` fails on, or on a refused allocation of its own, which fails the running queries (`doir.query.fail`); the entities before it stay frozen.
///
/// Params:
///   engine = Input `engine`.
///   root = Input `root`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.builders;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// auto root = doir.core.builders.createRoot(store);
/// assert(freezeLevel(engine, root.block));
/// ---
bool freezeLevel(ref doir.query.QueryEngine engine, ecrs.registry.EntityId root) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) pending;
	scope(exit) fp.dynarray.free(pending);
	immutable limit = ecrs.context.entityCount(*engine.store);
	immutable bytes = (limit + 7) / 8;
	auto visited = bytes ? fp.pointer.allocate!ubyte(bytes) : null;
	scope(exit) fp.pointer.free(visited);
	if (bytes && visited is null) {
		doir.query.fail(engine);
		return false;
	}
	if (bytes) visited[0 .. bytes] = 0;
	bool grew = fp.dynarray.pushBack(pending, root)
		&& collectLoggedOwned!(doir.core.components.effects.FlagsLog)(*engine.store, root, pending)
		&& collectLoggedOwned!(doir.core.components.effects.OverloadsLog)(*engine.store, root, pending)
		&& collectLoggedOwned!(doir.core.components.effects.OnLog)(*engine.store, root, pending)
		&& collectLoggedOwned!(doir.core.components.effects.AlignmentLog)(*engine.store, root, pending);
	while (grew && fp.dynarray.size(pending) > 0) {
		immutable entity = *fp.dynarray.back(pending);
		cast(void) fp.dynarray.removeLast(pending);
		if (entity < limit) {
			immutable mask = cast(ubyte) (1u << (entity & 7));
			if (visited[entity >> 3] & mask) continue;
			visited[entity >> 3] |= mask;
		}
		if (!freezeEntity(engine, entity)) return false;
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, entity))
			grew = fp.dynarray.concatenate(pending, fp.dynarray.slice(block.related));
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*engine.store, entity))
			if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*engine.store, entity))
				grew = grew && fp.dynarray.concatenate(pending, fp.dynarray.slice(inputs.related));
	}
	if (grew && !ecrs.context.setComponent!(doir.core.components.effects.FrozenRoot)(*engine.store, root, doir.core.components.effects.FrozenRoot.init))
		grew = false;
	if (!grew) doir.query.fail(engine);
	return grew;
}

private bool collectLoggedOwned(LogComponent)(ref const ecrs.context.Context store, ecrs.registry.EntityId root, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) pending) {
	immutable compId = ecrs.registry.componentId!LogComponent();
	if (compId == fp.pointer.notFound) return true;
	auto storage = ecrs.context.getStorage(store, compId);
	if (storage is null) return true;
	foreach (entity; ecrs.storage.slotOwnersOf(*storage)) {
		if (entity == ecrs.registry.invalidEntity) continue;
		if (doir.core.modifiers.rootOf(store, entity) != root) continue;
		if (!fp.dynarray.pushBack(pending, entity)) return false;
	}
	return true;
}


version(unittest) {
	static import diagnose;
	static import doir.core.positions;
	static import doir.core.strings;
	static import doir.core.testing;
	static import fp.string;

	private __gshared int modifierRuns, readRuns;
	private __gshared ulong modifierFlags = doir.core.components.ast.Flags.ReadOnly;

	// The modifier line `std.types.read_only(t)` at position `at`, a comptime evaluation keyed by ⟨entity, position⟩.
	private struct Modifier {
		struct Key {
			mixin ecrs.relation.Relates!"target";
			doir.core.positions.Position at;
		}
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++modifierRuns;
			return applyFlags(engine, key.target, key.at, modifierFlags);
		}
	}

	// A comptime read of `t`'s flags at position `at`, as the declaration at `at` evaluates it.
	private struct ReadFlags {
		struct Key {
			mixin ecrs.relation.Relates!"target";
			doir.core.positions.Position at;
		}
		alias Value = ulong;
		static ulong compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++readRuns;
			return flagsAt(engine, key.target, key.at).get(0);
		}
	}

	// A modifier at `at` that first demands a read further down, which sees its effect: a cycle.
	private struct ModifyThenRead {
		struct Key {
			mixin ecrs.relation.Relates!"target";
			doir.core.positions.Position at, later;
		}
		alias Value = ulong;
		static ulong compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(applyFlags(engine, key.target, key.at, doir.core.components.ast.Flags.Pure), "applyFlags(engine, key.target, key.at, doir.core.componen...");
			return *doir.query.query!ReadFlags(engine, ReadFlags.Key([key.target], key.later));
		}
	}

	private struct Overload {
		struct Key {
			mixin ecrs.relation.Relates!("set", "member");
			doir.core.positions.Position at;
		}
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(addOverload(engine, key.set, key.at, key.member), "addOverload(engine, key.set, key.at, key.member)");
			return true;
		}
	}

	// The line `std.targets.compile_for(e, target)` at position `at`.
	private struct LiveOn {
		struct Key {
			mixin ecrs.relation.Relates!("declaration", "target");
			doir.core.positions.Position at;
		}
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(liveOn(engine, key.declaration, key.at, key.target), "liveOn(engine, key.declaration, key.at, key.target)");
			return true;
		}
	}
}

@system unittest { // a read before a modifier's position sees the type unmodified, even when demand evaluated the modifier first
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);

	// t : type = {} ; x : _ = read(t) ; _ : _ = std.types.read_only(t) ; y : _ = read(t)
	auto root = doir.core.builders.createRoot(store);
	immutable target = doir.core.builders.pushAggregate(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1)).block;
	assert(doir.core.builders.addFlags(store, target, doir.core.components.ast.Flags.Export), "doir.core.builders.addFlags(store, t, doir.core.component...");
	assert(doir.query.markChanged(engine, target), "doir.query.markChanged(engine, t)");
	immutable pt = doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	immutable px = doir.core.positions.between(engine.positions, doir.core.positions.root, pt, doir.core.positions.end);
	immutable pm = doir.core.positions.between(engine.positions, doir.core.positions.root, px, doir.core.positions.end);
	immutable py = doir.core.positions.between(engine.positions, doir.core.positions.root, pm, doir.core.positions.end);

	// Demand runs the modifier on line 3 before the read on line 2.
	modifierRuns = readRuns = 0;
	assert(*doir.query.query!Modifier(engine, Modifier.Key([target], pm)), "*doir.query.query!Modifier(engine, Modifier.Key([t], pm))");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], px)) == doir.core.components.ast.Flags.Export, "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px...");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py...");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], pm)) == doir.core.components.ast.Flags.Export, "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], pm...");

	// Freezing folds the log once; cross-level reads by entity alone see every modifier.
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block), "freezeLevel(engine, root.block)");
	assert(ecrs.context.getComponent!(doir.core.components.effects.FrozenFlags)(store, target).flags == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "ecrs.context.getComponent!(doir.core.components.effects.F...");
	assert(flags(engine, target) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "flags(engine, t) == (doir.core.components.ast.Flags.Expor...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, target).flags == doir.core.components.ast.Flags.Export, "ecrs.context.getComponent!(doir.core.components.ast.Flags...");

	// Freezing marked `t` changed, so its in-level reads re-validate here, cut off by their equal values.
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py...");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], px)) == doir.core.components.ast.Flags.Export, "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px...");

	// The modifier re-runs with a different effect: the read after it re-runs, the one before it does not, and a re-freeze drops the old bit.
	doir.query.beginRevision(engine);
	modifierFlags = doir.core.components.ast.Flags.Packed;
	doir.query.evict!Modifier(engine, Modifier.Key([target], pm));
	readRuns = 0;
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed), "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py...");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([target], px)) == doir.core.components.ast.Flags.Export, "*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px...");
	assert(readRuns == 1, "readRuns == 1");
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block), "freezeLevel(engine, root.block)");
	assert(flags(engine, target) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed), "flags(engine, t) == (doir.core.components.ast.Flags.Expor...");
	modifierFlags = doir.core.components.ast.Flags.ReadOnly;

	// A renumbering rewrites the logs and positioned keys with everything else (E-Remap).
	immutable spare = doir.core.testing.addEntity(store);
	assert(ecrs.context.swapEntities(store, target, spare), "ecrs.context.swapEntities(store, t, spare)");
	assert(doir.query.find!ReadFlags(engine, ReadFlags.Key([spare], py)) != ecrs.registry.invalidEntity, "doir.query.find!ReadFlags(engine, ReadFlags.Key([spare], ...");
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([spare], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed), "*doir.query.query!ReadFlags(engine, ReadFlags.Key([spare]...");
	assert(flagsAt(engine, spare, px).get == doir.core.components.ast.Flags.Export, "flagsAt(engine, spare, px).get == doir.core.components.as...");

	// A modifier whose allocation is refused fails, leaving no entry its re-run would not strip; the next demand applies it once.
	size_t count = 0;
	for (bool refused = true; refused;) {
		immutable fresh = doir.core.testing.addEntity(store);
		assert(doir.core.builders.addFlags(store, fresh, doir.core.components.ast.Flags.Export), "doir.core.builders.addFlags(store, fresh, doir.core.compo...");
		assert(doir.query.markChanged(engine, fresh), "doir.query.markChanged(engine, fresh)");
		auto previous = fp.testing.limitAllocations(count++);
		auto applied = doir.query.query!Modifier(engine, Modifier.Key([fresh], pm));
		fp.testing.restoreAllocator(previous);
		assert(applied is null ? engine.refused : *applied, "applied is null ? engine.refused : *applied");
		refused = engine.refused;
		engine.refused = false;
		assert(*doir.query.query!Modifier(engine, Modifier.Key([fresh], pm)), "*doir.query.query!Modifier(engine, Modifier.Key([fresh], ...");
		assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.effects.FlagsLog)(store, fresh).entries) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
		assert(flagsAt(engine, fresh, py).get == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "flagsAt(engine, fresh, py).get == (doir.core.components.a...");
	}
}

@system unittest { // overload sets fold in position order; a read needing a running query's effect is a cycle
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.diagnostics = &manager;

	immutable set = doir.core.testing.addEntity(store), f = doir.core.testing.addEntity(store), g = doir.core.testing.addEntity(store);
	immutable p1 = doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	immutable p2 = doir.core.positions.between(engine.positions, doir.core.positions.root, p1, doir.core.positions.end);
	immutable p3 = doir.core.positions.between(engine.positions, doir.core.positions.root, p2, doir.core.positions.end);
	assert(*doir.query.query!Overload(engine, Overload.Key([set, g], p2)), "*doir.query.query!Overload(engine, Overload.Key([set, g],...");
	assert(*doir.query.query!Overload(engine, Overload.Key([set, f], p1)), "*doir.query.query!Overload(engine, Overload.Key([set, f],...");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members;
	scope(exit) fp.dynarray.free(members);
	assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, p3, members), "entitiesAt!(doir.core.components.effects.OverloadsLog)(en...");
	assert(fp.dynarray.slice(members) == [f, g], "fp.dynarray.slice(members) == [f, g]");
	fp.dynarray.clear(members);
	assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, p2, members), "entitiesAt!(doir.core.components.effects.OverloadsLog)(en...");
	assert(fp.dynarray.slice(members) == [f], "fp.dynarray.slice(members) == [f]");
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, set), "freezeLevel(engine, set)");
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.Overloads)(store, set).related) == [f, g], "fp.dynarray.slice(ecrs.context.getComponent!(doir.core.co...");

	// Targets fold the same way, and freezing reaches a function type's parameters (T-Live, L-Freeze).
	auto root = doir.core.builders.createRoot(store);
	immutable functionType = doir.core.builders.pushFunctionType(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
	immutable parameter = doir.core.builders.pushParameter(store, functionType, doir.core.strings.StringId(2), doir.core.strings.StringId(3));
	immutable cpu = doir.core.testing.addEntity(store), gpu = doir.core.testing.addEntity(store);
	assert(*doir.query.query!LiveOn(engine, LiveOn.Key([parameter, gpu], p2)), "*doir.query.query!LiveOn(engine, LiveOn.Key([param, gpu],...");
	assert(*doir.query.query!LiveOn(engine, LiveOn.Key([parameter, cpu], p1)), "*doir.query.query!LiveOn(engine, LiveOn.Key([param, cpu],...");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) targets;
	scope(exit) fp.dynarray.free(targets);
	assert(entitiesAt!(doir.core.components.effects.OnLog)(engine, parameter, p2, targets), "entitiesAt!(doir.core.components.effects.OnLog)(engine, p...");
	assert(fp.dynarray.slice(targets) == [cpu], "fp.dynarray.slice(targets) == [cpu]");
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block), "freezeLevel(engine, root.block)");
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, parameter).related) == [cpu, gpu], "fp.dynarray.slice(ecrs.context.getComponent!(doir.core.co...");

	// Without a frozen modifier, a cross-level read sees the parser's flags, or none.
	assert(flags(engine, parameter) == doir.core.components.ast.Flags.Valueless, "flags(engine, param) == doir.core.components.ast.Flags.Va...");
	assert(flags(engine, cpu) == 0, "flags(engine, cpu) == 0");

	// A re-freeze that folds the same members leaves the entity unchanged; one that drops a member replaces the last freeze.
	immutable frozenAt = doir.query.changedAt(engine, parameter);
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block), "freezeLevel(engine, root.block)");
	assert(freezeLevel(engine, set), "freezeLevel(engine, set)");
	assert(doir.query.changedAt(engine, parameter) == frozenAt, "doir.query.changedAt(engine, param) == frozenAt");
	doir.query.beginRevision(engine);
	doir.query.evict!LiveOn(engine, LiveOn.Key([parameter, gpu], p2));
	assert(freezeLevel(engine, root.block), "freezeLevel(engine, root.block)");
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, parameter).related) == [cpu], "fp.dynarray.slice(ecrs.context.getComponent!(doir.core.co...");
	assert(doir.query.changedAt(engine, parameter) == engine.revision, "doir.query.changedAt(engine, param) == engine.revision");

	immutable target = doir.core.testing.addEntity(store);
	cast(void) doir.query.query!ModifyThenRead(engine, ModifyThenRead.Key([target], p1, p3));
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	enum prefix = "Q-Cycle: a read needs an effect of a query that is still running: ModifyThenRead";
	assert(fp.string.slice(manager.diagnostics[0].message)[0 .. prefix.length] == prefix, "fp.string.slice(manager.diagnostics[0].message)[0 .. pref...");

	// A freeze refused at any allocation fails, and the next one folds every log.
	bool refused = true;
	for (size_t count = 0; refused; ++count) {
		assert(count < 100, "n < 100");
		immutable declEntity = doir.core.testing.addEntity(store);
		assert(*doir.query.query!Modifier(engine, Modifier.Key([declEntity], p1)), "*doir.query.query!Modifier(engine, Modifier.Key([x], p1))");
		assert(*doir.query.query!Overload(engine, Overload.Key([declEntity, f], p1)), "*doir.query.query!Overload(engine, Overload.Key([x, f], p1))");
		assert(*doir.query.query!LiveOn(engine, LiveOn.Key([declEntity, cpu], p1)), "*doir.query.query!LiveOn(engine, LiveOn.Key([x, cpu], p1))");
		doir.query.beginRevision(engine);
		auto previous = fp.testing.limitAllocations(count);
		immutable frozen = freezeEntity(engine, declEntity);
		fp.testing.restoreAllocator(previous);
		assert(frozen || engine.refused, "frozen || engine.refused");
		refused = engine.refused;
		engine.refused = false;
		assert(freezeEntity(engine, declEntity), "freezeEntity(engine, x)");
		assert(flags(engine, declEntity) == modifierFlags, "flags(engine, x) == modifierFlags");
		assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.Overloads)(store, declEntity).related) == [f], "fp.dynarray.slice(ecrs.context.getComponent!(doir.core.co...");
		assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, declEntity).related) == [cpu], "fp.dynarray.slice(ecrs.context.getComponent!(doir.core.co...");
	}
}
