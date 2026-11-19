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
/// 		immutable t = key.related[0];
/// 		return applyFlags(engine, t, doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end), doir.core.components.ast.Flags.ReadOnly);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable t = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Modify(engine, Modify.Key([t])));
/// assert(flagsAt(engine, t, doir.core.positions.root).get == 0);
/// assert(flagsAt(engine, t, doir.core.positions.end).get == doir.core.components.ast.Flags.ReadOnly);
/// ---
module doir.effects;

static import std.typecons;

static import fp.dynarray;
static import fp.lifecycle;
version(unittest) static import fp.testing;

static import ecrs.context;
static import ecrs.relation;

static import doir.engine.logs;
static import doir.core.positions;
static import doir.query;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.effects;

public import ecrs.registry : EntityId, invalidEntity;
public import doir.core.positions : Position;

@nogc nothrow:



// --- writing effects ---------------------------------------------------------

/// Adds `flags` to declaration `e` at position `at` on behalf of the running query, a comptime evaluation, which owns the effect (`M-Lexical`, `C-Order`).
/// Reads at or before `at` do not see it.
/// Returns false on a refused allocation, which fails the running queries (`doir.query.fail`).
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
/// immutable e = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Pure(engine, Pure.Key([e])));
/// assert(flagsAt(engine, e, doir.core.positions.end).get == doir.core.components.ast.Flags.Pure);
/// ---
bool applyFlags(ref doir.query.QueryEngine engine, EntityId e, Position at, uint flags) {
	assert(at != doir.core.positions.end);
	return doir.engine.logs.append!(doir.core.components.effects.FlagsLog, uint)(engine, e, at, flags);
}

/// Adds `member` to overload set `set` at position `at` on behalf of the running query (`TF-Overload`, `C-Order`).
/// Returns false on a refused allocation, as `applyFlags` does.
///
/// Examples:
/// ---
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
/// EntityId* members = null;
/// scope(exit) fp.dynarray.free(members);
/// assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, doir.core.positions.end, members));
/// assert(fp.dynarray.slice(members) == [f]);
/// ---
bool addOverload(ref doir.query.QueryEngine engine, EntityId set, Position at, EntityId member) {
	assert(at != doir.core.positions.end);
	return doir.engine.logs.append!(doir.core.components.effects.OverloadsLog, ecrs.relation.Relation!1)(engine, set, at, ecrs.relation.Relation!1([member]));
}

/// Makes declaration `e` live on `target` from position `at` on behalf of the running query (`T-Live`, `C-Order`).
/// Returns false on a refused allocation, as `applyFlags` does.
///
/// Examples:
/// ---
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
/// immutable e = ecrs.context.addEntity(store), gpu = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Live(engine, Live.Key([e, gpu])));
/// EntityId* targets = null;
/// scope(exit) fp.dynarray.free(targets);
/// assert(entitiesAt!(doir.core.components.effects.OnLog)(engine, e, doir.core.positions.end, targets));
/// assert(fp.dynarray.slice(targets) == [gpu]);
/// ---
bool liveOn(ref doir.query.QueryEngine engine, EntityId e, Position at, EntityId target) {
	assert(at != doir.core.positions.end);
	return doir.engine.logs.append!(doir.core.components.effects.OnLog, ecrs.relation.Relation!1)(engine, e, at, ecrs.relation.Relation!1([target]));
}


// --- positioned reads --------------------------------------------------------

/// The flags of declaration `e` as a read at `at` sees them: the parser's `Flags` with every modifier strictly before `at` (`M-Lexical`, `L-Freeze`); `none` sees every modifier.
/// Inside a query, records the reads it makes; a modifier owned by a query still running is a cycle (`Q-Cycle`), reported.
/// Returns null if the answer may be incomplete: a refused allocation, which fails the running queries (`doir.query.fail`), or a modifier's query that could not be brought up to date, which is reported.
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
/// immutable e = ecrs.context.addEntity(store);
/// assert(doir.core.builders.addFlags(store, e, doir.core.components.ast.Flags.Export));
/// assert(flagsAt(engine, e, doir.core.positions.end).get == doir.core.components.ast.Flags.Export);
/// ---
std.typecons.Nullable!uint flagsAt(ref doir.query.QueryEngine engine, EntityId e, Position at) {
	auto own = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, e);
	uint out_ = own is null ? 0 : own.flags;
	if (!doir.engine.logs.fold!(doir.core.components.effects.FlagsLog, uint)(engine, e, at, (ref const uint flags) { out_ |= flags; })) return typeof(return).init;
	return typeof(return)(out_);
}

/// Appends to `out_` the entities log `L` holds for `e` as a read at `at` sees them, in position order, each once: the members of overload set `e` for `OverloadsLog` (`TF-Overload`), or the targets `compile_for` gave declaration `e` for `OnLog` (`T-Live`) (`C-Order`).
/// Records reads as `flagsAt` does, and returns false where it returns null or an append is refused.
///
/// Examples:
/// ---
/// static import doir.core.components.effects;
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.query;
/// static import doir.core.positions;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// EntityId* members = null;
/// scope(exit) fp.dynarray.free(members);
/// assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, ecrs.context.addEntity(store), doir.core.positions.end, members));
/// assert(fp.dynarray.length(members) == 0);
/// ---
bool entitiesAt(L)(ref doir.query.QueryEngine engine, EntityId e, Position at, ref EntityId* out_) if (is(L == doir.core.components.effects.OverloadsLog) || is(L == doir.core.components.effects.OnLog)) {
	bool appended = true;
	immutable folded = doir.engine.logs.fold!(L, ecrs.relation.Relation!1)(engine, e, at, (ref const ecrs.relation.Relation!1 effect) {
		immutable member = effect.related[0];
		foreach (existing; fp.dynarray.slice(out_))
			if (existing == member) return;
		if (fp.dynarray.pushBack(out_, member)) return;
		if (appended) doir.query.fail(engine);
		appended = false;
	});
	return folded && appended;
}


// --- freezing ----------------------------------------------------------------

/// The flags of a frozen declaration, read by entity alone (`L-Freeze`): its `FrozenFlags`, or the parser's `Flags` if no freeze has folded a modifier into it.
/// Records the read of `e`.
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
/// immutable e = ecrs.context.addEntity(store);
/// assert(doir.core.builders.addFlags(store, e, doir.core.components.ast.Flags.Export));
/// assert(flags(engine, e) == doir.core.components.ast.Flags.Export);
/// ---
uint flags(ref doir.query.QueryEngine engine, EntityId e) {
	cast(void) doir.query.read(engine, e); // a refusal fails the running queries, discarding this answer
	if (auto frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(*engine.store, e)) return frozen.flags;
	if (auto own = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*engine.store, e)) return own.flags;
	return 0;
}

// Takes over folded `value` as `e`'s frozen `C`; outside a query, an input commit marking a differing value changed.
// Returns false on refusal, releasing `value`.
private bool writeFrozen(C)(ref doir.query.QueryEngine engine, EntityId e, ref C value) {
	immutable inside = doir.query.currentQuery(engine) != invalidEntity;
	bool changed = true;
	auto slot = ecrs.context.findForWriting!C(*engine.store, e);
	if (slot !is null) {
		changed = !fp.lifecycle.equal(*slot, value);
		fp.lifecycle.endLifetime(*slot);
	} else slot = inside ? doir.query.produce!C(engine, e) : ecrs.context.addComponent!C(*engine.store, e);
	if (slot is null) {
		if (!inside) doir.query.fail(engine);
		fp.lifecycle.endLifetime(value);
		return false;
	}
	*slot = value;
	return !changed || inside || doir.query.markChanged(engine, e);
}

/// Folds every log on `e` into the plain component cross-level queries read: `FrozenFlags`, `Overloads` and `On` (`L-Freeze`).
/// A log-less `e` gets none.
/// Outside a query it is an input commit: call it after `beginRevision`, and it marks `e` changed when a folded value differs from the last freeze.
/// Inside a query, such as an import (`I-Import`), the components it adds are that query's.
/// Returns false if a fold was incomplete or an allocation was refused, which fails the running queries (see `flagsAt`); `e` may then hold some of its frozen components, from this freeze or the last.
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
/// immutable e = ecrs.context.addEntity(store);
/// assert(freezeEntity(engine, e));
/// assert(!ecrs.context.hasComponent!(doir.core.components.effects.FrozenFlags)(store, e));
/// ---
bool freezeEntity(ref doir.query.QueryEngine engine, EntityId e) {
	if (ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(*engine.store, e)) {
		immutable flags = flagsAt(engine, e, doir.core.positions.end);
		if (flags.isNull) return false;
		auto frozen = doir.core.components.effects.FrozenFlags(flags.get);
		if (!writeFrozen(engine, e, frozen)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.effects.OverloadsLog)(*engine.store, e)) {
		doir.core.components.effects.Overloads members;
		if (!entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, e, doir.core.positions.end, members.related)) {
			fp.lifecycle.endLifetime(members);
			return false;
		}
		if (!writeFrozen(engine, e, members)) return false;
	}
	if (ecrs.context.hasComponent!(doir.core.components.effects.OnLog)(*engine.store, e)) {
		doir.core.components.effects.On targets;
		if (!entitiesAt!(doir.core.components.effects.OnLog)(engine, e, doir.core.positions.end, targets.related)) {
			fp.lifecycle.endLifetime(targets);
			return false;
		}
		if (!writeFrozen(engine, e, targets)) return false;
	}
	return true;
}

/// Freezes `root` and every declaration below it, its blocks' contents and function types' parameters, as `freezeEntity` does (`L-Freeze`): once a level's comptime has terminated, every other reader sees one final answer.
/// Returns false on the first entity `freezeEntity` fails on, or on a refused allocation of its own, which fails the running queries (`doir.query.fail`); the entities before it stay frozen.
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
bool freezeLevel(ref doir.query.QueryEngine engine, EntityId root) {
	EntityId* pending = null;
	scope(exit) fp.dynarray.free(pending);
	bool grew = fp.dynarray.pushBack(pending, root);
	while (grew && fp.dynarray.length(pending) > 0) {
		immutable e = *fp.dynarray.back(pending);
		cast(void) fp.dynarray.removeLast(pending);
		if (!freezeEntity(engine, e)) return false;
		if (auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, e))
			grew = fp.dynarray.concatenate(pending, fp.dynarray.slice(block.related));
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*engine.store, e))
			if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*engine.store, e))
				grew = grew && fp.dynarray.concatenate(pending, fp.dynarray.slice(inputs.related));
	}
	if (!grew) doir.query.fail(engine);
	return grew;
}


version(unittest) {
	static import fp.string;

	static import diagnose;

	static import doir.core.strings;
	static import doir.core.testing;
	static import doir.core.positions;

	private __gshared int modifierRuns, readRuns;
	private __gshared uint modifierFlags = doir.core.components.ast.Flags.ReadOnly;

	// The modifier line `std.pointers.read_only(t)` at position `at`, a comptime evaluation keyed by ⟨entity, position⟩.
	private struct Modifier {
		struct Key {
			mixin ecrs.relation.Relates!"target";
			Position at;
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
			Position at;
		}
		alias Value = uint;
		static uint compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++readRuns;
			return flagsAt(engine, key.target, key.at).get(0);
		}
	}

	// A modifier at `at` that first demands a read further down, which sees its effect: a cycle.
	private struct ModifyThenRead {
		struct Key {
			mixin ecrs.relation.Relates!"target";
			Position at, later;
		}
		alias Value = uint;
		static uint compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(applyFlags(engine, key.target, key.at, doir.core.components.ast.Flags.Pure));
			return *doir.query.query!ReadFlags(engine, ReadFlags.Key([key.target], key.later));
		}
	}

	private struct Overload {
		struct Key {
			mixin ecrs.relation.Relates!("set", "member");
			Position at;
		}
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(addOverload(engine, key.set, key.at, key.member));
			return true;
		}
	}

	// The line `std.targets.compile_for(e, target)` at position `at`.
	private struct LiveOn {
		struct Key {
			mixin ecrs.relation.Relates!("declaration", "target");
			Position at;
		}
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			assert(liveOn(engine, key.declaration, key.at, key.target));
			return true;
		}
	}
}

unittest { // a read before a modifier's position sees the type unmodified, even when demand evaluated the modifier first
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);

	// t : type = {} ; x : _ = read(t) ; _ : _ = std.pointers.read_only(t) ; y : _ = read(t)
	auto root = doir.core.builders.createRoot(store);
	immutable t = doir.core.builders.pushAggregate(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1)).block;
	assert(doir.core.builders.addFlags(store, t, doir.core.components.ast.Flags.Export));
	assert(doir.query.markChanged(engine, t));
	immutable pt = doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	immutable px = doir.core.positions.between(engine.positions, doir.core.positions.root, pt, doir.core.positions.end);
	immutable pm = doir.core.positions.between(engine.positions, doir.core.positions.root, px, doir.core.positions.end);
	immutable py = doir.core.positions.between(engine.positions, doir.core.positions.root, pm, doir.core.positions.end);

	// Demand runs the modifier on line 3 before the read on line 2.
	modifierRuns = readRuns = 0;
	assert(*doir.query.query!Modifier(engine, Modifier.Key([t], pm)));
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px)) == doir.core.components.ast.Flags.Export);
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly));
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], pm)) == doir.core.components.ast.Flags.Export);

	// Freezing folds the log once; cross-level reads by entity alone see every modifier.
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block));
	assert(ecrs.context.getComponent!(doir.core.components.effects.FrozenFlags)(store, t).flags == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly));
	assert(flags(engine, t) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly));
	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, t).flags == doir.core.components.ast.Flags.Export);

	// Freezing marked `t` changed, so its in-level reads re-validate here, cut off by their equal values.
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly));
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px)) == doir.core.components.ast.Flags.Export);

	// The modifier re-runs with a different effect: the read after it re-runs, the one before it does not, and a re-freeze drops the old bit.
	doir.query.beginRevision(engine);
	modifierFlags = doir.core.components.ast.Flags.Packed;
	doir.query.evict!Modifier(engine, Modifier.Key([t], pm));
	readRuns = 0;
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed));
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([t], px)) == doir.core.components.ast.Flags.Export);
	assert(readRuns == 1);
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block));
	assert(flags(engine, t) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed));
	modifierFlags = doir.core.components.ast.Flags.ReadOnly;

	// A renumbering rewrites the logs and positioned keys with everything else (E-Remap).
	immutable spare = doir.core.testing.addEntity(store);
	assert(ecrs.context.swapEntities(store, t, spare));
	assert(doir.query.find!ReadFlags(engine, ReadFlags.Key([spare], py)) != invalidEntity);
	assert(*doir.query.query!ReadFlags(engine, ReadFlags.Key([spare], py)) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed));
	assert(flagsAt(engine, spare, px).get == doir.core.components.ast.Flags.Export);

	// A modifier whose allocation is refused fails, leaving no entry its re-run would not strip; the next demand applies it once.
	size_t n = 0;
	for (bool refused = true; refused;) {
		immutable fresh = doir.core.testing.addEntity(store);
		assert(doir.core.builders.addFlags(store, fresh, doir.core.components.ast.Flags.Export));
		assert(doir.query.markChanged(engine, fresh));
		auto previous = fp.testing.limitAllocations(n++);
		auto applied = doir.query.query!Modifier(engine, Modifier.Key([fresh], pm));
		fp.testing.restoreAllocator(previous);
		assert(applied is null ? engine.refused : *applied);
		refused = engine.refused;
		engine.refused = false;
		assert(*doir.query.query!Modifier(engine, Modifier.Key([fresh], pm)));
		assert(fp.dynarray.length(ecrs.context.getComponent!(doir.core.components.effects.FlagsLog)(store, fresh).entries) == 1);
		assert(flagsAt(engine, fresh, py).get == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly));
	}
}

unittest { // overload sets fold in position order; a read needing a running query's effect is a cycle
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
	assert(*doir.query.query!Overload(engine, Overload.Key([set, g], p2)));
	assert(*doir.query.query!Overload(engine, Overload.Key([set, f], p1)));
	EntityId* members = null;
	scope(exit) fp.dynarray.free(members);
	assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, p3, members));
	assert(fp.dynarray.slice(members) == [f, g]);
	fp.dynarray.clear(members);
	assert(entitiesAt!(doir.core.components.effects.OverloadsLog)(engine, set, p2, members));
	assert(fp.dynarray.slice(members) == [f]);
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, set));
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.Overloads)(store, set).related) == [f, g]);

	// Targets fold the same way, and freezing reaches a function type's parameters (T-Live, L-Freeze).
	auto root = doir.core.builders.createRoot(store);
	immutable functionType = doir.core.builders.pushFunctionType(root, doir.core.strings.StringId(0), doir.core.strings.StringId(1));
	immutable param = doir.core.builders.pushParameter(store, functionType, doir.core.strings.StringId(2), doir.core.strings.StringId(3));
	immutable cpu = doir.core.testing.addEntity(store), gpu = doir.core.testing.addEntity(store);
	assert(*doir.query.query!LiveOn(engine, LiveOn.Key([param, gpu], p2)));
	assert(*doir.query.query!LiveOn(engine, LiveOn.Key([param, cpu], p1)));
	EntityId* targets = null;
	scope(exit) fp.dynarray.free(targets);
	assert(entitiesAt!(doir.core.components.effects.OnLog)(engine, param, p2, targets));
	assert(fp.dynarray.slice(targets) == [cpu]);
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block));
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, param).related) == [cpu, gpu]);

	// Without a frozen modifier, a cross-level read sees the parser's flags, or none.
	assert(flags(engine, param) == doir.core.components.ast.Flags.Valueless);
	assert(flags(engine, cpu) == 0);

	// A re-freeze that folds the same members leaves the entity unchanged; one that drops a member replaces the last freeze.
	immutable frozenAt = doir.query.changedAt(engine, param);
	doir.query.beginRevision(engine);
	assert(freezeLevel(engine, root.block));
	assert(freezeLevel(engine, set));
	assert(doir.query.changedAt(engine, param) == frozenAt);
	doir.query.beginRevision(engine);
	doir.query.evict!LiveOn(engine, LiveOn.Key([param, gpu], p2));
	assert(freezeLevel(engine, root.block));
	assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, param).related) == [cpu]);
	assert(doir.query.changedAt(engine, param) == engine.revision);

	immutable t = doir.core.testing.addEntity(store);
	cast(void) doir.query.query!ModifyThenRead(engine, ModifyThenRead.Key([t], p1, p3));
	assert(fp.dynarray.length(manager.diagnostics) == 1);
	enum prefix = "Q-Cycle: a read needs an effect of a query that is still running: ModifyThenRead";
	assert(fp.string.slice(manager.diagnostics[0].message)[0 .. prefix.length] == prefix);

	// A freeze refused at any allocation fails, and the next one folds every log.
	bool refused = true;
	for (size_t n = 0; refused; ++n) {
		assert(n < 100);
		immutable x = doir.core.testing.addEntity(store);
		assert(*doir.query.query!Modifier(engine, Modifier.Key([x], p1)));
		assert(*doir.query.query!Overload(engine, Overload.Key([x, f], p1)));
		assert(*doir.query.query!LiveOn(engine, LiveOn.Key([x, cpu], p1)));
		doir.query.beginRevision(engine);
		auto previous = fp.testing.limitAllocations(n);
		immutable frozen = freezeEntity(engine, x);
		fp.testing.restoreAllocator(previous);
		assert(frozen || engine.refused);
		refused = engine.refused;
		engine.refused = false;
		assert(freezeEntity(engine, x));
		assert(flags(engine, x) == modifierFlags);
		assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.Overloads)(store, x).related) == [f]);
		assert(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.effects.On)(store, x).related) == [cpu]);
	}
}
