/// Query ownership of positioned log entries (`doir.core.logs`): the query that writes an entry owns it, so the query's re-run or eviction strips only its own entries, and its early cutoff hashes only them.
/// The logs' layout, order and owner hooks are the core's; this module adds what ties an entry to the query engine: recording it as an output, and bringing its writers up to date before a fold.
///
/// Examples:
/// ---
/// static import doir.core.logs;
/// struct Marks {
/// 	mixin doir.core.logs.Log!uint;
/// }
/// Marks marks;
/// marks.finalize();
/// ---
module doir.engine.logs;

static import bc.spinlock;
static import bc.spinlock.striped;
static import doir.components.query;
static import doir.core.logs;
static import doir.core.positions;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;


@nogc nothrow:


// --- writing -----------------------------------------------------------------

/// Adds `effect` at `at` to log component `L` on `entity`, owned by the running query, after every entry at or before `at`; adds `L` to `entity` if it has none.
/// The entry is stripped when the query runs again or is evicted.
/// Returns false on a refused allocation, which fails the running queries (`doir.query.fail`) and adds no entry.
///
/// Examples:
/// ---
/// static import doir.core.logs;
/// static import doir.core.positions;
/// static import ecrs.context;
/// static import ecrs.relation;
/// struct Marks {
/// 	mixin doir.core.logs.Log!uint;
/// }
/// struct Mark {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		return append!(Marks, uint)(engine, key.related[0], doir.core.positions.end, 4);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.query.QueryEngine engine;
/// engine.store = &store;
/// scope(exit) doir.query.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(*doir.query.query!Mark(engine, Mark.Key([entity])));
/// assert(ecrs.context.getComponent!Marks(store, entity).entries[0].effect == 4);
/// ---
package(doir) bool append(L, E)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at, E effect) {
	immutable queryEntity = doir.query.currentQuery(engine);
	assert(queryEntity != ecrs.registry.invalidEntity, "writing an effect outside a query");
	// Recorded first, so no entry exists that a reset of its owner would not strip.
	if (!doir.query.recordOutput(engine, doir.components.query.Output(ecrs.registry.componentId!L(), &doir.core.logs.removeOwnerEntries!L, &doir.core.logs.ownerHash!L, [entity]), doir.query.OutputUniqueness.shared_)) return false;
	// Other threads' queries write the same log, so it is added in the exclusive section and written behind `e`'s lock.
	if (!ecrs.context.hasComponent!L(*engine.store, entity)) {
		doir.query.beginExclusive(engine);
		immutable made = ecrs.context.ensureComponent!L(*engine.store, entity) !is null;
		doir.query.endExclusive(engine);
		if (!made) {
			doir.query.fail(engine);
			return false;
		}
	}
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, entity);
	bc.spinlock.lockForWriting(*lock);
	auto log = &ecrs.context.getForWriting!L(*engine.store, entity);
	immutable inserted = doir.core.logs.insertInOrder(engine.positions, log.entries, doir.core.logs.Entry!E([queryEntity], at, effect));
	bc.spinlock.unlockForWriting(*lock);
	if (inserted) return true;
	doir.query.fail(engine);
	return false;
}


// --- reading -----------------------------------------------------------------

/// Calls `visit` with every effect of log component `L` on `entity` visible to a read at `at`: those strictly before it, or every one for `at` of `none` (`C-Order`, `L-Freeze`).
/// Each visible entry's owner is brought up to date first, as a reader demands a producer, and the read of `entity` and of each owner is recorded, so the reader re-runs when a writer's effects change.
/// An entry owned by another query that is still running is an effect the read cannot wait for, a cycle (`Q-Cycle`): it is reported, and visited all the same.
/// Returns false if the fold may be incomplete: a refused allocation, which fails the running queries (`doir.query.fail`), or an owner that could not be brought up to date, such as one past the depth limit, which is reported.
///
/// Examples:
/// ---
/// static import doir.core.logs;
/// static import doir.core.positions;
/// static import ecrs.context;
/// struct Marks {
/// 	mixin doir.core.logs.Log!uint;
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.query.QueryEngine engine;
/// engine.store = &store;
/// scope(exit) doir.query.free(engine);
/// uint seen = 0;
/// assert(fold!(Marks, uint)(engine, ecrs.context.addEntity(store), doir.core.positions.end, (ref const uint effect) { seen |= effect; }));
/// assert(seen == 0);
/// ---
package(doir) bool fold(L, E)(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, doir.core.positions.Position at, scope void delegate(ref const E effect) @nogc nothrow visit) {
	bool complete = doir.query.read(engine, entity);
	if (!ecrs.context.hasComponent!L(*engine.store, entity)) return complete;
	immutable reader = doir.query.currentQuery(engine);
	// Other threads' queries write this log, so it is read behind `e`'s lock, which is never held across a demand.
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, entity);
	// Snapshot visible writers before refreshing so an owner stripping its entry cannot shift and skip the next writer.
	ecrs.registry.EntityId[8] inlineOwners;
	size_t inlineOwnerCount = 0;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) spilledOwners;
	scope(exit) fp.dynarray.free(spilledOwners);
	bool copiedOwners = true;
	bc.spinlock.lockForReading(*lock);
	foreach (entry; fp.dynarray.slice(ecrs.context.getComponent!L(*engine.store, entity).entries)) {
		if (!doir.core.logs.visible(engine.positions, entry.at, at)) break;
		if (spilledOwners.isNull && inlineOwnerCount < inlineOwners.length) inlineOwners[inlineOwnerCount++] = entry.owner;
		else {
			if (spilledOwners.isNull && !fp.dynarray.concatenate(spilledOwners, inlineOwners[0 .. inlineOwnerCount])) {
				copiedOwners = false;
				break;
			}
			if (!fp.dynarray.pushBack(spilledOwners, entry.owner)) {
				copiedOwners = false;
				break;
			}
		}
	}
	bc.spinlock.unlockForReading(*lock);
	if (!copiedOwners) {
		doir.query.fail(engine);
		return false;
	}
	const owners = !spilledOwners.isNull ? fp.dynarray.slice(spilledOwners) : inlineOwners[0 .. inlineOwnerCount];
	foreach (owner; owners)
		if (owner != reader && !doir.query.running(engine, owner)) complete = ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, owner).bringUpToDate(engine, owner) && complete;
	doir.core.logs.Entry!E[8] inlineEntries;
	size_t inlineEntryCount = 0;
	fp.dynarray.DynamicArray!(doir.core.logs.Entry!E) visibleEntries;
	scope(exit) fp.dynarray.free(visibleEntries);
	bool copied = true;
	bc.spinlock.lockForReading(*lock);
	foreach (entry; fp.dynarray.slice(ecrs.context.getComponent!L(*engine.store, entity).entries)) {
		if (!doir.core.logs.visible(engine.positions, entry.at, at)) break;
		if (visibleEntries.isNull && inlineEntryCount < inlineEntries.length) inlineEntries[inlineEntryCount++] = entry;
		else {
			if (visibleEntries.isNull && !fp.dynarray.concatenate(visibleEntries, inlineEntries[0 .. inlineEntryCount])) {
				copied = false;
				break;
			}
			copied = fp.dynarray.pushBack(visibleEntries, entry);
			if (!copied) break;
		}
	}
	bc.spinlock.unlockForReading(*lock);
	if (!copied) {
		doir.query.fail(engine);
		return false;
	}
	const entries = !visibleEntries.isNull ? fp.dynarray.slice(visibleEntries) : inlineEntries[0 .. inlineEntryCount];
	foreach (entry; entries) {
		if (entry.owner != reader) {
			if (doir.query.running(engine, entry.owner)) complete = doir.query.reportRunning(engine, entry.owner) && complete;
			else complete = doir.query.read(engine, entry.owner) && complete;
		}
		visit(entry.effect);
	}
	return complete;
}


version(unittest) {
	private struct TestMarks {
		mixin doir.core.logs.Log!uint;
	}

	private struct TestMark {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			return append!(TestMarks, uint)(engine, key.related[0], doir.core.positions.end, 4);
		}
	}

	// TestMarkAs(e, k) marks `e` with bit k of a 64-bit word, so many queries write one log.
	private struct TestMarkAs {
		mixin ecrs.relation.Relates!"target";
		uint bit;
	}

	private struct TestMarkOne {
		alias Key = TestMarkAs;
		alias Value = bool;
		static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			return append!(TestMarks, uint)(engine, key.target, doir.core.positions.end, key.bit);
		}
	}

	// TestFold(e) folds every bit marked on `e`.
	private struct TestFold {
		alias Key = ecrs.relation.Relation!1;
		alias Value = ulong;
		static ulong compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			ulong bits = 0;
			if (!fold!(TestMarks, uint)(engine, key.related[0], doir.core.positions.end, (ref const uint bit) { bits |= 1UL << bit; })) return 0;
			return bits;
		}
	}
}

@system unittest { // a refused append adds no entry and fails the query; the next demand appends it once
	static import fp.testing;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.query.QueryEngine engine;
	engine.store = &store;
	scope(exit) doir.query.free(engine);
	bool reachedCompute = false;
	for (size_t budget = 0;; ++budget) {
		immutable entity = ecrs.context.addEntity(store);
		auto allocator = fp.testing.limitAllocations(budget);
		auto appended = doir.query.query!TestMark(engine, TestMark.Key([entity]));
		fp.testing.restoreAllocator(allocator);
		if (appended !is null && *appended) break;
		assert(engine.refused, "engine.refused");
		auto log = ecrs.context.findComponent!TestMarks(store, entity);
		reachedCompute |= doir.query.find!TestMark(engine, TestMark.Key([entity])) != ecrs.registry.invalidEntity;
		assert(log is null || fp.dynarray.size(log.entries) == 0, "log is null || fp.dynarray.size(log.entries) == 0");
		engine.refused = false;
		doir.query.beginRevision(engine);
		assert(*doir.query.query!TestMark(engine, TestMark.Key([entity])), "*doir.query.query!TestMark(engine, TestMark.Key([e]))");
		assert(fp.dynarray.size(ecrs.context.getComponent!TestMarks(store, entity).entries) == 1, "fp.dynarray.size(ecrs.context.getComponent!TestMarks(stor...");
	}
	assert(reachedCompute, "reachedCompute");

	// A renumbering rewrites each entry's owner with its query (E-Remap).
	immutable marked = ecrs.context.addEntity(store), spare = ecrs.context.addEntity(store);
	assert(*doir.query.query!TestMark(engine, TestMark.Key([marked])), "*doir.query.query!TestMark(engine, TestMark.Key([marked]))");
	immutable owner = doir.query.find!TestMark(engine, TestMark.Key([marked]));
	assert(ecrs.context.swapEntities(store, owner, spare), "ecrs.context.swapEntities(store, owner, spare)");
	assert(ecrs.context.getComponent!TestMarks(store, marked).entries[0].owner == spare, "ecrs.context.getComponent!TestMarks(store, marked).entrie...");
}

@system unittest { // queries on many threads write one log at once, and a fold sees each entry once
	static import bc.threadpool;
	static import ecrs.schedules;
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	static bool mark(ref doir.query.QueryEngine engine, ref TestMarkAs key) @nogc nothrow {
		auto marked = doir.query.query!TestMarkOne(engine, key);
		return marked !is null && *marked;
	}
	static bool foldAll(ref doir.query.QueryEngine engine, ref TestFold.Key key) @nogc nothrow {
		auto bits = doir.query.query!TestFold(engine, key);
		return bits !is null && *bits == ulong.max;
	}
	foreach (attempt; 0 .. 16) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		immutable target = ecrs.context.addEntity(store);
		TestMarkAs[64] marks;
		foreach (i, ref manager; marks) manager = TestMarkAs([target], cast(uint) i);
		assert(ecrs.schedules.parallel!mark(engine, pool, marks[]), "ecrs.schedules.parallel!mark(engine, pool, marks[])");
		assert(!engine.refused, "!engine.refused");
		assert(fp.dynarray.size(ecrs.context.getComponent!TestMarks(store, target).entries) == marks.length, "fp.dynarray.size(ecrs.context.getComponent!TestMarks(stor...");
		// Several folds read the log at once, each bringing its writers up to date first.
		TestFold.Key[8] folds = TestFold.Key([target]);
		assert(ecrs.schedules.parallel!foldAll(engine, pool, folds[]), "ecrs.schedules.parallel!foldAll(engine, pool, folds[])");
		assert(!engine.refused, "!engine.refused");
	}
}
