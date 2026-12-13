/// Query execution, memoization, validation, cycle handling, eviction, and parallel batches.
module doir.query.execution;

static import bc.gate;
static import bc.monitor;
static import bc.platform;
static import bc.spinlock;
static import bc.spinlock.readerlock;
static import bc.spinlock.striped;
static import bc.thread;
static import bc.threadpool;
static import core.atomic;
static import diagnose;
static import doir.components.query;
static import doir.core.diagnostics;
static import doir.core.positions;
static import doir.core.strings;
static import doir.engine.locations;
import doir.query.runtime : abandon, currentQuery, fail, frameOf, markReadersStale, packVerification, read, recordDiagnostic, runsNoQuery, sendToManager, verifiedRevision, waitForRunner;
import doir.query.types : attach, attached, beginExclusive, ByQueryKey, deferringReports, detach, endExclusive, FallbackSlot, Frame, freeFallback, freeFallbacks, isQuery, joinDemand, keyHash, keysEqual, leaveDemand, local, maxThreads, notRunning, QueryEngine, QueryTable, Revision, safepoint, sharing, TableEntry, TableState, tryRunAlone, valuesEqual;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.sorting;

version(unittest) static import fp.testing;


@nogc nothrow:


// Brings stale queries up to date if no thread demands, keeping others out meanwhile.
// A failure is recorded in `edgesMissing`.
private void revalidateIfAlone(ref QueryEngine engine) {
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.staleQueued)) == 0 || !tryRunAlone(engine)) return;
	joinDemand(engine);
	cast(void) revalidateStale(engine);
	leaveDemand(engine);
	core.atomic.atomicStore(bc.platform.asShared(engine.demandsBlocked), false);
}



// --- running and validating queries ------------------------------------------

// Adds `q` to the `ReadBy` of `from` behind its lock, or drops it; a new list waits for the exclusive section.
// False on refusal.
private bool applyEdge(ref QueryEngine engine, ecrs.registry.EntityId from, ecrs.registry.EntityId queryEntity, bool added) {
	assert(from != ecrs.registry.invalidEntity, "an edge to or from no entity");
	assert(queryEntity != ecrs.registry.invalidEntity, "an edge to or from no entity");
	if (added && !ecrs.context.hasComponent!(doir.components.query.ReadBy)(*engine.store, from)) {
		beginExclusive(engine);
		immutable made = ecrs.context.ensureComponent!(doir.components.query.ReadBy)(*engine.store, from) !is null;
		endExclusive(engine);
		if (!made) return false;
	}
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, from);
	bc.spinlock.lockForWriting(*lock);
	scope(exit) bc.spinlock.unlockForWriting(*lock);
	auto list = ecrs.context.findForWriting!(doir.components.query.ReadBy)(*engine.store, from);
	assert(!added || list !is null, "adding an edge to a list that was not made");
	if (added) return fp.dynarray.pushBack(list.related, queryEntity);
	if (list is null) return true;
	auto items = fp.dynarray.slice(list.related);
	foreach (i, diagnostic; items)
		if (diagnostic == queryEntity) {
			items[i] = items[$ - 1];
			cast(void) fp.dynarray.removeLast(list.related);
			break;
		}
	return true;
}

// How many reverse edges are worth sharing among the workers.
private enum size_t parallelEdges = 4096;

// The reverse edges from partition `part` of `parts`: `queries` lists them, `reads` holds their reads, and no two shares touch one entity's `ReadBy`.
private struct BuildShare {
	const(ecrs.registry.EntityId)[] queries;
	const(ecrs.registry.EntityId)[][] reads;
	uint[] counts;
	doir.components.query.ReadBy*[] lists;
	size_t part, parts;
}

// Counts the share's edges per entity first, so each `ReadBy` is found and sized once rather than once per edge.
private bool buildShare(ref QueryEngine engine, ref BuildShare share) @trusted {
	assert(share.part < share.parts, "a share past its partition count, or reads that miss queries");
	assert(share.queries.length == share.reads.length, "a share past its partition count, or reads that miss queries");
	assert(share.counts.length == share.lists.length, "edge counts and lists that disagree");
	// As in `recordEdges`, a read renumbered to `ecrs.registry.invalidEntity` needs no edge.
	foreach (i; 0 .. share.queries.length)
		foreach (diagnostic; share.reads[i])
			if (diagnostic != ecrs.registry.invalidEntity && diagnostic % share.parts == share.part) ++share.counts[diagnostic];
	// Each list grows to its final length here; `counts` then holds where its next edge goes.
	for (size_t diagnostic = share.part; diagnostic < share.counts.length; diagnostic += share.parts) {
		if (share.counts[diagnostic] == 0) continue;
		auto list = ecrs.context.ensureComponent!(doir.components.query.ReadBy)(*engine.store, cast(ecrs.registry.EntityId) diagnostic);
		immutable had = list is null ? 0 : fp.dynarray.size(list.related);
		if (list is null || fp.dynarray.growToSize(list.related, had + share.counts[diagnostic]) is null) return false;
		share.lists[diagnostic] = list;
		share.counts[diagnostic] = cast(uint) had;
	}
	foreach (i, queryEntity; share.queries)
		foreach (diagnostic; share.reads[i])
			if (diagnostic != ecrs.registry.invalidEntity && diagnostic % share.parts == share.part) share.lists[diagnostic].related[share.counts[diagnostic]++] = queryEntity;
	for (size_t diagnostic = share.part; diagnostic < share.counts.length; diagnostic += share.parts)
		assert(share.lists[diagnostic] is null || share.counts[diagnostic] == fp.dynarray.size(share.lists[diagnostic].related), "an edge list not filled to the length it was sized for");
	return true;
}

/// Builds every reverse dependency edge (`ReadBy`) from what each query read in its last run, replacing any there were, and clears `engine.edgesMissing`, so a change is pushed to the queries it reaches from then on.
/// An engine that defers its edges (`edgesMissing` set from the start) calls it before the first edit it wants to cost in proportion to what the edit reaches; it shares the work among `engine.workers`.
/// No query may be running.
///
/// Returns false on a refused allocation, leaving `edgesMissing` set.
///
/// Params:
///   engine = Input `engine`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// engine.edgesMissing = true;
/// assert(buildDependents(engine));
/// assert(!engine.edgesMissing);
/// ---
bool buildDependents(ref QueryEngine engine) @trusted {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "buildDependents while a query runs");
	auto store = engine.store;
	auto existing = ecrs.context.getStorage(*store, ecrs.registry.componentId!(doir.components.query.ReadBy)(), doir.components.query.ReadBy.sizeof);
	if (existing is null) return false;
	foreach (entity; ecrs.storage.slotOwnersOf(*existing))
		if (entity != ecrs.registry.invalidEntity) fp.dynarray.clear(ecrs.context.getForWriting!(doir.components.query.ReadBy)(*store, entity).related);
	// Each query's reads are gathered here, so the workers never read an index list another of them may be growing.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) queries;
	fp.dynarray.DynamicArray!(const(ecrs.registry.EntityId)[]) reads;
	fp.dynarray.DynamicArray!BuildShare shares;
	scope(exit) {
		fp.dynarray.free(queries);
		fp.dynarray.free(reads);
		fp.dynarray.free(shares);
	}
	auto made = ecrs.context.getStorage(*store, ecrs.registry.componentId!(doir.components.query.Reads)(), doir.components.query.Reads.sizeof);
	if (made is null) return false;
	size_t total = 0, bound = 0;
	foreach (queryEntity; ecrs.storage.slotOwnersOf(*made)) {
		if (queryEntity == ecrs.registry.invalidEntity) continue;
		auto read = fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.Reads)(*store, queryEntity).related);
		if (!fp.dynarray.pushBack(queries, queryEntity) || !fp.dynarray.pushBack(reads, read)) return false;
		total += read.length;
		foreach (diagnostic; read) {
			if (diagnostic >= bound) bound = diagnostic + 1;
		}
	}
	auto counts = fp.pointer.allocate!uint(bound);
	auto lists = fp.pointer.allocate!(doir.components.query.ReadBy*)(bound);
	scope(exit) {
		fp.pointer.free(counts);
		fp.pointer.free(lists);
	}
	if (bound && (counts is null || lists is null)) return false;
	counts[0 .. bound] = 0;
	lists[0 .. bound] = null;
	immutable workers = engine.workers is null ? 1 : bc.threadpool.workerCount(engine.workers);
	immutable count = fp.dynarray.size(queries);
	// The shares' partitions are disjoint, so `parallel` running them inline, as it does when the pool cannot take them, builds the same edges.
	immutable reserved = total >= parallelEdges && workers >= 2 && ecrs.context.reserveConcurrentAdds!(doir.components.query.ReadBy)(*store, total);
	// Building inline after a refused share list must not take the reserved slots, which only concurrent writes count.
	if (reserved && !fp.dynarray.reserve(shares, workers)) ecrs.context.cancelConcurrentAdds(*store);
	else if (reserved) {
		foreach (worker; 0 .. workers)
			cast(void) fp.dynarray.pushBack(shares, BuildShare(queries[0 .. count], reads[0 .. count], counts[0 .. bound], lists[0 .. bound], worker, workers)); // reserved
		immutable ok = ecrs.schedules.concurrentWrites(engine, ecrs.schedules.parallel!buildShare(engine.workers, fp.dynarray.slice(shares)));
		engine.edgesMissing = !ok;
		return ok;
	}
	auto one = BuildShare(queries[0 .. count], reads[0 .. count], counts[0 .. bound], lists[0 .. bound], 0, 1);
	immutable ok = buildShare(engine, one);
	engine.edgesMissing = !ok;
	return ok;
}

// Updates `q`'s reverse edges from `before`, its previous run's reads, which this sorts, to its latest.
// Refusal sets `edgesMissing`.
private void recordEdges(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ecrs.registry.EntityId[] before) @trusted {
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing))) return; // `buildDependents` builds them from scratch
	auto now = fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.Reads)(*engine.store, queryEntity).related);
	enum EdgeDelta : ubyte { drop, add }
	bool ok = true;
	void edge(ecrs.registry.EntityId from, EdgeDelta delta) {
		// A read of an entity compaction freed was renumbered to `ecrs.registry.invalidEntity`, which never changes, so needs no edge.
		if (ok && from != ecrs.registry.invalidEntity) ok = applyEdge(engine, from, queryEntity, delta == EdgeDelta.add);
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) sorted;
	scope(exit) fp.dynarray.free(sorted);
	// A first run adds every edge unsorted; a repeated read past `read`'s window only costs a spare edge.
	if (before.length == 0) {
		foreach (diagnostic; now) edge(diagnostic, EdgeDelta.add);
	}
	else if (now.length && !fp.dynarray.concatenate(sorted, now)) ok = false;
	else {
		auto after = fp.dynarray.slice(sorted);
		std.algorithm.sorting.sort(before);
		std.algorithm.sorting.sort(after);
		size_t i = 0, j = 0;
		while (i < before.length || j < after.length) {
			immutable dropped = j == after.length || (i < before.length && before[i] < after[j]);
			immutable added = !dropped && (i == before.length || after[j] < before[i]);
			immutable diagnostic = dropped ? before[i] : after[j];
			if (dropped || added) edge(diagnostic, added ? EdgeDelta.add : EdgeDelta.drop);
			while (i < before.length && before[i] == diagnostic) ++i;
			while (j < after.length && after[j] == diagnostic) ++j;
		}
	}
	if (!ok) core.atomic.atomicStore(bc.platform.asShared(engine.edgesMissing), true);
	foreach (i; 1 .. before.length) assert(!ok || before[i - 1] <= before[i], "previous reads left unsorted");
}

private void removeProduced(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto produces = &ecrs.context.getForWriting!(doir.components.query.Outputs)(*engine.store, queryEntity);
	if (fp.dynarray.size(produces.items) == 0) return;
	beginExclusive(engine);
	foreach (item; fp.dynarray.slice(produces.items)) {
		assert(item.strip !is null, "an output with no way to strip it");
		item.strip(*engine.store, item.entity, item.component, queryEntity);
	}
	endExclusive(engine);
	fp.dynarray.clear(produces.items);
	assert(fp.dynarray.size(produces.items) == 0, "outputs left after removing them");
}

private size_t hashProduced(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "hashing the outputs of no query");
	size_t hooks = 0xcbf29ce484222325;
	foreach (item; fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.Outputs)(*engine.store, queryEntity).items)) {
		hooks = fp.algorithms.combine(hooks, item.entity);
		hooks = fp.algorithms.combine(hooks, item.component);
		// A component several queries write parts of, an effect log, is read behind its entity's lock.
		auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, item.entity);
		bc.spinlock.lockForReading(*lock);
		hooks = fp.algorithms.combine(hooks, item.hash(*engine.store, item.entity, item.component, queryEntity));
		bc.spinlock.unlockForReading(*lock);
	}
	return hooks;
}

// Removes the entities past `keep`, which the latest run no longer created.
// One the store refuses to free stays listed for later reuse or removal.
private void removeCreated(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, size_t keep) {
	auto creates = &ecrs.context.getForWriting!(doir.components.query.CreatedEntities)(*engine.store, queryEntity);
	if (fp.dynarray.size(creates.related) <= keep) return;
	beginExclusive(engine);
	while (fp.dynarray.size(creates.related) > keep && ecrs.context.removeEntity(*engine.store, *fp.dynarray.back(creates.related)))
		cast(void) fp.dynarray.removeLast(creates.related);
	endExclusive(engine);
	assert(fp.dynarray.size(creates.related) >= keep, "removed entities the latest run still created");
}

private void clearDiagnostics(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "clearing the diagnostics of no query");
	auto list = &ecrs.context.getForWriting!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity);
	foreach (ref diagnostic; fp.dynarray.slice(list.items)) doir.core.diagnostics.free(diagnostic);
	if (!list.items.isNull) fp.dynarray.clear(list.items);
	assert(fp.dynarray.size(list.items) == 0, "diagnostics left after clearing them");
}

// Reports `q`'s diagnostics, or while withholding marks `q` withheld if it or one below it, as `below` says, has any.
private void emitAll(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, bool below) {
	assert(queryEntity != ecrs.registry.invalidEntity, "reporting the diagnostics of no query");
	auto list = fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity).items);
	immutable withhold = deferringReports || engine.settling;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, queryEntity).reportsDeferred), withhold && (below || list.length));
	if (withhold) return;
	assert(!core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, queryEntity).reportsDeferred)), "reporting diagnostics still marked withheld");
	foreach (ref diagnostic; list) cast(void) sendToManager(engine, diagnostic); // a lost diagnostic is recorded in engine.refused
}

// bounded: `engine.depthLimit`, past which no query runs, so no chain of readers is longer
// Reports in serial order what was withheld at `q` and below it; one thread takes each withheld query, so none repeats.
private void flushWithheld(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto running = ecrs.context.findComponent!(doir.components.query.Claim)(*engine.store, queryEntity);
	if (running is null || !core.atomic.cas(&bc.platform.asShared(running.reportsDeferred), true, false)) return;
	// A withheld query holds diagnostics, so its reader lists it among those it reports.
	immutable count = fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.ReportingReads)(*engine.store, queryEntity).related);
	foreach (i; 0 .. count) flushWithheld(engine, ecrs.context.getComponent!(doir.components.query.ReportingReads)(*engine.store, queryEntity).related[i]);
	emitAll(engine, queryEntity, false);
}

// Rehashes a table left stale by renumbering, deduplicating colliding keys; false on refusal.
private bool rehashIfStale(Q)(ref TableState!Q table) {
	if (!table.stale) return true;
	if (!fp.hashtable.rehash(ByQueryKey!Q(), table.table, 0, fp.hashtable.KeyUniqueness.deduplicate)) return false;
	table.stale = false;
	assert(fp.hashtable.validateInvariants(ByQueryKey!Q(), table.table), "a rehashed query table that breaks its invariants");
	return true;
}

/// The query entity of `Q` at `key`, or `ecrs.registry.invalidEntity` if `Q` was never demanded there.
/// It cannot fail: when a table a renumbering left stale cannot be rehashed, it is searched entry by entry.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.query;
/// static import ecrs.context;
/// struct Never {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// assert(find!Never(engine, 1) == ecrs.registry.invalidEntity);
/// ---
package(doir) ecrs.registry.EntityId find(Q)(ref QueryEngine engine, const Q.Key key) @trusted {
	auto table = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store);
	if (table is null) return ecrs.registry.invalidEntity;
	{
		auto state = bc.monitor.read(table.state);
		if (!state.value.stale) return lookup!Q(state.value, key);
	}
	// A rehash refused leaves the table to be searched.
	auto state = bc.monitor.write(table.state);
	cast(void) rehashIfStale!Q(state.value);
	immutable queryEntity = lookup!Q(state.value, key);
	assert(queryEntity == ecrs.registry.invalidEntity || ecrs.context.hasComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity), "a table entry naming an entity that is not a query of its type");
	return queryEntity;
}

// The query entity at `key` in `table`, whose lock the caller holds.
private ecrs.registry.EntityId lookup(Q)(ref const TableState!Q table, ref const Q.Key key) @trusted {
	const(TableEntry!Q)* found = null;
	if (!table.stale) {
		immutable at = fp.hashtable.positionOf(ByQueryKey!Q(), table.table, key);
		if (at != fp.pointer.notFound) found = table.table.ptr + at;
	} else
		foreach (stored; fp.hashtable.occupied(table.table))
			if (stored.query != ecrs.registry.invalidEntity && keysEqual!Q(stored.key, key)) {
				found = stored;
				break;
			}
	assert(found is null || keysEqual!Q(found.key, key), "found an entry under another key");
	return found is null ? ecrs.registry.invalidEntity : found.query;
}

private bool appendDescription(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.string.String out_) @trusted {
	assert(ecrs.context.hasComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity), "describing an entity that is not a query of this type");
	immutable before = fp.string.size(out_);
	if (!fp.string.concatenate(out_, __traits(identifier, Q))) return false;
	assert(fp.string.size(out_) > before, "a description that named nothing");
	auto key = &ecrs.context.getComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity).key;
	static if (__traits(hasMember, Q, "describeKey")) {
		return Q.describeKey(*key, out_);
	} else static if (__traits(isIntegral, Q.Key)) {
		static if (__traits(isUnsigned, Q.Key)) auto text = fp.string.format("(%llu)", cast(ulong) *key);
		else auto text = fp.string.format("(%lld)", cast(long) *key);
		if (text.isNull) return false;
		auto formatted = text.get;
		scope(exit) fp.string.free(formatted);
		return fp.string.concatenate(out_, fp.string.slice(formatted));
	} else return true;
}

// The table of `Q`'s query entities, made in the exclusive section on its first use.
// Null on a refused allocation.
private QueryTable!Q* tableFor(Q)(ref QueryEngine engine) @trusted {
	if (auto table = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store)) return table;
	beginExclusive(engine);
	scope(exit) endExclusive(engine);
	if (auto raced = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store)) return raced;
	auto fresh = fp.hashtable.create!(TableEntry!Q)();
	if (fresh.isNull) return null;
	auto table = ecrs.context.addSingleton!(QueryTable!Q)(*engine.store);
	if (table is null) {
		fp.hashtable.free(fresh);
		return null;
	}
	bc.monitor.write(table.state).value.table = fresh;
	assert(ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store) is table, "a second table for one query type");
	return table;
}

private void noteStale(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	Q.onStale(engine, ecrs.context.getComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity).key);
}

// Attaches `Q`'s query components to new entity `q` in an exclusive section; removes `q` and returns false on refusal.
private bool addSpareQuery(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(ecrs.context.inExclusive(*engine.store), "making spare queries outside the exclusive section");
	assert(queryEntity != ecrs.registry.invalidEntity, "making a spare of no entity, or of a query already");
	assert(!ecrs.context.hasComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity), "making a spare of no entity, or of a query already");
	auto store = engine.store;
	auto info = ecrs.context.addComponent!(doir.components.query.QueryKey!Q)(*store, queryEntity) is null ? null : ecrs.context.addComponent!(doir.components.query.Hooks)(*store, queryEntity);
	static if (__traits(hasMember, Q, "onStale")) enum stale = &noteStale!Q;
	else enum doir.components.query.StaleFunction stale = null;
	if (info !is null) *info = doir.components.query.Hooks(&bringUpToDate!Q, &reset!Q, &appendDescription!Q, stale);
	if (info !is null
		&& ecrs.context.addComponent!(doir.components.query.ChangedAt)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.Verification)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.Reads)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.ReportingReads)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.Outputs)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.CreatedEntities)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.QueryDiagnostics)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.Claim)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(doir.components.query.QueryValue!Q)(*store, queryEntity) !is null)
		return true;
	cast(void) ecrs.context.removeEntity(*store, queryEntity); // if refused, an orphan nothing reaches
	return false;
}

// The most spares one batch makes; each batch doubles the last, so adding n query entities of one type takes about log n exclusive sections.
private enum size_t maxSpares = 4096;

// The query entity of `Q` at `key`, or a spare taking it, a batch of spares being made when none is left.
// `ecrs.registry.invalidEntity` on refusal.
private ecrs.registry.EntityId findOrAdd(Q)(ref QueryEngine engine, ref const Q.Key key) @trusted {
	immutable found = find!Q(engine, key);
	if (found != ecrs.registry.invalidEntity) return found;
	auto table = tableFor!Q(engine);
	if (table is null) return ecrs.registry.invalidEntity;
	for (;;) {
		size_t count;
		{
			auto state = bc.monitor.write(table.state);
			if (!rehashIfStale!Q(state.value)) return ecrs.registry.invalidEntity;
			immutable raced = lookup!Q(state.value, key);
			if (raced != ecrs.registry.invalidEntity) return raced;
			if (fp.dynarray.size(state.value.spareQueries.related) != 0) {
				immutable queryEntity = *fp.dynarray.back(state.value.spareQueries.related);
				assert(queryEntity != ecrs.registry.invalidEntity, "a spare query that was removed");
				ecrs.context.getForWriting!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity).key = key;
				// An entry whose query a renumbering removed is reused.
				if (auto dead = fp.hashtable.find(ByQueryKey!Q(), state.value.table, key)) dead.related[0] = queryEntity;
				else if (fp.hashtable.insert(ByQueryKey!Q(), state.value.table, TableEntry!Q([queryEntity], key)) is null) return ecrs.registry.invalidEntity;
				cast(void) fp.dynarray.removeLast(state.value.spareQueries.related);
				assert(lookup!Q(state.value, key) == queryEntity, "a query added that its key does not find");
				return queryEntity;
			}
			immutable last = state.value.lastSpareBatch;
			count = last == 0 ? 1 : (2 * last < maxSpares ? 2 * last : maxSpares);
			assert(count >= 1, "a spare batch outside 1 .. maxSpares");
			assert(count <= maxSpares, "a spare batch outside 1 .. maxSpares");
			state.value.lastSpareBatch = count;
		}
		// The table's lock is released first: a thread waiting on it would hold the shared section, which `beginExclusive` waits for.
		beginExclusive(engine);
		// Never a freed id: one a query read as an input may still be listed in its `Reads`, and must not answer as a query.
		immutable first = ecrs.context.addEntities(*engine.store, count);
		size_t made = 0;
		{
			auto spares = bc.monitor.write(table.state);
			for (; first != ecrs.registry.invalidEntity && made < count; ++made) {
				immutable queryEntity = cast(ecrs.registry.EntityId) (first + made);
				if (!addSpareQuery!Q(engine, queryEntity)) break;
				if (!fp.dynarray.pushBack(spares.value.spareQueries.related, queryEntity)) {
					cast(void) ecrs.context.removeEntity(*engine.store, queryEntity); // if refused, an orphan nothing reaches
					break;
				}
			}
		}
		// The batch's ids past the one that failed were never made into queries.
		if (first != ecrs.registry.invalidEntity)
			foreach (unused; made + 1 .. count) cast(void) ecrs.context.removeEntity(*engine.store, cast(ecrs.registry.EntityId) (first + unused)); // if refused, an orphan nothing reaches
		endExclusive(engine);
		if (made == 0) return ecrs.registry.invalidEntity;
	}
}

/// How to fix a `Q-Cycle` chain, the closing note of its report.
package(doir) enum cycleHint = "each query in the chain needs the next; break the loop by removing one of those dependencies, such as an import that leads back to its own file";

/// How to fix demands nested past the depth limit, the closing note of its report.
package(doir) enum depthHint = "nest these declarations or imports less deeply, or raise the engine's depth limit";

// Records a `Q-Cycle` error naming the frames from `from` up and back.
// On refusal returns false, failing the running queries so none memoizes without it.
private bool reportChain(ref QueryEngine engine, const(char)[] headline, size_t from) {
	assert(from < fp.dynarray.size(local.stack), "a chain starting past the running queries");
	assert(headline.length > 0, "a chain with no headline");
	auto copiedHeadline = fp.string.clone(headline);
	if (copiedHeadline.isNull) {
		fail(engine);
		return false;
	}
	auto message = copiedHeadline.get;
	copiedHeadline.nullify();
	bool built = true;
	auto stack = local.stack;
	foreach (frame; stack[from .. fp.dynarray.size(stack)])
		built = built && ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, frame.query).appendDescription(engine, frame.query, message)
			&& fp.string.concatenate(message, " -> ");
	immutable head = stack[from].query;
	built = built && ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, head).appendDescription(engine, head, message);
	auto copiedHint = built ? fp.string.clone(cycleHint) : typeof(copiedHeadline).init;
	auto hint = copiedHint.get(fp.string.String.init);
	if (!hint.isNull) return recordDiagnostic(engine, doir.core.diagnostics.Diagnostic([ecrs.registry.invalidEntity], diagnose.Kind.error, message, hint));
	fp.string.free(message);
	fail(engine);
	return false;
}

// Records an `IL-Chain` error for demands nested past the depth limit at `q`, failing the running queries on a refused allocation as `reportChain` does.
private void reportDepth(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(fp.dynarray.size(local.stack) >= engine.depthLimit, "reporting the depth limit before it was reached");
	assert(queryEntity != ecrs.registry.invalidEntity, "the depth limit reached at no query");
	auto copiedMessage = fp.string.format("IL-Chain: queries nest deeper than the limit of %llu at ", cast(ulong) engine.depthLimit);
	if (copiedMessage.isNull) {
		fail(engine);
		return;
	}
	auto message = copiedMessage.get;
	const bool built = ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, queryEntity).appendDescription(engine, queryEntity, message);
	auto copiedHint = built ? fp.string.clone(depthHint) : typeof(copiedMessage).init;
	auto hint = copiedHint.get(fp.string.String.init);
	if (!hint.isNull) cast(void) recordDiagnostic(engine, doir.core.diagnostics.Diagnostic([ecrs.registry.invalidEntity], diagnose.Kind.error, message, hint)); // fails the running queries itself
	else {
		fp.string.free(message);
		fail(engine);
	}
}

/// Whether query entity `queryEntity` is running: on the stack, below or at the innermost query.
///
/// Examples:
/// ---
/// import doir.query;
/// QueryEngine engine;
/// assert(!running(engine, 1));
/// ---
package(doir) bool running(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	return frameOf(engine, queryEntity) != notRunning;
}

/// Reports, on the innermost query, that it needs an effect of running query `queryEntity` (`Q-Cycle`), naming the chain from `queryEntity` up, and marks that chain as part of a cycle.
/// Returns false on a refused allocation, which fails the running queries (`fail`) rather than lose the report.
///
/// Examples:
/// ---
/// import doir.query;
/// static import fp.dynarray;
/// static import diagnose;
/// static import ecrs.context;
/// struct Waits {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow {
/// 		assert(reportRunning(engine, currentQuery(engine)));
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// QueryEngine engine;
/// engine.store = &store;
/// engine.diagnostics = &manager;
/// scope(exit) free(engine);
/// assert(*query!Waits(engine, 0) == 0);
/// assert(fp.dynarray.size(manager.diagnostics) == 1);
/// ---
package(doir) bool reportRunning(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	immutable hooks = frameOf(engine, queryEntity);
	assert(hooks != notRunning, "reporting a cycle through a query this thread does not run");
	assert(hooks < fp.dynarray.size(local.stack), "a cycle's frame past the running queries");
	if (deferringReports) {
		abandon(engine);
		return false;
	}
	foreach (ref frame; local.stack[hooks .. fp.dynarray.size(local.stack)]) frame.cycle = true;
	return reportChain(engine, "Q-Cycle: a read needs an effect of a query that is still running: ", hooks);
}

// True if no dependency changed since `q` was verified, refreshing dependencies first (early cutoff); sets `withheld` and appends deferred diagnostics to `reporting`.
// False on refusal.
private bool dependenciesUnchanged(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref bool withheld, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting) {
	immutable verified = ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity).revision;
	assert(verified != 0, "checking the dependencies of a query never verified, or verified in the future");
	assert(verified <= engine.revision, "checking the dependencies of a query never verified, or verified in the future");
	immutable count = fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.Reads)(*engine.store, queryEntity).related);
	foreach (i; 0 .. count) {
		immutable diagnostic = ecrs.context.getComponent!(doir.components.query.Reads)(*engine.store, queryEntity).related[i];
		auto info = ecrs.context.findComponent!(doir.components.query.Hooks)(*engine.store, diagnostic);
		if (info !is null) {
			if (!info.bringUpToDate(engine, diagnostic)) return false;
			withheld = withheld || core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, diagnostic).reportsDeferred));
			if (core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, diagnostic).reports)) && !fp.dynarray.pushBack(reporting, diagnostic)) return false;
		}
		auto changed = ecrs.context.findComponent!(doir.components.query.ChangedAt)(*engine.store, diagnostic);
		if (changed !is null && core.atomic.atomicLoad(bc.platform.asShared(changed.revision)) > verified) return false;
		assert(changed is null || core.atomic.atomicLoad(bc.platform.asShared(changed.revision)) <= engine.revision, "an entity changed in a revision not yet begun");
	}
	return true;
}

// Whether `q` is current without checking dependencies: run before, not stale, no edge missing, not in a cycle; reuse still walks its diagnostics (`ReportingReads`).
private bool reusableUnchecked(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "reusing no query");
	auto verified = &ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity);
	immutable state = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
	return (state >> 1) != 0 && (state & 1) == 0
		&& !core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing)) && !ecrs.context.hasComponent!(doir.components.query.InCycle)(*engine.store, queryEntity);
}

// Whether `q` is current and no query below it holds diagnostics, so reusing it visits nothing.
private bool reusableSilently(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	return reusableUnchecked(engine, queryEntity) && !core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity).reportsBelow));
}

// Atomically confirms `q` in `engine.revision` without claiming it when it is current, not stale, and holds no diagnostics; fails cleanly if `markReadersStale` races.
private bool tryReuseSilently(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing)) || ecrs.context.hasComponent!(doir.components.query.InCycle)(*engine.store, queryEntity)) return false;
	auto verified = &ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity);
	if (core.atomic.atomicLoad(bc.platform.asShared(verified.reports)) || core.atomic.atomicLoad(bc.platform.asShared(verified.reportsBelow))) return false;
	immutable current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
	if ((current >> 1) == 0 || (current & 1) != 0) return false;
	return core.atomic.cas(&bc.platform.asShared(verified.state), current, packVerification(engine.revision));
}

// Marks `q` current in this revision with `reporting` (swapped with the old list); clears stale atomically.
private void markVerified(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting) {
	assert(engine.revision != 0, "verifying in revision 0, which reads as never verified");
	auto verified = &ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity);
	auto list = &ecrs.context.getForWriting!(doir.components.query.ReportingReads)(*engine.store, queryEntity).related;
	auto old = *list;
	*list = reporting;
	reporting = old;
	old = typeof(old).init;
	immutable below = fp.dynarray.size(*list) != 0;
	immutable reports = below || fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity).items);
	// Whether it reports is not part of its value, so its readers, which may be reused without walking to it, are told when that changes.
	immutable flipped = reports != core.atomic.atomicLoad(bc.platform.asShared(verified.reports));
	core.atomic.atomicStore(bc.platform.asShared(verified.reportsBelow), below);
	core.atomic.atomicStore(bc.platform.asShared(verified.reports), reports);
	if (flipped) markReadersStale(engine, queryEntity);
	core.atomic.atomicStore(bc.platform.asShared(verified.state), packVerification(engine.revision));
	assert(core.atomic.atomicLoad(bc.platform.asShared(verified.reports)) == reports, "whether a query reports changed under its verification");
}

private void clearProvisional(ref QueryEngine engine, ecrs.registry.EntityId produced) {
	if (!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(*engine.store, produced)) return;
	beginExclusive(engine);
	cast(void) ecrs.context.removeComponent!(doir.components.query.ProvisionalOn)(*engine.store, produced);
	endExclusive(engine);
	assert(!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(*engine.store, produced), "a provisional mark that survived clearing");
}

// Settles queries resting on `self`'s fallback, moving those a lower fallback still holds up.
// Returns false on refusal, discarding any it could not move.
private bool settleProvisional(ref QueryEngine engine, ref Frame self, size_t index, bool fallbackHeld) {
	if (!self.usedAsHead) return true;
	assert(self.head == notRunning || self.head <= index, "a frame whose head is above it");
	bool moved = true;
	immutable lower = self.head < index;
	foreach (produced; fp.dynarray.slice(self.provisional)) {
		if (fallbackHeld && lower && moved) {
			ecrs.context.getForWriting!(doir.components.query.ProvisionalOn)(*engine.store, produced).head = local.stack[self.head].query;
			if (fp.dynarray.pushBack(local.stack[self.head].provisional, produced)) continue;
			moved = false;
		}
		clearProvisional(engine, produced);
		if (!fallbackHeld || lower) ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, produced).reset(engine, produced);
	}
	fp.dynarray.free(self.provisional);
	return moved;
}

// Marks `q` provisional if it rests on a lower frame's fallback, and tags it if its run joined a cycle.
// Returns false on refusal.
private bool markCycle(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref Frame self, size_t index) {
	assert(self.query == queryEntity, "marking a cycle on a frame of another query");
	if (self.head < index) {
		auto head = &local.stack[self.head];
		beginExclusive(engine);
		auto mark = ecrs.context.ensureComponent!(doir.components.query.ProvisionalOn)(*engine.store, queryEntity);
		endExclusive(engine);
		if (mark is null) return false;
		mark.head = head.query;
		if (!fp.dynarray.pushBack(head.provisional, queryEntity)) {
			clearProvisional(engine, queryEntity);
			return false;
		}
	}
	immutable tagged = ecrs.context.hasComponent!(doir.components.query.InCycle)(*engine.store, queryEntity);
	if (self.cycle == tagged) return true;
	beginExclusive(engine);
	scope(exit) endExclusive(engine);
	if (self.cycle) return ecrs.context.addComponent!(doir.components.query.InCycle)(*engine.store, queryEntity) !is null;
	cast(void) ecrs.context.removeComponent!(doir.components.query.InCycle)(*engine.store, queryEntity);
	return true;
}

// Stores `value`, taken over, as `q`'s; if it or what `q` produced changed (early cutoff), records the revision and marks `q`'s readers stale.
private void storeValue(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref Q.Value value, bool fresh) {
	auto store = engine.store;
	auto stored = &ecrs.context.getForWriting!(doir.components.query.QueryValue!Q)(*store, queryEntity);
	immutable hash = hashProduced(engine, queryEntity);
	auto produces = &ecrs.context.getForWriting!(doir.components.query.Outputs)(*store, queryEntity);
	bool changed = fresh || produces.hash != hash;
	produces.hash = hash;
	if (fresh || !valuesEqual!Q(stored.value, value)) {
		fp.lifecycle.moveInto(stored.value, value);
		changed = true;
	} else fp.lifecycle.endLifetime(value);
	if (!changed) return;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getForWriting!(doir.components.query.ChangedAt)(*store, queryEntity).revision), engine.revision);
	markReadersStale(engine, queryEntity);
}

private void clearBeforeExecute(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto store = engine.store;
	immutable hasOutputs = fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.Outputs)(*store, queryEntity).items) != 0;
	immutable hasProvisional = ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(*store, queryEntity);
	if (hasOutputs || hasProvisional) {
		beginExclusive(engine);
		if (hasOutputs) removeProduced(engine, queryEntity);
		if (hasProvisional) clearProvisional(engine, queryEntity);
		endExclusive(engine);
	}
	clearDiagnostics(engine, queryEntity);
}

private bool checkCycleFallback(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref const Q.Key key, bool usedAsHead) {
	static if (__traits(hasMember, Q, "cycleFallback")) {
		if (!usedAsHead) return true;
		auto assumed = Q.cycleFallback(engine, key);
		immutable held = valuesEqual!Q(ecrs.context.getComponent!(doir.components.query.QueryValue!Q)(*engine.store, queryEntity).value, assumed);
		fp.lifecycle.endLifetime(assumed);
		return held;
	} else {
		return true;
	}
}

// Runs `q`, claimed by this thread, and stores its value.
// False, leaving `q` reset, if a refused allocation failed the run.
private bool execute(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto store = engine.store;
	assert(frameOf(engine, queryEntity) == notRunning, "running a query that is already running");
	assert(core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*store, queryEntity).owner)) == local.self, "running a query this thread has not claimed");
	clearBeforeExecute(engine, queryEntity);
	// What it read before is kept to update its reverse edges against.
	auto deps = &ecrs.context.getForWriting!(doir.components.query.Reads)(*store, queryEntity);
	auto before = deps.related;
	deps.related = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
	scope(exit) fp.dynarray.free(before);
	immutable fresh = ecrs.context.getComponent!(doir.components.query.Verification)(*store, queryEntity).revision == 0;

	Frame pushed;
	pushed.query = queryEntity;
	if (!fp.dynarray.pushBack(local.stack, pushed)) {
		deps.related = before;
		before = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
		fail(engine);
		reset!Q(engine, queryEntity);
		return false;
	}
	auto running = &ecrs.context.getForWriting!(doir.components.query.Claim)(*store, queryEntity);
	immutable ownFrame = fp.dynarray.size(local.stack) - 1;
	running.frame = ownFrame;
	auto key = ecrs.context.getComponent!(doir.components.query.QueryKey!Q)(*store, queryEntity).key;
	auto value = Q.compute(engine, key);
	assert(fp.dynarray.size(local.stack) == ownFrame + 1, "query frame was not on top when it returned");
	assert(fp.dynarray.back(local.stack).query == queryEntity, "query frame was not on top when it returned");
	auto topSlot = fp.dynarray.back(local.stack);
	auto frame = *topSlot;
	*topSlot = Frame.init;
	scope(exit) {
		fp.dynarray.free(frame.reporting); // or the list `markVerified` replaced with it
		freeFallbacks(frame.fallbacks);
	}
	cast(void) fp.dynarray.removeLast(local.stack);
	running = &ecrs.context.getForWriting!(doir.components.query.Claim)(*store, queryEntity);
	running.frame = notRunning;
	immutable index = fp.dynarray.size(local.stack);

	if (frame.refused) {
		// It keeps what it read before, which its reverse edges still list.
		deps = &ecrs.context.getForWriting!(doir.components.query.Reads)(*store, queryEntity);
		fp.dynarray.free(deps.related);
		deps.related = before;
		before = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
		fp.lifecycle.endLifetime(value);
		cast(void) settleProvisional(engine, frame, index, false);
		reset!Q(engine, queryEntity);
		return false;
	}
	assert(frame.query == queryEntity, "frame popped for another query, or at another depth");
	assert(index == ownFrame, "frame popped for another query, or at another depth");
	removeCreated(engine, queryEntity, frame.created);
	recordEdges(engine, queryEntity, fp.dynarray.slice(before));
	storeValue!Q(engine, queryEntity, value, fresh);

	immutable fallbackHeld = checkCycleFallback!Q(engine, queryEntity, key, frame.usedAsHead);
	if (!settleProvisional(engine, frame, index, fallbackHeld) || !markCycle(engine, queryEntity, frame, index)) {
		fail(engine);
		reset!Q(engine, queryEntity);
		return false;
	}
	emitAll(engine, queryEntity, frame.reportsDeferredBelow);
	markVerified(engine, queryEntity, frame.reporting);
	assert(verifiedRevision(ecrs.context.getComponent!(doir.components.query.Verification)(*store, queryEntity)) == engine.revision, "run left its query unverified");
	assert(!ecrs.context.hasComponent!(doir.components.query.ProvisionalOn)(*store, queryEntity) || frame.head < index, "query marked provisional that rests on no lower fallback");
	return true;
}

// A query verified in this revision is reused; one withholding nothing reports what other threads withheld below it.
private bool flushReusedReports(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(verifiedRevision(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity)) == engine.revision, "reusing a query not verified in this revision");
	if (!deferringReports && !engine.settling) flushWithheld(engine, queryEntity);
	return true;
}

// Brings `q` up to date, claiming it or waiting for its runner.
// False if this thread runs it, past the depth limit, or failing.
private bool bringUpToDate(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (frameOf(engine, queryEntity) != notRunning) return false;
	auto store = engine.store;
	if (verifiedRevision(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity)) == engine.revision) return flushReusedReports(engine, queryEntity);
	// Nothing runs an unchanged query, so confirming one with no diagnostics to report needs no claim.
	if (tryReuseSilently(engine, queryEntity)) return true;
	auto running = &ecrs.context.getComponent!(doir.components.query.Claim)(*store, queryEntity);
	bool claimed = false;
	for (;;) {
		if (verifiedRevision(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity)) == engine.revision) return flushReusedReports(engine, queryEntity);
		// Met again while this thread validates it: as one thread alone would, the recursion stops at the depth limit.
		if (core.atomic.atomicLoad(bc.platform.asShared(running.owner)) == local.self) break;
		if (core.atomic.cas(&bc.platform.asShared(running.owner), 0u, local.self)) {
			claimed = true;
			break;
		}
		if (!waitForRunner(engine, queryEntity)) return false;
	}
	scope(exit) if (claimed) core.atomic.atomicStore(bc.platform.asShared(running.owner), 0u);
	if (verifiedRevision(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity)) == engine.revision) return flushReusedReports(engine, queryEntity);
	if (reusableSilently(engine, queryEntity)) {
		emitAll(engine, queryEntity, false);
		core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*store, queryEntity).state), packVerification(engine.revision));
		return true;
	}
	if (local.depth >= engine.depthLimit) {
		if (deferringReports) {
			abandon(engine);
			return false;
		}
		reportDepth(engine, queryEntity);
		return false;
	}
	assert(local.depth < engine.depthLimit, "validating past the depth limit");
	++local.depth;
	scope(exit) --local.depth;
	// Current, so nothing it read changed: only the queries below it holding diagnostics are visited, to report them in order.
	if (reusableUnchecked(engine, queryEntity)) {
		bool withheld = false;
		for (size_t i = 0; i < fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.ReportingReads)(*store, queryEntity).related); ++i) {
			immutable diagnostic = ecrs.context.getComponent!(doir.components.query.ReportingReads)(*store, queryEntity).related[i];
			if (!ecrs.context.getComponent!(doir.components.query.Hooks)(*store, diagnostic).bringUpToDate(engine, diagnostic)) return false;
			withheld = withheld || core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*store, diagnostic).reportsDeferred));
		}
		emitAll(engine, queryEntity, withheld);
		core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*store, queryEntity).state), packVerification(engine.revision));
		return true;
	}
	bool withheld;
	withheld = false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting;
	scope(exit) fp.dynarray.free(reporting);
	if (ecrs.context.getComponent!(doir.components.query.Verification)(*store, queryEntity).revision == 0 || ecrs.context.hasComponent!(doir.components.query.InCycle)(*store, queryEntity)
		|| !dependenciesUnchanged(engine, queryEntity, withheld, reporting))
		return execute!Q(engine, queryEntity);
	assert(claimed || core.atomic.atomicLoad(bc.platform.asShared(running.owner)) == local.self, "verifying a query this thread does not hold");
	emitAll(engine, queryEntity, withheld);
	markVerified(engine, queryEntity, reporting);
	return true;
}

private void reset(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(frameOf(engine, queryEntity) == notRunning, "resetting a query that is running");
	assert(ecrs.context.hasComponent!(doir.components.query.QueryValue!Q)(*engine.store, queryEntity), "resetting an entity that is not a query of this type");
	removeProduced(engine, queryEntity);
	removeCreated(engine, queryEntity, 0);
	clearDiagnostics(engine, queryEntity);
	clearProvisional(engine, queryEntity);
	// The value stays as a component, emptied, so re-running `q` never adds one.
	auto stored = &ecrs.context.getForWriting!(doir.components.query.QueryValue!Q)(*engine.store, queryEntity);
	fp.lifecycle.endLifetime(stored.value);
	stored.value = Q.Value.init;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity).state), ulong(0));
	// Its next run may answer differently.
	markReadersStale(engine, queryEntity);
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.Outputs)(*engine.store, queryEntity).items) == 0, "reset query kept its outputs");
}

// A demand for `q`, which is running in frame `h`: every frame from `h` up is part of the cycle.
private const(Q.Value)* cycle(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, size_t hooks) {
	assert(fp.dynarray.size(local.stack) > 0, "cycle through a frame past the running queries");
	assert(hooks < fp.dynarray.size(local.stack), "cycle through a frame past the running queries");
	assert(local.stack[hooks].query == queryEntity, "cycle frame runs another query");
	immutable top = fp.dynarray.size(local.stack) - 1;
	foreach (ref frame; local.stack[hooks .. top + 1]) frame.cycle = true;
	if (!read(engine, queryEntity)) return null;
	static if (__traits(hasMember, Q, "cycleFallback")) {
		auto slot = fp.pointer.allocate!(Q.Value)(1);
		if (slot is null) {
			fail(engine);
			return null;
		}
		*slot = Q.cycleFallback(engine, ecrs.context.getComponent!(doir.components.query.QueryKey!Q)(*engine.store, queryEntity).key);
		if (!fp.dynarray.pushBack(local.stack[top].fallbacks, FallbackSlot(slot, &freeFallback!(Q.Value)))) {
			fp.lifecycle.endLifetime(*slot);
			fp.pointer.free(slot);
			fail(engine);
			return null;
		}
		local.stack[hooks].usedAsHead = true;
		if (hooks < top && hooks < local.stack[top].head) local.stack[top].head = hooks;
		return slot;
	} else {
		cast(void) reportChain(engine, "Q-Cycle: a query needs its own answer: ", hooks); // the demand returns null either way
		return null;
	}
}

// `query` once the calling thread holds the shared section.
private const(Q.Value)* demand(Q)(ref QueryEngine engine, ref const Q.Key key) {
	immutable queryEntity = findOrAdd!Q(engine, key);
	if (queryEntity == ecrs.registry.invalidEntity) {
		fail(engine);
		return null;
	}
	immutable hooks = frameOf(engine, queryEntity);
	if (hooks != notRunning) {
		if (!deferringReports) return cycle!Q(engine, queryEntity, hooks);
		abandon(engine);
		return null;
	}
	if (!bringUpToDate!Q(engine, queryEntity) || !read(engine, queryEntity)) return null;
	if (!runsNoQuery(engine) && core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Verification)(*engine.store, queryEntity).reports))) {
		auto top = fp.dynarray.back(local.stack);
		immutable count = fp.dynarray.size(top.reporting);
		if ((count == 0 || top.reporting[count - 1] != queryEntity) && !fp.dynarray.pushBack(top.reporting, queryEntity)) {
			fail(engine);
			return null;
		}
	}
	if ((deferringReports || engine.settling) && !runsNoQuery(engine) && core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, queryEntity).reportsDeferred)))
		fp.dynarray.back(local.stack).reportsDeferredBelow = true;
	return &ecrs.context.getComponent!(doir.components.query.QueryValue!Q)(*engine.store, queryEntity).value;
}

/// The value of `Q` at `key`, computed on first demand and re-validated against the current revision on every later one.
/// Records the read in the running query, if any.
///
/// Any thread may demand at once.
/// A query two threads need runs once, the second waiting for the first, as rustc's `QueryLatch` does; waits that loop across threads are a cycle (`Q-Cycle`), which the thread with the highest owner id in the loop breaks by giving its demand up and making it again once the others have gone on, so it meets the cycle on one thread as a single-threaded engine would.
/// A top-level demand first settles stale queries (`revalidateStale`) if no other thread demands; concurrent demands are as independent of each other as a `demandEach` batch's.
/// Diagnostics are reported as each demand finds them, so concurrent demands' interleave; `demandEach` keeps the order of its keys.
///
/// A demand for a query that is already running is a cycle (`Q-Cycle`).
/// If `Q` declares `cycleFallback`, the demand gets that value, and every query whose value rests on it stays provisional until the running one finishes: if its answer equals the fallback they are kept, and otherwise they are reset, to run again on their next demand.
/// This suits a fallback that assumes the coinductive answer, as structural equivalence assumes a pair under comparison equal (`S-Struct`, `TF-Self`).
/// Without a fallback, the cycle is reported as an error naming the chain of queries that closes it, and the demand returns null.
/// A demand nested deeper than `engine.depthLimit` is reported and returns null too, rather than overflowing the stack.
/// So does a demand whose run, or any run below it, met a refused allocation (`fail`); then `engine.refused` is set.
///
/// The pointer is valid while the query entity exists, holding the value of its latest run in this revision, or for a fallback, until the calling thread's next fallback of `Q`.
///
/// Params:
///   engine = Input `engine`.
///   key = Input `key`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// struct Loop {
/// 	alias Key = int;
/// 	alias Value = bool;
/// 	static bool compute(ref QueryEngine engine, int key) @nogc nothrow { return query!Loop(engine, key) is null; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(*query!Loop(engine, 1)); // the inner demand saw the cycle
/// ---
const(Q.Value)* query(Q)(ref QueryEngine engine, Q.Key key) if (isQuery!Q) {
	assert(engine.store !is null, "demanding on an engine with no store");
	if (!runsNoQuery(engine)) {
		safepoint(engine);
		return demand!Q(engine, key);
	}
	// A demand given up to break a wait cycle starts again, once the threads it waited on have gone on.
	immutable reading = sharing(engine);
	for (;;) {
		if (reading) safepoint(engine);
		else beginReading(engine);
		local.abandoned = false;
		auto value = demand!Q(engine, key);
		immutable abandoned = local.abandoned;
		if (!reading) endReading(engine);
		assert(reading == sharing(engine), "a demand that changed whether this thread shares the engine");
		if (!abandoned || deferringReports) return value;
		bc.thread.yield();
	}
}

/// Brings `queryEntity` up to date via its `Hooks.bringUpToDate`, entering a reading session if called outside any active demand.
package(doir) bool refreshQuery(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	immutable needsReading = runsNoQuery(engine) && !sharing(engine);
	if (needsReading) beginReading(engine);
	immutable ok = ecrs.context.getComponent!(doir.components.query.Hooks)(*engine.store, queryEntity).bringUpToDate(engine, queryEntity);
	if (needsReading) endReading(engine);
	return ok;
}

/// Joins the shared section of `engine` outside any demand, until `endReading`, so the calling thread may read the store while other threads demand, as a system's function reading components between its demands must.
/// Demands made meanwhile nest in it.
/// It counts as demanding: no input commit, new revision or renumbering happens until it ends.
/// The calling thread must not be running a query or already reading.
///
/// Params:
///   engine = Input `engine`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// beginReading(engine);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// endReading(engine);
/// ---
void beginReading(ref QueryEngine engine) {
	assert(runsNoQuery(engine), "reading inside a query or another reading");
	assert(!sharing(engine), "reading inside a query or another reading");
	// A top-level demand starts here too, settling first if no other thread demands.
	for (;;) {
		revalidateIfAlone(engine);
		joinDemand(engine);
		if (!core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked))) {
			assert(sharing(engine), "reading without sharing the engine");
			return;
		}
		leaveDemand(engine);
		while (core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked))) bc.thread.yield();
	}
}

/// Ditto
///
/// Params:
///   engine = Input `engine`.
void endReading(ref QueryEngine engine) {
	assert(sharing(engine), "endReading without beginReading");
	assert(runsNoQuery(engine), "endReading without beginReading");
	leaveDemand(engine);
	assert(!sharing(engine), "still sharing the engine after endReading");
}

/// Brings every stale query that another query reads up to date (`markReadersStale`), so that afterwards a query that is not stale is current and is reused without visiting its dependencies.
/// One nothing reads stays stale until it is demanded, as everything not reached by a change stays unrun.
/// One whose value changes marks its dependents stale in turn; one that keeps its value stops the change there (early cutoff).
/// Their diagnostics are withheld until a demand reaches them, to be reported in the order that demand would report them.
/// Each stale query of a type declaring `static void onStale(ref QueryEngine, Key)` is passed to it as it is taken, whether or not anything reads it, as a system learns which of its memos to visit (`doir.schedules.runSystem`); it runs on the settling thread alone, and may write the store but not change its structure.
/// A top-level demand calls it first when no other thread demands, keeping any from starting until it is done.
///
/// Returns false if a demand failed, a refused allocation or a `Q-Cycle` past the depth limit; `engine.edgesMissing` is then set, so no query is reused unchecked.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// QueryEngine engine;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(revalidateStale(engine));
/// ---
package(doir) bool revalidateStale(ref QueryEngine engine) {
	assert(runsNoQuery(engine), "settling inside a query");
	if (!attached(engine) || !local.holding) {
		revalidateIfAlone(engine);
		return !core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing));
	}
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked)), "settling while other threads may demand");
	if (fp.dynarray.size(bc.monitor.read(engine.staleQueue).value) == 0) return true;
	engine.settling = true;
	scope(exit) engine.settling = false;
	for (;;) {
		ecrs.registry.EntityId queryEntity;
		// Popped under a brief hold: refreshing `q` below may queue more.
		{
			auto pending = bc.monitor.write(engine.staleQueue);
			if (fp.dynarray.size(pending.value) == 0) break;
			queryEntity = *fp.dynarray.back(pending.value);
			cast(void) fp.dynarray.removeLast(pending.value);
		}
		assert(core.atomic.atomicLoad(bc.platform.asShared(engine.staleQueued)) > 0, "more stale queries popped than were queued");
		core.atomic.atomicOp!"-="(bc.platform.asShared(engine.staleQueued), 1);
		const verified = ecrs.context.findComponent!(doir.components.query.Verification)(*engine.store, queryEntity);
		auto info = ecrs.context.findComponent!(doir.components.query.Hooks)(*engine.store, queryEntity);
		if (info !is null && info.stale !is null) info.stale(engine, queryEntity);
		// One never run or reset since runs when demanded, and one nothing reads cannot pass a change on, so it waits for its demand too.
		auto readers = ecrs.context.findComponent!(doir.components.query.ReadBy)(*engine.store, queryEntity);
		if (verified is null || info is null || verified.revision == 0 || !verified.stale || readers is null || fp.dynarray.size(readers.related) == 0) continue;
		if (!info.bringUpToDate(engine, queryEntity)) {
			engine.edgesMissing = true;
			fp.dynarray.clear(bc.monitor.write(engine.staleQueue).value);
			core.atomic.atomicStore(bc.platform.asShared(engine.staleQueued), size_t(0));
			return false;
		}
	}
	return true;
}

/// Frees what the query entity of `Q` at `key` holds: its value, diagnostics, the components it produced and the entities it created.
/// The entity keeps its key and `ChangedAt`, so dependents still see it, and the next demand re-runs it.
/// Does nothing if `Q` was never demanded at `key`.
///
/// Params:
///   engine = Input `engine`.
///   key = Input `key`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// struct Halve {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key / 2; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(*query!Halve(engine, 2) == 1);
/// evict!Halve(engine, 2);
/// assert(*query!Halve(engine, 2) == 1);
/// ---
void evict(Q)(ref QueryEngine engine, Q.Key key) if (isQuery!Q) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "evicting while threads demand");
	immutable queryEntity = find!Q(engine, key);
	if (queryEntity == ecrs.registry.invalidEntity) return;
	reset!Q(engine, queryEntity);
	assert(!reusableUnchecked(engine, queryEntity), "an evicted query still reusable");
}

/// Whether `Q` at `key` holds a value a demand would reuse without running anything or checking its dependencies: nothing it depends on changed since it was last verified.
/// A demand still walks to the queries below it that hold diagnostics, to report them, visiting only those (`ReportingReads`).
/// A walk over many queries can skip those, and batch the rest with `demandEach`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// struct Third {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key / 3; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(!upToDate!Third(engine, 3));
/// assert(*query!Third(engine, 3) == 1);
/// assert(upToDate!Third(engine, 3));
/// ---
package(doir) bool upToDate(Q)(ref QueryEngine engine, const Q.Key key) if (isQuery!Q) {
	revalidateIfAlone(engine);
	immutable queryEntity = find!Q(engine, key);
	return queryEntity != ecrs.registry.invalidEntity && reusableUnchecked(engine, queryEntity);
}

// A run of a batch's keys one worker demands in turn, and which of them it gave up.
private struct Share(Q) {
	const(Q.Key)[] keys;
	bool[] gaveUp;
}

// A batch's share on a worker: its diagnostics withheld for the batch's order, its cycles left to the serial pass.
private bool demandShare(Q)(ref QueryEngine engine, ref Share!Q share) {
	assert(share.keys.length == share.gaveUp.length, "a share whose keys and outcomes disagree");
	immutable outer = deferringReports;
	deferringReports = true;
	scope(exit) deferringReports = outer;
	// One section for the share, so its demands nest in it rather than each joining the engine.
	beginReading(engine);
	scope(exit) endReading(engine);
	foreach (i, ref key; share.keys) {
		cast(void) query!Q(engine, key);
		share.gaveUp[i] = local.abandoned;
	}
	return !core.atomic.atomicLoad(bc.platform.asShared(engine.refused));
}

// Shares per worker, so one finishing early takes another; each share is a pool job, dearer than a reused demand.
private enum size_t sharesPerWorker = 8;

/// Demands `Q` at each of `keys`, as calling `query` on each in turn would, its diagnostics reported in that order, but on `engine.workers` when it has two or more, through `ecrs.schedules.parallel`: each worker takes demands as it frees up, withholding their diagnostics, and a query two of them need runs once while the other waits for it.
/// A worker meeting a cycle (`Q-Cycle`) or the depth limit gives its demand up.
/// The calling thread then demands each key in order, finishing what workers gave up and reporting what they withheld, so a batch reports what one thread would, in the same order.
/// Values are read afterwards with `query`, which finds them up to date.
/// The calling thread must not be running a query.
///
/// Returns false if an allocation was refused, as `engine.refused` records; some demands then keep no value.
///
/// Params:
///   engine = Input `engine`.
///   keys = Input `keys`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import bc.threadpool;
/// static import ecrs.context;
/// struct Twice {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return 2 * key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// engine.workers = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(engine.workers);
/// scope(exit) free(engine);
/// immutable int[3] keys = [1, 2, 3];
/// assert(demandEach!Twice(engine, keys[]));
/// assert(*query!Twice(engine, 3) == 6);
/// ---
bool demandEach(Q)(ref QueryEngine engine, const(Q.Key)[] keys) @trusted if (isQuery!Q) {
	assert(runsNoQuery(engine), "a batch of demands inside a query");
	revalidateIfAlone(engine);
	immutable workers = engine.workers is null ? 1 : bc.threadpool.workerCount(engine.workers);
	bool serially() {
		foreach (key; keys)
			if (query!Q(engine, key) is null && core.atomic.atomicLoad(bc.platform.asShared(engine.refused))) return false;
		return !core.atomic.atomicLoad(bc.platform.asShared(engine.refused));
	}
	if (workers < 2 || keys.length < 2) return serially();
	immutable count = keys.length < workers * sharesPerWorker ? keys.length : workers * sharesPerWorker;
	mixin fp.pointer.allocateOnStack!(Share!Q, "shares", "count"); // at most `sharesPerWorker` per worker
	auto gaveUp = fp.dynarray.create!bool(keys.length);
	scope(exit) fp.dynarray.free(gaveUp);
	if (gaveUp.isNull) return serially();
	auto gaveUpSlice = fp.dynarray.slice(gaveUp);
	foreach (i; 0 .. count) {
		immutable from = keys.length * i / count, to = keys.length * (i + 1) / count;
		assert(from <= to, "a share past the batch");
		assert(to <= keys.length, "a share past the batch");
		shares[i] = Share!Q(keys[from .. to], gaveUpSlice[from .. to]);
	}
	assert(count >= 1, "more shares than the workers take");
	assert(count <= workers * sharesPerWorker, "more shares than the workers take");
	gaveUpSlice[0 .. keys.length] = true; // a share the pool never ran gave up every demand
	cast(void) ecrs.schedules.parallel!(demandShare!Q)(engine, engine.workers, shares[0 .. count]);
	// Each demand given up runs here, and every other reports what the workers withheld below it, in order.
	foreach (i, ref key; keys) {
		if (gaveUp[i]) {
			if (query!Q(engine, key) is null && core.atomic.atomicLoad(bc.platform.asShared(engine.refused))) return false;
		} else {
			immutable queryEntity = find!Q(engine, key);
			if (queryEntity != ecrs.registry.invalidEntity) flushWithheld(engine, queryEntity);
		}
	}
	return !core.atomic.atomicLoad(bc.platform.asShared(engine.refused));
}


