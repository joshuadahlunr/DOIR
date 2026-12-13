/// Active-query reads, outputs, diagnostics, inputs, change tracking, and renumbering.
module doir.query.runtime;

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
static import doir.query.execution;
import doir.query.types : attached, beginExclusive, ChangeLog, deferringReports, endExclusive, FallbackSlot, Frame, joinDemand, leaveDemand, local, maxThreads, notRunning, QueryEngine, QueryTable, Revision, safepoint, sharing, tryRunAlone;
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


// --- the running query -------------------------------------------------------

/// Whether the calling thread runs no query on `engine`, as the entry points that must not run inside one assert.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(runsNoQuery(engine));
/// ---
package(doir) bool runsNoQuery(ref QueryEngine engine) {
	return !attached(engine) || fp.dynarray.size(local.stack) == 0;
}

/// Internal helper shared within this package.
package(doir.query) size_t frameOf(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "the frame of no query");
	if (runsNoQuery(engine)) return notRunning;
	auto running = ecrs.context.findComponent!(doir.components.query.Claim)(*engine.store, queryEntity);
	if (running is null || core.atomic.atomicLoad(bc.platform.asShared(running.owner)) != local.self) return notRunning;
	assert(running.frame == notRunning || (running.frame < fp.dynarray.size(local.stack) && local.stack[running.frame].query == queryEntity), "a claim naming a frame that runs another query");
	return running.frame;
}

/// Reports a refused allocation the running query met on its own, outside the engine's calls: it and every query below it fail, keeping no value, and `engine.refused` is set.
/// The whole stack fails because a query failing alone could memoize a value built on a failed demand's null.
/// Its `compute` should then return at once; the value it returns is discarded.
///
/// Params:
///   engine = Input `engine`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import fp.dynarray;
/// static import ecrs.context;
/// struct Grow {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow {
/// 		fail(engine); // as if a pushBack of its own had been refused
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(query!Grow(engine, 1) is null);
/// assert(engine.refused);
/// ---
void fail(ref QueryEngine engine) {
	// A null from a demand given up to break a wait cycle is no refusal, though the query seeing it may call this.
	if (!attached(engine) || !local.abandoned) core.atomic.atomicStore(bc.platform.asShared(engine.refused), true);
	if (attached(engine)) {
		foreach (ref frame; fp.dynarray.slice(local.stack)) frame.refused = true;
	}
}

/// Gives up this thread's demand to break a wait cycle: its running queries fail without setting `engine.refused`, and it starts again.
package(doir.query) void abandon(ref QueryEngine engine) {
	assert(attached(engine), "abandoning a demand this thread does not make");
	assert(local.holding, "abandoning a demand this thread does not make");
	local.abandoned = true;
	foreach (ref frame; fp.dynarray.slice(local.stack)) frame.refused = true;
}

/// Waits until no thread runs `queryEntity` (rustc's `QueryLatch`), outside the shared section; false if this thread gives up its demand to break a wait cycle.
package(doir.query) bool waitForRunner(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(local.self >= 1, "waiting with an owner id outside 1 .. maxThreads");
	assert(local.self <= maxThreads, "waiting with an owner id outside 1 .. maxThreads");
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.waitingOn[local.self])) == ecrs.registry.invalidEntity, "a thread waiting on two queries at once");
	auto running = &ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, queryEntity);
	core.atomic.atomicStore(bc.platform.asShared(engine.waitingOn[local.self]), queryEntity);
	scope(exit) core.atomic.atomicStore(bc.platform.asShared(engine.waitingOn[local.self]), ecrs.registry.invalidEntity);
	for (;;) {
		uint owner = core.atomic.atomicLoad(bc.platform.asShared(running.owner));
		if (owner == 0) return true;
		uint highest = local.self;
		// Each hop is another thread, so a chain longer than the threads loops among others, who find it themselves.
		for (size_t hops = 0; owner != 0 && hops <= maxThreads; ++hops) {
			if (owner == local.self) {
				if (highest != local.self && !deferringReports) break;
				abandon(engine);
				return false;
			}
			if (owner > highest) highest = owner;
			immutable next = core.atomic.atomicLoad(bc.platform.asShared(engine.waitingOn[owner]));
			if (next == ecrs.registry.invalidEntity) break;
			owner = core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(doir.components.query.Claim)(*engine.store, next).owner));
		}
		safepoint(engine);
		bc.thread.yield();
	}
}

/// The running query entity whose run is innermost on the calling thread, or `ecrs.registry.invalidEntity` outside any query.
///
/// Params:
///   engine = Input `engine`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(currentQuery(engine) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId currentQuery(ref QueryEngine engine) {
	assert(runsNoQuery(engine) || local.holding, "a query running on a thread that does not share the engine");
	immutable queryEntity = runsNoQuery(engine) ? ecrs.registry.invalidEntity : fp.dynarray.back(local.stack).query;
	assert(runsNoQuery(engine) || queryEntity != ecrs.registry.invalidEntity, "a running frame for no query");
	return queryEntity;
}

/// How many of a query's latest reads `read` searches for a repeat.
package(doir.query) enum size_t recentReads = 16;

/// Records that the running query read entity `entity`, so a later change to `entity` re-runs it.
/// Reads made outside any query are not recorded.
/// If `entity` is a provisional answer, the running query's value rests on the same cycle fallback (`Q-Cycle`); one resting on another thread's running query is waited for, until that query keeps or discards it.
/// Do not record reads of `SourceSpan` or `ByteRange`: spans are untracked.
/// Returns false on a refused allocation, which fails the running queries (`fail`), and when the wait loops back across threads, which gives the demand up to run again.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.relation;
/// static import ecrs.context;
/// struct Count {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, Key key) @nogc nothrow {
/// 		immutable input = key.related[0];
/// 		if (!read(engine, input)) return 0;
/// 		return cast(int) doir.query.changedAt(engine, input);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// immutable input = ecrs.context.addEntity(store);
/// assert(doir.query.markChanged(engine, input));
/// assert(*query!Count(engine, Count.Key([input])) == 1);
/// doir.query.beginRevision(engine);
/// assert(doir.query.markChanged(engine, input));
/// assert(*query!Count(engine, Count.Key([input])) == 2);
/// ---
bool read(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	if (runsNoQuery(engine)) return true;
	auto stack = local.stack;
	immutable count = fp.dynarray.size(stack);
	assert(count > 0, "a stack deeper than the depth limit");
	assert(count <= engine.depthLimit + 1, "a stack deeper than the depth limit");
	auto top = &stack[count - 1];
	if (top.query == entity) return true;
	assert(entity != ecrs.registry.invalidEntity, "reading no entity");
	for (;;) {
		auto provisional = ecrs.context.findComponent!(doir.components.query.ProvisionalOn)(*engine.store, entity);
		if (provisional is null) break;
		immutable hooks = frameOf(engine, provisional.head);
		if (hooks == notRunning) {
			if (!waitForRunner(engine, provisional.head)) return false;
			continue;
		}
		// A batch's worker leaves a cycle, or the depth limit, to the batch's serial pass, which meets it in key order (Q-Cycle).
		if (deferringReports) {
			abandon(engine);
			return false;
		}
		top.cycle = true;
		if (hooks < count - 1 && hooks < top.head) top.head = hooks;
		break;
	}
	auto deps = &ecrs.context.getForWriting!(doir.components.query.Reads)(*engine.store, top.query);
	// Only the latest reads are searched, so recording thousands stays linear; a repeat further back only costs a re-check.
	auto recorded = fp.dynarray.slice(deps.related);
	foreach (diagnostic; recorded[recorded.length > recentReads ? recorded.length - recentReads : 0 .. $])
		if (diagnostic == entity) return true;
	if (fp.dynarray.pushBack(deps.related, entity)) {
		assert(*fp.dynarray.back(deps.related) == entity, "a read recorded as another entity");
		return true;
	}
	fail(engine);
	return false;
}

/// Packs a fresh (non-stale) verification `revision` into one atomic word.
package(doir.query) ulong packVerification(Revision revision) @nogc nothrow {
	return revision << 1;
}

/// Loads the verified revision from `verified` atomically.
package(doir.query) Revision verifiedRevision(ref const doir.components.query.Verification verified) @nogc nothrow {
	return core.atomic.atomicLoad(bc.platform.asShared(*cast(ulong*) &verified.state)) >> 1;
}

/// Marks every query that read `entity` stale, to be brought up to date before the next demand (`revalidateStale`): one whose value then changes marks its own dependents in turn, and one that keeps it stops the change there.
/// `doir.query.markChanged` calls it for each changed input, and an input commit calls it before removing an entity, whose id may be handed out again.
/// A refused allocation sets `engine.edgesMissing`.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// static import ecrs.relation;
/// struct Get {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref QueryEngine engine, Key key) @nogc nothrow { return read(engine, key.related[0]); }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// immutable input = ecrs.context.addEntity(store);
/// assert(*query!Get(engine, Get.Key([input])));
/// markReadersStale(engine, input); // as an input commit does before removing it
/// assert(*query!Get(engine, Get.Key([input]))); // checked again before it is reused
/// ---
void markReadersStale(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "marking the readers of no entity");
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, entity);
	bc.spinlock.lockForReading(*lock);
	scope(exit) bc.spinlock.unlockForReading(*lock);
	auto dependents = ecrs.context.findComponent!(doir.components.query.ReadBy)(*engine.store, entity);
	if (dependents is null) return;
	foreach (queryEntity; fp.dynarray.slice(dependents.related)) {
		auto verified = ecrs.context.findComponent!(doir.components.query.Verification)(*engine.store, queryEntity);
		if (verified is null) continue;
		// Atomically mark stale only while not yet verified in this revision and not already stale.
		bool claimedStale = false;
		ulong current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
		for (;;) {
			if ((current >> 1) == engine.revision || (current & 1) != 0) break;
			if (core.atomic.cas(&bc.platform.asShared(verified.state), current, current | 1)) {
				claimedStale = true;
				break;
			}
			current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
		}
		if (!claimedStale) continue;
		bool queued;
		{
			auto pending = bc.monitor.write(engine.staleQueue);
			queued = fp.dynarray.pushBack(pending.value, queryEntity);
			if (queued) core.atomic.atomicOp!"+="(bc.platform.asShared(engine.staleQueued), 1);
			assert(!queued || *fp.dynarray.back(pending.value) == queryEntity, "stale query queued as another");
		}
		if (!queued) core.atomic.atomicStore(bc.platform.asShared(engine.edgesMissing), true);
	}
}

/// Whether a recorded output owns the whole component or shares it with other queries.
enum OutputUniqueness : ubyte {
	shared_, /// Multiple queries append to the component; repeat records of the same pair in one run are ignored.
	unique, /// One query owns the whole component.
}

/// Records that the running query wrote component `item.component` on `item.entity`, to be removed by `item.strip` before the query runs again and when it is evicted, and hashed by `item.hash` for early cutoff.
/// With `OutputUniqueness.shared_`, a repeat record of the same pair in one run is ignored.
/// Use `doir.query.produce` for a whole component; this is for components that several queries write parts of, such as effect logs.
/// Returns false on a refused allocation, which fails the running queries (`fail`).
///
/// Params:
///   engine = Query engine running the active query.
///   item = Output descriptor to record.
///   uniqueness = Whether this query owns the whole component or shares it.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// import doir.query;
/// static import doir.components.query;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static void strip(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t claim, ecrs.registry.EntityId owner) @nogc nothrow {}
/// static size_t hash(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t claim, ecrs.registry.EntityId owner) @nogc nothrow { return 0; }
/// struct Claim {
/// 	alias Key = int;
/// 	alias Value = size_t;
/// 	static size_t compute(ref QueryEngine engine, int key) @nogc nothrow {
/// 		immutable item = doir.components.query.Output(ecrs.registry.componentId!int(), &strip, &hash, [currentQuery(engine)]);
/// 		if (!recordOutput(engine, item, OutputUniqueness.shared_) || !recordOutput(engine, item, OutputUniqueness.shared_)) return 0;
/// 		return fp.dynarray.size(ecrs.context.getComponent!(doir.components.query.Outputs)(*engine.store, currentQuery(engine)).items);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// engine.store = &store;
/// scope(exit) free(engine);
/// assert(*query!Claim(engine, 1) == 1);
/// ---
bool recordOutput(ref QueryEngine engine, doir.components.query.Output item, OutputUniqueness uniqueness = OutputUniqueness.unique) {
	immutable queryEntity = currentQuery(engine);
	assert(queryEntity != ecrs.registry.invalidEntity, "writing a component outside a query");
	assert(item.entity != ecrs.registry.invalidEntity, "an output with no entity or no hooks");
	assert(item.strip !is null, "an output with no entity or no hooks");
	assert(item.hash !is null, "an output with no entity or no hooks");
	auto produces = &ecrs.context.getForWriting!(doir.components.query.Outputs)(*engine.store, queryEntity);
	if (uniqueness == OutputUniqueness.shared_)
		foreach (existing; fp.dynarray.slice(produces.items))
			if (existing.entity == item.entity && existing.component == item.component) return true;
	if (fp.dynarray.pushBack(produces.items, item)) return true;
	fail(engine);
	return false;
}

/// The `StripFunction` of a whole component: removes it if `entity` still has it.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// removeOwnedComponent(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// ---
package(doir) void removeOwnedComponent(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) owner;
	assert(!ecrs.context.inTransaction(store), "stripping an output inside a transaction, where removal can fail");
	if (ecrs.context.hasComponent(store, entity, component)) cast(void) ecrs.context.removeComponent(store, entity, component); // queries run outside transactions, where removal cannot fail
	assert(!ecrs.context.hasComponent(store, entity, component), "an output that survived being stripped");
}

/// The `HashFunction` of a whole component `C`: `C.contentHash` if `C` declares one, its bytes otherwise, and 0 if `entity` no longer has it.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// immutable id = ecrs.registry.componentId!int();
/// assert(hashComponent!int(store, entity, id, ecrs.registry.invalidEntity) == 0);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// assert(hashComponent!int(store, entity, id, ecrs.registry.invalidEntity) != 0);
/// ---
package(doir) size_t hashComponent(C)(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @trusted {
	cast(void) owner;
	static if (ecrs.storage.isTag!C) return ecrs.context.hasComponent(store, entity, component) ? 1 : 0;
	else {
		auto claim = cast(const(C)*) ecrs.context.findComponent(store, entity, component, C.sizeof);
		if (claim is null) return 0;
		static if (__traits(hasMember, C, "contentHash")) return C.contentHash(*claim);
		else return fp.lifecycle.contentHash(*claim);
	}
}

/// The running query's next created entity: the one its previous run made at that sequence number, or a fresh one.
package(doir.query) ecrs.registry.EntityId nextCreated(ref QueryEngine engine) {
	assert(!runsNoQuery(engine), "creating an entity outside a query");
	auto frame = fp.dynarray.back(local.stack);
	auto creates = &ecrs.context.getForWriting!(doir.components.query.CreatedEntities)(*engine.store, frame.query);
	immutable sequence = frame.created++;
	assert(sequence <= fp.dynarray.size(creates.related), "a created entity skipped a sequence number");
	if (sequence < fp.dynarray.size(creates.related)) return creates.related[sequence];
	beginExclusive(engine);
	immutable entity = ecrs.context.addEntity(*engine.store);
	endExclusive(engine);
	if (entity != ecrs.registry.invalidEntity && fp.dynarray.pushBack(creates.related, entity)) {
		assert(fp.dynarray.size(creates.related) == sequence + 1, "a created entity recorded at the wrong sequence number");
		return entity;
	}
	if (entity != ecrs.registry.invalidEntity) {
		beginExclusive(engine);
		cast(void) ecrs.context.removeEntity(*engine.store, entity); // if refused, an orphan nothing reaches
		endExclusive(engine);
	}
	fail(engine);
	return ecrs.registry.invalidEntity;
}

/// Copies `diagnostic` to `engine.diagnostics`, the hint annotating `subject`, or as the closing note if unlocated.
/// Refusal drops it and sets `engine.refused` without failing any query.
package(doir.query) bool sendToManager(ref QueryEngine engine, ref const doir.core.diagnostics.Diagnostic diagnostic) {
	if (engine.diagnostics is null) return true;
	assert(fp.string.size(diagnostic.message) > 0, "a diagnostic with no message");
	diagnose.Diagnostic out_;
	out_.kind = diagnostic.kind;
	out_.code = doir.core.diagnostics.ruleCode(fp.string.slice(diagnostic.message));
	auto location = doir.engine.locations.locate(*engine.store, diagnostic.subject);
	if (!location.isNull) out_.location = diagnose.Location(location.get);
	auto message = fp.string.clone(fp.string.slice(diagnostic.message));
	bool ok = !message.isNull;
	if (ok) out_.message = message.get;
	if (ok && !diagnostic.hint.isNull) {
		auto hint = fp.string.clone(fp.string.slice(diagnostic.hint));
		if (hint.isNull) ok = false;
		else if (location.isNull) out_.note = hint.get;
		else {
			auto annotation = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(null, location.get.start, location.get.end)), diagnose.Ansi.magenta, hint.get);
			ok = diagnose.pushAnnotationAtStart(out_, annotation);
		}
	}
	foreach (ref entry; fp.dynarray.slice(diagnostic.annotations)) {
		if (!ok || location.isNull) break;
		auto where = doir.engine.locations.locate(*engine.store, entry.target);
		if (where.isNull) continue;
		auto text = fp.string.clone(fp.string.slice(entry.message));
		if (text.isNull) {
			ok = false;
			break;
		}
		auto annotationFile = where.get.file == location.get.file ? null : where.get.file;
		auto annotation = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(annotationFile, where.get.start, where.get.end)), diagnose.Ansi.magenta, text.get);
		ok = fp.dynarray.pushBack(out_.annotations, annotation);
	}
	if (ok) {
		assert(location.isNull || diagnostic.hint.isNull || fp.dynarray.size(out_.annotations) >= 1, "a located diagnostic that lost its hint's annotation");
		bc.spinlock.lockForWriting(engine.diagnosticsLock);
		immutable pushed = diagnose.push(*engine.diagnostics, out_) !is null;
		bc.spinlock.unlockForWriting(engine.diagnosticsLock);
		if (pushed) return true;
	} else {
		diagnose.free(out_);
	}
	core.atomic.atomicStore(bc.platform.asShared(engine.refused), true);
	return false;
}

/// Emits every diagnostic stored in `QueryDiagnostics` on `queryEntity` directly into `engine.diagnostics`.
/// Returns false on allocation refusal.
package(doir) bool emitQueryDiagnostics(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (queryEntity == ecrs.registry.invalidEntity || engine.diagnostics is null) return true;
	const stored = ecrs.context.findComponent!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity);
	if (stored is null) return true;
	foreach (ref diagnostic; fp.dynarray.slice(stored.items))
		if (!sendToManager(engine, diagnostic)) return false;
	return true;
}

/// Stores `diagnostic`, taken over, on the running query, or outside one reports and frees it.
/// A refusal frees it and fails the running queries.
package(doir.query) bool recordDiagnostic(ref QueryEngine engine, doir.core.diagnostics.Diagnostic diagnostic) {
	assert(!diagnostic.message.isNull, "recording a diagnostic with no message");
	immutable queryEntity = currentQuery(engine);
	if (queryEntity == ecrs.registry.invalidEntity) {
		immutable emitted = sendToManager(engine, diagnostic);
		doir.core.diagnostics.free(diagnostic);
		return emitted;
	}
	if (fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.components.query.QueryDiagnostics)(*engine.store, queryEntity).items, diagnostic)) return true;
	fail(engine);
	return false;
}



// --- inputs ------------------------------------------------------------------

// Empties the change log, so unread systems visit their whole domain next; with `lost`, read ones too.
// Takes the log's hold itself.
private void dropChanges(ref QueryEngine engine, bool lost) {
	auto log = bc.monitor.write(engine.changes);
	immutable base = log.value.base;
	log.value.base += fp.dynarray.size(log.value.entries) + lost;
	fp.dynarray.clear(log.value.entries);
	assert(log.value.base >= base, "the change log's base wrapped");
}

/// Starts a new revision.
/// Call once per batch of input changes (one input commit), before `markChanged`, while no thread demands.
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
/// beginRevision(engine);
/// assert(engine.revision == 2);
/// ---
void beginRevision(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "a new revision while threads demand");
	immutable before = engine.revision;
	++engine.revision;
	assert(engine.revision > before, "revisions wrapped");
	// Past one entry per entity, reading the log costs a system more than visiting its whole domain does.
	immutable logged = fp.dynarray.size(bc.monitor.read(engine.changes).value.entries);
	if (logged > ecrs.context.entityCount(*engine.store)) dropChanges(engine, false);
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) <= ecrs.context.entityCount(*engine.store), "a change log longer than the store");
}

/// Records that input entity `entity` changed in the current revision, and marks every query that depends on it stale (`markReadersStale`), so the next demand of one checks it again; a query no change reaches is reused without visiting its dependencies.
/// An input commit calls this for every entity it creates or whose components it replaces, since a freed id may be handed out again.
/// It logs `entity` too, so systems learn what entered their domains (`changesSince`).
/// Returns false if the store refused the record, leaving `entity` as it was.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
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
/// assert(markChanged(engine, entity));
/// assert(changedAt(engine, entity) == engine.revision);
/// ---
bool markChanged(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "an input changed while threads demand");
	// Set rather than written in place, so a transaction around an input commit can undo it; a stale mark it leaves only costs a check.
	assert(entity != ecrs.registry.invalidEntity, "marking no entity changed");
	if (!ecrs.context.setComponent!(doir.components.query.ChangedAt)(*engine.store, entity, doir.components.query.ChangedAt(engine.revision))) return false;
	assert(changedAt(engine, entity) == engine.revision, "a change not recorded in this revision");
	markReadersStale(engine, entity);
	immutable logged = fp.dynarray.pushBack(bc.monitor.write(engine.changes).value.entries, entity);
	if (!logged) dropChanges(engine, true); // the systems reading it visit everything instead
	return true;
}

/// Where a system's next read of the change log starts, and what it read: `entities`, recorded by `markChanged` from `cursor` on, unless `complete` is false, when the log has dropped some of them since and the reader must visit every entity it would have learned of.
package(doir) struct Changes {
	const(ecrs.registry.EntityId)[] entities; /// What changed, oldest first; valid until the next `markChanged`, `beginRevision` or renumbering.
	size_t next; /// The cursor past them, for the next read.
	bool complete; /// Whether `entities` holds every change since `cursor`.
}

/// The entities `markChanged` recorded since `cursor`, a `Changes.next` from an earlier read, or 0 for every one still logged; incomplete when the log has dropped some of them since, as it does when it outgrows the store, a record is refused, or the store is renumbered.
/// No thread may be committing.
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
/// immutable before = changesSince(engine, 0).next;
/// assert(markChanged(engine, entity));
/// auto read = changesSince(engine, before);
/// assert(read.complete);
/// assert(read.entities == [entity]);
/// assert(changesSince(engine, read.next).entities.length == 0);
/// ---
package(doir) Changes changesSince(ref QueryEngine engine, size_t cursor) {
	auto log = bc.monitor.read(engine.changes);
	auto entries = fp.dynarray.slice(log.value.entries);
	immutable base = log.value.base, end = base + entries.length;
	assert(end >= base, "a change log whose end wrapped");
	if (cursor < base || cursor > end) return Changes(null, end, false);
	auto changes = Changes(entries[cursor - base .. $], end, true);
	assert(changes.entities.length == end - cursor, "changes that do not reach the cursor");
	return changes;
}

/// The revision `entity` last changed in; 0 if it never has.
///
/// Params:
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(changedAt(engine, ecrs.context.addEntity(store)) == 0);
/// ---
Revision changedAt(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	auto changed = ecrs.context.findComponent!(doir.components.query.ChangedAt)(*engine.store, entity);
	return changed is null ? 0 : changed.revision;
}


// --- inside a running query --------------------------------------------------

/// Adds component `C` to `entity` on behalf of the running query, which owns it: it is removed before the query runs again and when the query is evicted.
/// `entity` must not already have a `C`.
/// Its contents count toward early cutoff, hashed by `C.contentHash(ref const C)` if `C` declares one and by their bytes otherwise, so a component holding pointers should declare one.
/// Returns null on a refused allocation, which fails the running queries (`fail`).
///
/// Params:
///   C = Input `C`.
///   engine = Input `engine`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.relation;
/// static import ecrs.context;
/// struct Size { int value; }
/// struct Annotate {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref QueryEngine engine, Key key) @nogc nothrow {
/// 		immutable entity = key.related[0];
/// 		auto size = produce!Size(engine, entity);
/// 		if (size is null) return false;
/// 		size.value = 4;
/// 		return true;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(*query!Annotate(engine, Annotate.Key([entity])));
/// assert(ecrs.context.getComponent!Size(store, entity).value == 4);
/// ---
C* produce(C)(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "producing a component on no entity");
	immutable id = ecrs.registry.componentId!C();
	assert(id != fp.pointer.notFound, "producing a component the registry refused");
	if (!recordOutput(engine, doir.components.query.Output(id, &removeOwnedComponent, &hashComponent!C, [entity]), OutputUniqueness.unique)) return null;
	beginExclusive(engine);
	auto component = ecrs.context.addComponent!C(*engine.store, entity);
	endExclusive(engine);
	if (component is null) fail(engine);
	return component;
}

/// Creates an entity owned by the running query, with a `Provenance` naming `origin`, the entity it is derived from.
/// The n-th call in a run returns the entity the n-th call returned in the previous run, so values holding created ids stay equal across re-runs (as rustc's `create_def` does).
/// Returns `ecrs.registry.invalidEntity` on a refused allocation, which fails the running queries (`fail`).
///
/// Params:
///   engine = Input `engine`.
///   origin = Input `origin`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import doir.components.query;
/// static import ecrs.relation;
/// static import ecrs.context;
/// struct Make {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = ecrs.relation.Relation!1;
/// 	static Value compute(ref QueryEngine engine, Key key) @nogc nothrow { return Value([createEntity(engine, key.related[0])]); }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// immutable from = ecrs.context.addEntity(store);
/// immutable made = query!Make(engine, Make.Key([from])).related[0];
/// assert(ecrs.context.getComponent!(doir.components.query.Provenance)(store, made).origin == from);
/// ---
ecrs.registry.EntityId createEntity(ref QueryEngine engine, ecrs.registry.EntityId origin) {
	immutable entity = nextCreated(engine);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	auto provenance = produce!(doir.components.query.Provenance)(engine, entity);
	if (provenance is null) return ecrs.registry.invalidEntity;
	provenance.origin = origin;
	assert(ecrs.context.getComponent!(doir.components.query.Provenance)(*engine.store, entity).origin == origin, "a created entity that forgot its origin");
	return entity;
}

/// Reports a diagnostic about `subject` (`ecrs.registry.invalidEntity` for none), with `hint` saying how to fix it, drawn as an annotation at `subject`, and an annotation at each of the `related` entities.
/// A `subject` without a location gets the hint as its closing note instead (`AGENTS.md`, Diagnostics).
/// Inside a query it is stored on the running query entity and reported again whenever that memo is reused in a later revision, so a cached answer reports what a fresh one does; outside any query it goes straight to `engine.diagnostics`.
/// Returns false on a refused allocation, which loses the diagnostic and fails the running queries (`fail`).
///
/// Params:
///   engine = Input `engine`.
///   subject = Input `subject`.
///   kind = Input `kind`.
///   message = Input `message`.
///   hint = Input `hint`.
///   related = Input `related`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.query;
/// static import fp.dynarray;
/// static import fp.string;
/// static import ecrs.context;
/// static import diagnose;
/// struct Warn {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow {
/// 		if (!report(engine, ecrs.registry.invalidEntity, diagnose.Kind.warning, "careful", "be less careless")) return 0;
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// engine.diagnostics = &manager;
/// assert(*query!Warn(engine, 1) == 1);
/// assert(fp.dynarray.size(manager.diagnostics) == 1);
/// assert(fp.string.slice(manager.diagnostics[0].note) == "be less careless");
/// ---
bool report(ref QueryEngine engine, ecrs.registry.EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	auto diagnostic = doir.core.diagnostics.create(subject, kind, message, hint, related);
	if (!diagnostic.isNull) return recordDiagnostic(engine, diagnostic.get);
	fail(engine);
	return false;
}


// --- renumbering -------------------------------------------------------------

/// Renumbers the store's entities, `order[i]` being the entity that becomes `i`, as `ecrs.context.reorderEntities` does: every entity-valued component, query keys, values, dependencies, tables and effect logs included, in one step (`E-Remap`).
/// Only between levels or edits: no thread may be demanding.
///
/// Returns false if allocation fails, leaving the store as it was.
///
/// Params:
///   engine = Input `engine`.
///   order = Input `order`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// immutable annotation = ecrs.context.addEntity(store), b = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, annotation) = 7;
/// immutable size_t[3] order = [0, 2, 1];
/// assert(renumber(engine, order[]));
/// assert(ecrs.context.getComponent!int(store, b) == 7);
/// ---
bool renumber(ref QueryEngine engine, const(size_t)[] order) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "renumbering while threads demand (E-Remap)");
	// Pending stale queries are held by id, so they are brought up to date first.
	cast(void) doir.query.execution.revalidateStale(engine); // a failure is recorded in `edgesMissing`
	// The change log holds ids too, and dropping it makes each system visit its whole domain (E-Remap).
	dropChanges(engine, false);
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) == 0, "change log ids kept across a renumbering");
	return ecrs.context.reorderEntities(*engine.store, order);
}

/// Renumbers the live entities densely, as `ecrs.context.compact` does, under the same conditions as `renumber` (`E-Remap`).
///
/// Returns false if allocation fails, leaving the store as it was.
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
/// auto engine = create(store);
/// scope(exit) free(engine);
/// immutable annotation = ecrs.context.addEntity(store), b = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, b) = 7;
/// assert(ecrs.context.removeEntity(store, annotation));
/// assert(compact(engine));
/// assert(ecrs.context.getComponent!int(store, annotation) == 7);
/// ---
bool compact(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "renumbering while threads demand (E-Remap)");
	// Pending stale queries are held by id, so they are brought up to date first.
	cast(void) doir.query.execution.revalidateStale(engine); // a failure is recorded in `edgesMissing`
	dropChanges(engine, false); // its ids, as `renumber` drops them (E-Remap)
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) == 0, "change log ids kept across a compaction");
	return ecrs.context.compact(*engine.store);
}


