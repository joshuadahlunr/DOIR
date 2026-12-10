/// Query engine types, thread state, gate sharing, creation, invariants, and teardown.
module doir.query.types;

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


// --- types and layout --------------------------------------------------------

/// A point in the engine's history.
/// Revision 0 means "before anything was recorded".
alias Revision = ulong;

/// True if `Q` follows the query protocol `doir.query` documents.
/// A key's lifetime must be its bytes, since the index holds a bit copy of it.
enum isQuery(Q) = is(Q.Key) && is(Q.Value) && fp.lifecycle.isBitMoveable!(Q.Key) && __traits(compiles, (ref QueryEngine engine, Q.Key key) @nogc nothrow {
	Q.Value value = Q.compute(engine, key);
});

/// Internal helper shared within this package.
package(doir.query) bool keysEqual(Q)(ref const Q.Key first, ref const Q.Key second) {
	static if (__traits(hasMember, Q, "keyEqual")) return Q.keyEqual(first, second);
	else return fp.lifecycle.equal(first, second);
}

/// Internal helper shared within this package.
package(doir.query) size_t keyHash(Q)(ref const Q.Key key) @trusted {
	static if (__traits(hasMember, Q, "keyEqual")) {
		static assert(__traits(hasMember, Q, "keyHash"), Q.stringof ~ " declares keyEqual without keyHash");
		return Q.keyHash(key);
	} else return fp.lifecycle.contentHash(key);
}

/// Internal helper shared within this package.
package(doir.query) bool valuesEqual(Q)(ref const Q.Value first, ref const Q.Value second) {
	static if (__traits(hasMember, Q, "valueEqual")) return Q.valueEqual(first, second);
	else return fp.lifecycle.equal(first, second);
}

/// Internal helper shared within this package.
package(doir.query) struct TableEntry(Q) {
	mixin ecrs.relation.Relates!"query";
	Q.Key key;
}

/// The `fp.hashtable` view of a query table, whose entries are found by their key.
package(doir.query) struct ByQueryKey(Q) {
	alias Slot = TableEntry!Q;
	alias Key = Q.Key;

	ref const(Q.Key) keyOf(return ref const TableEntry!Q slot) const { return slot.key; }
	size_t hash(ref const Q.Key key) const { return keyHash!Q(key); }
	bool equal(ref const Q.Key first, ref const Q.Key second) const {
		immutable same = keysEqual!Q(first, second);
		assert(!same || keyHash!Q(first) == keyHash!Q(second), "equal keys that hash differently");
		return same;
	}
}

/// What a `QueryTable` keeps behind its lock.
package(doir.query) struct TableState(Q) {
	fp.hashtable.HashTable!(TableEntry!Q) table;
	bool stale = false; // entries were rewritten in place and may sit under their old hashes
	ecrs.relation.Relation!(ecrs.relation.dynamicArity) spareQueries; // blank query entities, made in batches in the exclusive section, that adds take
	size_t lastSpareBatch = 0; // how many the last batch made
}

/// The index from key to query entity for query type `Q`, held as a component on an entity of its own.
/// A renumbering rewrites its keys and ids in place and leaves it to be rehashed on its next use (`E-Remap`).
/// Keys that a compaction maps to the same key keep one query entity; the others are no longer found.
///
/// Params:
///   Q = Input `Q`.
///
/// Examples:
/// ---
/// import doir.query;
/// struct Square {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key * key; }
/// }
/// QueryTable!Square table;
/// table.finalize();
/// ---
struct QueryTable(Q) {
	/// Read-held by finds, write-held by inserts and rehashes, so threads add query entities without the exclusive section.
	bc.monitor.Monitor!(TableState!Q, bc.spinlock.readerlock.ReaderLock) state;

	/// The `E-Remap` hook libECRS finds by name: rewrites every entry in place and marks the table stale, since a rewritten key hashes differently.
	/// A hook cannot fail, so the rehash, which allocates, waits for the next lookup.
	///
	/// Params:
	///   self = Input `self`.
	///   remap = Input `remap`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// import doir.query;
	/// static import ecrs.relation;
	/// struct Same {
	/// 	alias Key = ecrs.relation.Relation!1;
	/// 	alias Value = ecrs.relation.Relation!1;
	/// 	static Value compute(ref QueryEngine engine, Key key) @nogc nothrow { return key; }
	/// }
	/// QueryTable!Same table;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 1];
	/// QueryTable!Same.remapEntities(table, remap[]);
	/// table.finalize();
	/// ---
	static void remapEntities(ref QueryTable self, const(ecrs.registry.EntityId)[] remap) @trusted @nogc nothrow {
		auto state = bc.monitor.write(self.state);
		auto table = state.value.table;
		foreach (stored; fp.hashtable.occupied(table)) {
			auto entry = table.ptr + (stored - table.ptr); // the iterator yields const pointers
			TableEntry!Q.remapEntities(*entry, remap); // its key's ids too
		}
		typeof(state.value.spareQueries).remapEntities(state.value.spareQueries, remap);
		state.value.stale = true;
		assert(state.value.table.isNull || fp.hashtable.validateInvariants(state.value.table), "a query table that is not a table");
	}

	/// Releases the table when the component is removed.
	///
	/// Examples:
	/// ---
	/// import doir.query;
	/// struct Unit {
	/// 	alias Key = int;
	/// 	alias Value = int;
	/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return 0; }
	/// }
	/// QueryTable!Unit table;
	/// table.finalize();
	/// ---
	void finalize() @nogc nothrow {
		auto state = bc.monitor.write(state);
		fp.hashtable.free(state.value.table);
		state.value.spareQueries.finalize();
		assert(state.value.table.isNull, "a query table left holding memory");
		assert(state.value.spareQueries.related.isNull, "a query table left holding memory");
	}
}

/// Internal helper shared within this package.
package(doir.query) enum size_t notRunning = fp.pointer.notFound;

/// Internal helper shared within this package.
package(doir.query) struct FallbackSlot {
	void* value;
	void function(void*) @nogc nothrow destroy;
}

/// Internal helper shared within this package.
package(doir.query) void freeFallback(T)(void* ptr) @nogc nothrow {
	auto slot = cast(T*) ptr;
	fp.lifecycle.endLifetime(*slot);
	fp.pointer.free(slot);
}

/// Internal helper shared within this package.
package(doir.query) void freeFallbacks(ref fp.dynarray.DynamicArray!FallbackSlot slots) @nogc nothrow {
	foreach (ref state; fp.dynarray.slice(slots)) state.destroy(state.value);
	fp.dynarray.free(slots);
}

/// Internal helper shared within this package.
package(doir.query) struct Frame {
	size_t created;
	size_t head = notRunning; // the lowest frame whose cycle fallback this run's value rests on
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) provisional; // finished queries resting on this frame's fallback
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting; // the queries this run demanded that hold diagnostics, or have one below them that does, in order, for `ReportingReads`
	fp.dynarray.DynamicArray!FallbackSlot fallbacks; // cycle fallbacks returned to this frame, freed when it finishes
	ecrs.registry.EntityId query;
	bool cycle; // this run took part in a cycle
	bool usedAsHead; // a demand above got this frame's cycle fallback
	bool refused; // an allocation was refused during this run, so it keeps no value
	bool reportsDeferredBelow; // a query this run demanded holds diagnostics a worker withheld
}

/// The depth of nested demands and re-validations a new engine allows before reporting it (`IL-Chain`), well inside a default 8 MiB stack, and past the chain of answers that rule requires.
enum size_t defaultDepthLimit = 4096;

/// How many threads may demand on one engine simultaneously: each claims the queries it runs under an owner id of its own (`doir.components.query.Claim`), released when its top-level demand returns.
enum size_t maxThreads = 256;

/// How many locks share out the lists several threads write in place: an entity's `ReadBy`, and effect logs (`doir.engine.logs`).
package(doir.query) enum size_t lockedShards = 64;

/// The change log `markChanged` keeps, from which systems learn what entered their domains (`changesSince`).
///
/// Examples:
/// ---
/// import doir.query;
/// ChangeLog log;
/// assert(log.entries.isNull);
/// assert(log.base == 0);
/// ---
package(doir) struct ChangeLog {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries; /// The entities recorded, oldest first.
	size_t base; /// How many entries were dropped from the front over the engine's life.
}

/// The engine: the store it works on, the current revision, where diagnostics go, the order keys of lexical positions, and how the threads demanding on it share the store.
/// Any thread may demand at once (`query`); work outside demands, an input commit, a new revision or a renumbering, needs no thread demanding.
///
/// A thread demanding holds the engine's shared section, reading the store and writing only what it owns: the queries it has claimed, or lists behind an entity's lock.
/// A change to the store's structure, adding or removing an entity or a component, waits for an exclusive section, which every other thread leaves at its next safepoint: entering a demand, or waiting on another thread's query.
struct QueryEngine {
	ecrs.context.Context* store; /// The store, which must outlive the engine.
	Revision revision = 1; /// The current revision.
	size_t depthLimit = defaultDepthLimit; /// How deep demands may nest before `IL-Chain` is reported instead of overflowing the stack.
	diagnose.Manager* diagnostics = null; /// Where reported diagnostics go, each once per revision; null discards them, though queries still record theirs.
	/// Set when an allocation was refused: every query running at the time failed, keeping no value, or a diagnostic was lost on its way to `diagnostics`.
	/// The engine never clears it.
	/// Accessed atomically while threads demand.
	bool refused = false;
	doir.core.positions.Positions positions; /// The order keys of every positioned effect and read (`C-Order`), made with `doir.positions.between`.
	/// Threads for work shared out, such as `demandEach`'s demands and skimming a large file's chunks; null does that work on the calling thread.
	/// The engine borrows it.
	bc.threadpool.ThreadPool* workers = null;
	doir.core.strings.Strings* strings = null; /// The interned names its queries read, as checks read declarations' names; the engine borrows it.
	void* semantics = null; /// The `doir.semantics.Semantics` its semantic queries share, borrowed; null until one is attached.
	void function(ref QueryEngine, ecrs.registry.EntityId) @nogc nothrow onEntityRemoved = null; /// Called after an input commit removes an entity, so attached semantics can evict its query and strip its outputs; null for none.
	/// Set while the reverse dependency edges (`ReadBy`) are not kept: when a refused allocation lost one, or from the start for an engine that defers them, as one that never sees an edit should.
	/// Meanwhile queries record none, and no query is reused without checking its dependencies, since a change may not reach it.
	/// `buildDependents` builds them all and clears it.
	bool edgesMissing = false;
	alias context = store; /// The store under the name `ecrs.schedules` finds an owner's context by, so schedules and systems run over the engine itself.
	package(doir) bc.monitor.Monitor!(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)) staleQueue; /// Stale queries `revalidateStale` has yet to bring up to date, which demanding threads and an input commit's workers append to.
	/// The length of `pending`, read without its lock to see whether there is anything to settle.
	/// Accessed atomically.
	package(doir) size_t staleQueued;
	package(doir) bc.monitor.Monitor!ChangeLog changes; /// What `markChanged` recorded, which an input commit's workers append to.
	package(doir) bool settling = false; /// `revalidateStale` is running, so diagnostics are withheld for the demands that reach them.
	package(doir) size_t engineSerial; /// Tells a thread's state for this engine from one for an engine since freed at the same address; given on the first demand.
	/// Owner ids handed out, one per thread that demanded.
	/// Accessed atomically.
	package(doir) uint ownerIdsIssued;
	/// The thread each owner id went to, by the address of its thread-local state, so a thread back from other engines takes its own id again.
	/// Accessed atomically.
	package(doir) size_t[maxThreads] ownerThreads;
	/// The query each owner waits for, if any, which `waitForRunner` follows to find waits that loop.
	/// Accessed atomically.
	package(doir) ecrs.registry.EntityId[maxThreads + 1] waitingOn;
	/// Threads in a top-level demand.
	/// Accessed atomically.
	package(doir) size_t demandingThreads;
	package(doir) bc.gate.Gate gate; /// How the threads share the store: each demanding thread shares the gate, and a structural change takes it exclusively.
	/// A thread settles, so no other may start a demand.
	/// Accessed atomically.
	package(doir) bool demandsBlocked;
	package(doir) bc.spinlock.SpinLock diagnosticsLock; /// Guards `diagnostics`.
	/// Guard lists that several demanding threads write in place on an entity, such as its `ReadBy` or an effect log, `bc.spinlock.striped.stripeFor` picking one by id.
	/// Hold one briefly, demanding nothing and taking no exclusive section meanwhile.
	package(doir) bc.spinlock.striped.Striped!(bc.spinlock.SpinLock, lockedShards) entityLocks;
}

/// Internal helper shared within this package.
package(doir.query) __gshared size_t serials; // engines given a serial

/// A thread's part in demands on one engine: its owner id, its stack of running queries, and how it holds the engine.
package(doir.query) struct ThreadState {
	size_t serial; // the engine's, 0 for none
	uint self;
	fp.dynarray.DynamicArray!Frame stack;
	size_t depth;
	bool holding; // in the shared section
	bool abandoned; // its demand was given up to break waits that loop across threads (Q-Cycle)
}

/// Internal helper shared within this package.
package(doir.query) ThreadState local; // module scope, so one per thread
/// Internal helper shared within this package.
package(doir.query) bool deferringReports; // this thread's diagnostics wait for an ordered flush (`demandEach`)
/// Internal helper shared within this package.
package(doir.query) size_t exclusiveDepth; // nested holds of an exclusive section on this thread
/// Internal helper shared within this package.
package(doir.query) QueryEngine* exclusiveEngine; // the engine they hold, so a hold of another's is caught rather than skipped

/// Makes the calling thread's state `engine`'s, claiming a free owner slot for the duration of this top-level demand.
package(doir.query) void attach(ref QueryEngine engine) {
	static assert(ecrs.registry.invalidEntity == 0, "`waitingOn` starts out waiting for nothing");
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial)) == 0)
		cast(void) core.atomic.cas(&bc.platform.asShared(engine.engineSerial), size_t(0), core.atomic.atomicOp!"+="(bc.platform.asShared(serials), 1));
	immutable serial = core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial));
	if (local.serial == serial) return;
	assert(fp.dynarray.size(local.stack) == 0, "demand on one engine inside a query of another");
	immutable thread = cast(size_t) &local;
	uint self = 0;
	foreach (i; 0 .. maxThreads) {
		if (core.atomic.cas(&bc.platform.asShared(engine.ownerThreads[i]), size_t(0), thread)) {
			self = cast(uint) (i + 1);
			break;
		}
	}
	if (self == 0) {
		assert(0, "more threads demanding simultaneously on one engine than maxThreads");
	}
	uint issued = core.atomic.atomicLoad(bc.platform.asShared(engine.ownerIdsIssued));
	while (self > issued && !core.atomic.cas(&bc.platform.asShared(engine.ownerIdsIssued), issued, self))
		issued = core.atomic.atomicLoad(bc.platform.asShared(engine.ownerIdsIssued));
	local = ThreadState(serial, self);
	assert(self >= 1, "owner id outside 1 .. maxThreads");
	assert(self <= maxThreads, "owner id outside 1 .. maxThreads");
	assert(attached(engine), "attached to an engine without matching its serial");
}

/// Releases this thread's owner slot back to `engine` once its top-level demand finishes.
package(doir.query) void detach(ref QueryEngine engine) {
	assert(attached(engine), "detaching a thread not attached to this engine");
	immutable slot = local.self - 1;
	local.serial = 0;
	local.self = 0;
	core.atomic.atomicStore(bc.platform.asShared(engine.ownerThreads[slot]), size_t(0));
}

/// Internal helper shared within this package.
package(doir.query) bool attached(ref QueryEngine engine) {
	assert(local.serial == 0 || local.self >= 1, "a thread attached with no owner id");
	return local.serial != 0 && local.serial == core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial));
}


// --- sharing the store between threads ---------------------------------------

/// Whether the calling thread shares `engine`'s gate: it is attached to `engine`, not only to an engine since freed or another one, and demanding.
package(doir.query) bool sharing(ref QueryEngine engine) {
	assert(!local.holding || local.serial != 0, "holding the gate of no engine");
	return attached(engine) && local.holding;
}

/// A point where the calling thread, demanding, lets a thread waiting for the exclusive section have it, pausing until it is done.
package(doir.query) void safepoint(ref QueryEngine engine) {
	if (sharing(engine)) bc.gate.yieldToExclusive(engine.gate);
}

/// Takes the exclusive section of `engine`: every other demanding thread pauses at its next safepoint, so the caller may change the store's structure, adding or removing entities and components, until `endExclusive`.
/// Holds nest.
/// Hold it briefly, demanding nothing and taking no entity's lock meanwhile; the engine takes it for its own structural changes, and a query's own code needs it only for writes `produce` and `createEntity` do not cover.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// beginExclusive(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// endExclusive(engine);
/// assert(entity != ecrs.registry.invalidEntity);
/// ---
package(doir) void beginExclusive(ref QueryEngine engine) {
	assert(exclusiveDepth == 0 || exclusiveEngine is &engine, "an exclusive section of one engine inside another's");
	if (exclusiveDepth++) return;
	exclusiveEngine = &engine;
	bc.gate.beginExclusive(engine.gate, sharing(engine) ? bc.gate.GateRole.sharing : bc.gate.GateRole.outside);
	ecrs.context.beginExclusive(*engine.store);
	assert(ecrs.context.inExclusive(*engine.store), "an exclusive section the store does not know of");
}

/// Ditto
package(doir) void endExclusive(ref QueryEngine engine) {
	assert(exclusiveDepth, "endExclusive without beginExclusive");
	assert(exclusiveEngine is &engine, "endExclusive without beginExclusive");
	if (--exclusiveDepth) return;
	exclusiveEngine = null;
	assert(ecrs.context.inExclusive(*engine.store), "ending an exclusive section the store does not know of");
	ecrs.context.endExclusive(*engine.store);
	bc.gate.endExclusive(engine.gate, sharing(engine) ? bc.gate.GateRole.sharing : bc.gate.GateRole.outside);
}

/// Internal helper shared within this package.
package(doir.query) bool tryRunAlone(ref QueryEngine engine) {
	if (!core.atomic.cas(&bc.platform.asShared(engine.demandsBlocked), false, true)) return false;
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0) return true;
	core.atomic.atomicStore(bc.platform.asShared(engine.demandsBlocked), false);
	return false;
}

/// Internal helper shared within this package.
package(doir.query) void joinDemand(ref QueryEngine engine) {
	assert(!local.holding, "joining a demand this thread already makes");
	attach(engine);
	core.atomic.atomicOp!"+="(bc.platform.asShared(engine.demandingThreads), 1);
	bc.gate.enterShared(engine.gate);
	local.holding = true;
	local.abandoned = false;
	assert(sharing(engine), "joined a demand without sharing the engine");
}

/// Internal helper shared within this package.
package(doir.query) void leaveDemand(ref QueryEngine engine) {
	assert(sharing(engine), "leaving a demand this thread does not make");
	local.holding = false;
	bc.gate.leaveShared(engine.gate);
	core.atomic.atomicOp!"-="(bc.platform.asShared(engine.demandingThreads), 1);
	assert(fp.dynarray.size(local.stack) == 0, "leaving a demand with queries still running");
	fp.dynarray.free(local.stack);
	detach(engine);
}


// --- creation and freeing ----------------------------------------------------

/// Initializes `engine` in place on `store`, avoiding returning a large struct by value; `store` must outlive `engine`.
///
/// Params:
///   engine = Engine storage to initialize in place.
///   store = Store the engine operates on.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// initialize(engine, store);
/// scope(exit) free(engine);
/// assert(engine.revision == 1);
/// ---
void initialize(ref QueryEngine engine, ref ecrs.context.Context store) {
	engine = QueryEngine.init;
	engine.store = &store;
	assert(engine.revision >= 1, "engine starts in revision 0");
	assert(engine.depthLimit == defaultDepthLimit, "engine starts with wrong depth limit");
}

/// Starts an engine on `store`, which must outlive it.
///
/// Params:
///   store = Store the engine operates on.
///
/// Returns: An initialized `QueryEngine` bound to `store`.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(engine.revision == 1);
/// ---
QueryEngine create(ref ecrs.context.Context store) {
	QueryEngine out_;
	initialize(out_, store);
	return out_;
}

/// Checks structural invariants of `engine`.
///
/// Params:
///   engine = Engine to inspect.
///
/// Returns: True when `engine` has a store, a nonzero revision, a positive depth limit, and a valid thread count.
///
/// Examples:
/// ---
/// import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(validateInvariants(engine));
/// ---
bool validateInvariants(ref const QueryEngine engine) @trusted {
	if (engine.store is null) return false;
	if (engine.revision == 0) return false;
	if (engine.depthLimit == 0) return false;
	return core.atomic.atomicLoad(bc.platform.asShared(*cast(uint*) &engine.ownerIdsIssued)) <= maxThreads;
}

/// Releases the engine's own memory and its positions.
/// Query entities stay in the store.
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
/// QueryEngine engine;
/// engine.store = &store;
/// free(engine);
/// ---
void free(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "freeing an engine while threads demand");
	assert(!attached(engine) || !local.holding, "freeing an engine this thread still reads");
	fp.dynarray.free(bc.monitor.write(engine.staleQueue).value);
	fp.dynarray.free(bc.monitor.write(engine.changes).value.entries);
	doir.core.positions.free(engine.positions);
}


