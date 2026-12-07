/// The components a query entity carries (`roadmap.md` Phase 1): its key and value, revisions, dependencies, what it produced and created, and the diagnostics it reported.
/// `doir.query` reads and writes them.
/// Every one holding an entity id mixes in `ecrs.relation.Relates` or forwards to one that does (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable from = ecrs.context.addEntity(store), made = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!Provenance(store, made).origin = from;
/// assert(ecrs.context.getComponent!Provenance(store, made).origin == from);
/// ---
module doir.components.query;

static import diagnose;
static import doir.core.diagnostics;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.string;


@nogc nothrow:


// --- revisions and dependencies ----------------------------------------------

/// The revision an entity last changed in: set on inputs by `markChanged`, and on a query entity whenever a run produces a different value or different components.
struct ChangedAt {
	doir.query.Revision revision; /// Last revision in which this entity changed.
}

/// The revision a query entity's value was last confirmed current in, and whether that confirmation still holds without checking its dependencies.
struct Verification {
	/// Packed atomic state: bits 1..63 hold the verified revision, bit 0 holds the stale flag.
	/// Accessed atomically so `markReadersStale`, `markVerified`, and `bringUpToDate` update revision and staleness together without a race window.
	ulong state;
	/// It or a query below it holds diagnostics, which reusing it reports.
	/// Accessed atomically.
	bool reports;
	/// A query below it holds diagnostics, so reusing it walks its dependencies to report them, even when it is not stale.
	/// Accessed atomically.
	bool reportsBelow;

	/// The revision this query was last verified in (0 if never verified).
	///
	/// Returns: Result of the operation.
	@property doir.query.Revision revision() const @nogc nothrow {
		return state >> 1;
	}

	/// Whether something this query depends on changed since it was last verified.
	///
	/// Returns: Result of the operation.
	@property bool stale() const @nogc nothrow {
		return (state & 1) != 0;
	}
}

/// The entities and query entities a query read during its last run.
struct Reads {
	mixin ecrs.relation.Relates;
}

/// The queries a query depends on that hold diagnostics, or have one below them that does, in the order it read them: what reusing it walks to, to report them again, instead of every dependency.
/// Every query entity has one, so a worker confirming a query only writes it.
struct ReportingReads {
	mixin ecrs.relation.Relates;
}

/// The query entities that read an entity, so a change to it marks them stale.
/// It may still list a query that no longer reads it, which costs that query one re-validation.
struct ReadBy {
	mixin ecrs.relation.Relates;
}


// --- outputs -----------------------------------------------------------------

/// Removes what query `owner` wrote of component `component` on `entity`: the whole component, or for a shared one such as an effect log, only `owner`'s entries.
alias StripFunction = void function(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// Hashes what query `owner` wrote of component `component` on `entity`, so a re-run that writes the same thing keeps early cutoff.
alias HashFunction = size_t function(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// One component a query wrote to `entity`, `component` being its libECRS component id, with how to remove and hash it.
struct Output {
	size_t component; /// The component written.
	StripFunction strip; /// Removes it.
	HashFunction hash; /// Hashes it.
	mixin ecrs.relation.Relates!"entity";
}

/// Every component a query wrote during its last run, removed before it runs again and when it is evicted, and the hash of their contents at the end of that run.
struct Outputs {
	mixin ecrs.relation.RelatesEach!(Output, "items");
	size_t hash = 0; /// The contents' hash, which early cutoff compares.
}

/// The entities a query created, indexed by creation sequence number, so a re-run hands back the same ids.
struct CreatedEntities {
	mixin ecrs.relation.Relates;
}

/// The entity a query-created entity was derived from, so a diagnostic about it resolves to a source location.
struct Provenance {
	mixin ecrs.relation.Relates!"origin";
}


// --- diagnostics -------------------------------------------------------------

/// The diagnostics a query reported during its last run, reported again whenever its memo is reused in a later revision.
struct QueryDiagnostics {
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Diagnostic) items; /// Owned diagnostics released on `finalize`.

	/// The `E-Remap` hook libECRS finds by name.
	///
	/// Params:
	///   self = Input `self`.
	///   remap = Input `remap`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import fp.dynarray;
	/// static import doir.core.diagnostics;
	/// QueryDiagnostics list;
	/// scope(exit) list.finalize();
	/// assert(fp.dynarray.pushBack(list.items, doir.core.diagnostics.Diagnostic([1])));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// QueryDiagnostics.remapEntities(list, remap[]);
	/// assert(list.items[0].subject == 3);
	/// ---
	static void remapEntities(ref QueryDiagnostics self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		foreach (ref diagnostic; fp.dynarray.slice(self.items))
			doir.core.diagnostics.Diagnostic.remapEntities(diagnostic, remap);
	}
	/// Releases the diagnostics and the list.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// static import doir.core.diagnostics;
	/// QueryDiagnostics list;
	/// assert(fp.dynarray.pushBack(list.items, doir.core.diagnostics.Diagnostic([1])));
	/// list.finalize();
	/// assert(list.items.isNull);
	/// ---
	void finalize() @nogc nothrow {
		foreach (ref diagnostic; fp.dynarray.slice(items)) doir.core.diagnostics.free(diagnostic);
		fp.dynarray.free(items);
	}
}


// --- running state -----------------------------------------------------------

/// Marks a finished query whose value rests on a running query's cycle fallback, until that query, `head`, finishes and confirms or discards it.
struct ProvisionalOn {
	mixin ecrs.relation.Relates!"head";
}

/// Tags a query whose last run took part in a cycle (`Q-Cycle`).
/// It is re-run, not re-validated, in a later revision, since its dependencies loop back to it.
struct InCycle {
	enum isTag = true; /// Zero-size tag marker for `libECRS`.
}

/// Which thread runs a query, if any, and where, so finding it never scans a stack; every query entity has one.
/// A worker claims a query by setting `owner` atomically, and a demand from another worker waits until it is 0 again (`doir.query.demandEach`).
struct Claim {
	size_t frame = size_t.max; /// Its index in its owner's stack while it runs, `size_t.max` otherwise, as while a worker validates it.
	/// The owner id of the thread running it, one `doir.query` hands each thread that demands on the engine, or 0 if no thread runs it.
	/// Accessed atomically.
	uint owner;
	bool reportsDeferred; /// A worker brought it up to date, and it or a query below it has diagnostics not yet reported, which the engine's thread reports in order.
}


// --- systems -----------------------------------------------------------------

/// The state of system `S`, which the engine runs as one memoized query per entity of its domain (`doir.schedules.runSystem`), on an entity of its own: the entities its next run visits, the revision it last ran in, and how far it has read the engine's log of changed entities.
///
/// Params:
///   S = Input `S`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// struct Tracked {
/// 	alias Tag = int;
/// 	static bool run(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// SystemState!Tracked state;
/// assert(state.lastRunRevision == 0);
/// ---
struct SystemState(S) {
	mixin ecrs.relation.Relates; /// The entities to visit: those whose memos hold diagnostics, and those whose memos a change marked stale since the last run (`onStale`).
	doir.query.Revision lastRunRevision; /// The revision it last ran in; 0 before its first run, or once it must visit its whole domain again.
	size_t cursor; /// Where in the engine's change log its next run reads from (`doir.query.changesSince`).
}


// --- query entities ----------------------------------------------------------

/// Brings query entity `queryEntity` up to date, re-running it if needed.
/// Returns false if it cannot: `queryEntity` is already running, the depth limit is reached, or its run failed on a refused allocation.
alias BringUpToDateFunction = bool function(ref doir.query.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Discards query entity `queryEntity`'s value and what it produced and created, so the next demand runs it.
alias ResetFunction = void function(ref doir.query.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Tells query entity `queryEntity`'s type that a change marked `queryEntity` stale, as `doir.query.revalidateStale` finds it, whether or not anything reads it; for a query type declaring `onStale`.
alias StaleFunction = void function(ref doir.query.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Appends a description of query entity `queryEntity`, such as `Layout(12)`, to an fp string.
/// Returns false if the string could not grow, leaving it holding a prefix of the description.
alias AppendDescriptionFunction = bool function(ref doir.query.QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.string.String out_) @nogc nothrow;

/// Marks an entity as a query instance, with the type-erased entry points that let a dependent re-validate it and a cycle report name it.
struct Hooks {
	BringUpToDateFunction bringUpToDate; /// Re-validates or re-runs it.
	ResetFunction reset; /// Discards its value.
	AppendDescriptionFunction appendDescription; /// Names it.
	StaleFunction stale; /// Hears that it went stale; null for a query type declaring no `onStale`.
}

/// The key of a query entity of type `Q`.
///
/// Params:
///   Q = Input `Q`.
///
/// Examples:
/// ---
/// struct Identity {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref doir.query.QueryEngine engine, int key) @nogc nothrow { return key; }
/// }
/// QueryKey!Identity k;
/// k.key = 3;
/// assert(k.key == 3);
/// ---
struct QueryKey(Q) {
	Q.Key key; /// Key that identifies this query entity.

	static if (ecrs.registry.hasRemapEntities!(Q.Key))
	/// The `E-Remap` hook libECRS finds by name, forwarded to the key's own, which it has by mixing in `ecrs.relation.Relates`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import ecrs.relation;
	/// struct Of {
	/// 	alias Key = ecrs.relation.Relation!1;
	/// 	alias Value = int;
	/// 	static int compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow { return 0; }
	/// }
	/// auto k = QueryKey!Of(Of.Key([1]));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 7];
	/// QueryKey!Of.remapEntities(k, remap[]);
	/// assert(k.key.related[0] == 7);
	/// ---
	static void remapEntities(ref QueryKey self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow { Q.Key.remapEntities(self.key, remap); }
}

/// The value of a query entity of type `Q`, present once it has run and until it is evicted.
///
/// Params:
///   Q = Input `Q`.
///
/// Examples:
/// ---
/// struct Constant {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref doir.query.QueryEngine engine, int key) @nogc nothrow { return 1; }
/// }
/// QueryValue!Constant verified;
/// verified.value = 1;
/// assert(verified.value == 1);
/// ---
struct QueryValue(Q) {
	Q.Value value; /// Memoized answer produced by the query.

	static if (ecrs.registry.hasRemapEntities!(Q.Value))
	/// The `E-Remap` hook libECRS finds by name, forwarded to the value's own, which it has by mixing in `ecrs.relation.Relates`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import ecrs.relation;
	/// struct Pick {
	/// 	alias Key = int;
	/// 	alias Value = ecrs.relation.Relation!1;
	/// 	static Value compute(ref doir.query.QueryEngine engine, int key) @nogc nothrow { return Value([1]); }
	/// }
	/// auto verified = QueryValue!Pick(Pick.Value([1]));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 7];
	/// QueryValue!Pick.remapEntities(verified, remap[]);
	/// assert(verified.value.related[0] == 7);
	/// ---
	static void remapEntities(ref QueryValue self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow { Q.Value.remapEntities(self.value, remap); }

	static if (!fp.lifecycle.isBitMoveable!(Q.Value))
	/// Ends the value's lifetime when the component is removed, so a value owning memory is freed on eviction.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// struct Owning {
	/// 	fp.dynarray.DynamicArray!int items;
	/// 	void finalize() @nogc nothrow { fp.dynarray.free(items); }
	/// }
	/// struct Listed {
	/// 	alias Key = int;
	/// 	alias Value = Owning;
	/// 	static Owning compute(ref doir.query.QueryEngine engine, int key) @nogc nothrow { return Owning.init; }
	/// 	static bool valueEqual(ref const Owning first, ref const Owning second) @nogc nothrow { return true; }
	/// }
	/// QueryValue!Listed verified;
	/// verified.finalize();
	/// ---
	void finalize() @nogc nothrow { fp.lifecycle.endLifetime(value); }
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!Reads, "ecrs.registry.hasRemapEntities!Reads");
	static assert(ecrs.registry.hasRemapEntities!ReportingReads, "ecrs.registry.hasRemapEntities!ReportingReads");
	static assert(ecrs.registry.hasRemapEntities!Outputs, "ecrs.registry.hasRemapEntities!Outputs");
	static assert(ecrs.registry.hasRemapEntities!CreatedEntities, "ecrs.registry.hasRemapEntities!CreatedEntities");
	static assert(ecrs.registry.hasRemapEntities!Provenance, "ecrs.registry.hasRemapEntities!Provenance");
	static assert(ecrs.registry.hasRemapEntities!QueryDiagnostics, "ecrs.registry.hasRemapEntities!QueryDiagnostics");
	static assert(ecrs.registry.hasRemapEntities!(doir.core.diagnostics.Annotation), "ecrs.registry.hasRemapEntities!(doir.core.diagnostics.Ann...");
	static assert(ecrs.registry.hasRemapEntities!ProvisionalOn, "ecrs.registry.hasRemapEntities!ProvisionalOn");
}
