/// DOIR's host `QueryEngine` wrapper embedding `ecrs.query.QueryEngine` at offset 0 alongside DOIR diagnostics, positions, strings, and semantic-hook state.
module doir.query.types;

static import bc.spinlock;
static import diagnose;
static import doir.core.positions;
static import doir.core.strings;
static import doir.query.runtime;
static import ecrs.context;
static import ecrs.query.types;
public import ecrs.query.types : beginExclusive, ChangeLog, defaultDepthLimit, endExclusive, entityLock, maxThreads, QueryTable, Revision;
static import ecrs.registry;


@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// True if `Q` follows the query protocol for DOIR's `QueryEngine`.
/// A key's lifetime must be its bytes, since the index holds a bit copy of it.
enum isQuery(Q) = ecrs.query.types.isQuery!(Q, QueryEngine);

/// DOIR's demand-driven query engine: embeds `ecrs.query.QueryEngine` at offset 0 with DOIR's diagnostic replay hooks, plus DOIR's diagnostic sink, lexical positions, interned strings, and semantic state.
/// Any thread may demand at once (`query`); work outside demands (an input commit, a new revision, or a renumbering) requires no active demands.
struct QueryEngine {
	ecrs.query.types.QueryEngine base = ecrs.query.types.withReportHooks(&doir.query.runtime.doirReportHooks); /// Underlying generic `libECRS` query engine at offset 0.
	alias base this;
	alias context = base.store; /// Store alias recognized by `ecrs.schedules` so schedules run directly over `QueryEngine`.
	diagnose.Manager* diagnostics = null; /// Where reported diagnostics go, each once per revision; null discards them, though queries still record theirs.
	doir.core.positions.Positions positions; /// The order keys of every positioned effect and read (`C-Order`), made with `doir.core.positions.between`.
	doir.core.strings.Strings* strings = null; /// The interned names its queries read, as checks read declarations' names; the engine borrows it.
	void* semantics = null; /// The `doir.semantics.Semantics` its semantic queries share, borrowed; null until one is attached.
	void function(ref QueryEngine, ecrs.registry.EntityId) @nogc nothrow onEntityRemoved = null; /// Called after an input commit removes an entity, so attached semantics can evict its query and strip its outputs; null for none.
	package(doir) bc.spinlock.SpinLock diagnosticsLock; /// Guards `diagnostics`.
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
	static assert(ecrs.query.types.isQueryEngine!QueryEngine, "DOIR QueryEngine embeds ecrs.query.QueryEngine at offset 0");
	engine = QueryEngine.init;
	ecrs.query.types.initialize(engine.base, store, &doir.query.runtime.doirReportHooks);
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
	QueryEngine result;
	initialize(result, store);
	return result;
}

// wrapper: checks invariants of the embedded `ecrs.query.QueryEngine` base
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
	return ecrs.query.types.validateInvariants(engine.base);
}

/// Releases the engine's own memory and its positions.
/// Query entities stay in the store.
///
/// Params:
///   engine = Engine to release.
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
	ecrs.query.types.free(engine.base);
	doir.core.positions.free(engine.positions);
}
