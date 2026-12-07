/// The demand-driven query engine over the libECRS store (`roadmap.md` Phase 1).
/// A query instance is an entity: its key, value, dependencies, outputs, diagnostics and revisions are components, so a renumbering covers them like any other (`E-Remap`).
///
/// A query type `Q` is a struct declaring `Key`, `Value` and `static Value compute(ref QueryEngine, Key) @nogc nothrow`.
/// `Key` and `Value` are compared and hashed through `fp.lifecycle.equal` and `fp.lifecycle.contentHash`, so padding never decides, unless `Q` declares `static bool keyEqual(ref const Key, ref const Key)` with `static size_t keyHash(ref const Key)`, or `static bool valueEqual(ref const Value, ref const Value)`.
/// A `Key` or `Value` that holds entity ids does so by mixing in `ecrs.relation.Relates`, or by being an `ecrs.relation.Relation`, and the engine renumbers it through that (`E-Remap`).
/// `Q` may declare `static Value cycleFallback(ref QueryEngine, Key)`, the answer a demand for it gets while it is already running, and `static bool describeKey(ref const Key, ref char*)`, which appends the key to a cycle report and returns false if the string could not grow.
///
/// Validation follows Salsa's revisions: inputs carry `ChangedAt`, query entities carry `ChangedAt` and `Verification`, and a query re-runs only when a dependency changed after it was last verified.
/// A re-run whose value and produced components are unchanged keeps its old `ChangedAt` (early cutoff).
/// Unlike Salsa, a change is also pushed: each entity lists the queries that read it (`ReadBy`), `markChanged` marks them and their dependents stale, and a query no change reached is reused without visiting its dependencies, unless reusing it reports diagnostics, which come from walking them.
/// So re-validating a tree of queries after an edit costs in proportion to what the edit reached.
/// Dependencies are on whole entities; per (entity, component type) dependencies are the refinement if the extra re-verification shows up in profiles.
///
/// A component a query produces is read through that query: a reader demands the producer first, so it depends on it, and the producer's `ChangedAt` moves when what it produced changes.
///
/// A refused allocation fails every query running at the time (`fail`): each keeps no value and its demand returns null, so nothing built on a partial run is memoized, and the next demand runs it again.
/// `QueryEngine.refused` records that it happened.
/// The calls a query makes report it through their results as well, so a `compute` can stop early; one that hits a refused allocation of its own calls `fail`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// struct Double {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key * 2; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(*query!Double(engine, 21) == 42);
/// ---
module doir.query;

public import doir.query.execution;
public import doir.query.runtime;
public import doir.query.types;
