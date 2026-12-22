/// The semantics as memoized queries (`roadmap.md` Phase 7b, Principle 10): DOIRcore evaluates one declaration per query, over the engine's store, and the query keeps what that evaluation read as its `Reads` and what it wrote as its `Outputs`.
/// `Evaluate` is the unit: it runs `doir.core.semantics.evaluate` on its declaration with a state of its own, so an answer another query owns is never taken on trust; the core's demand of another declaration becomes that declaration's `Evaluate` (`R-Order`), a cycle between them a query cycle (`Q-Cycle`).
/// Every component the core writes is recorded as an output of the query that wrote it, and each effect-log entry is owned by it (`M-Flag`, `C-Order`), so an edit re-runs only the evaluations that read what changed, and a re-run that writes the same thing stops there (early cutoff).
/// The core's diagnostics become the query's, reported once per revision.
/// `typeOf` and `comptimeValue` read a declaration's answer: `type_of` and `evaluate_comptime`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "type : type = {}\nt : type = {}\nx : t\n") == 0);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// immutable ecrs.registry.EntityId[1] levels = [doir.source.rootOf(engine, file)];
/// assert(attach(semantics, engine, levels[]));
/// immutable typed = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, levels[0]).related[2];
/// assert(typeOf(engine, typed) == ecrs.context.getComponent!(doir.core.components.ast.Block)(store, levels[0]).related[1]);
/// ---
module doir.semantics;

static import diagnose;
static import doir.components.query;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.semantics;
static import doir.core.types;
static import doir.core.typing;
static import doir.effects;
static import doir.query;
static import doir.query.runtime;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.algorithm.mutation;
static import std.typecons;

version(unittest) {
	static import doir.core.positions;
	static import doir.core.strings;
	static import doir.source;
	static import fp.algorithms;
}

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// The core evaluation the semantic queries of one engine share, and the engine; it holds a pointer into itself, so it must not move between `attach` and `free`.
struct Semantics {
	doir.core.evaluation.Evaluation evaluation; /// Over the engine's store, under the full profile; owned.
	doir.query.QueryEngine* engine; /// The engine, borrowed.
	void* emitContext = null; /// Borrowed `doir.emit.EmitState` for lowering and emission queries, or null.
	bool function(void* context, ecrs.registry.EntityId entity) @nogc nothrow targetEntityHook = null; /// Optional predicate returning true when `entity` belongs to a target-specific backend level (`T-Split`).
	void* targetEntityContext = null; /// Opaque context forwarded to `targetEntityHook`.
	bool childTargetDependent = false; /// Accumulates transitive target dependence across nested `demandValue` calls (`T-Split`).
	size_t indexDepth = 0; /// Current merged-namespace nesting depth for `IndexBlock` (`IL-Nest`).
	doir.query.Revision revision; /// The revision the evaluation's layout memo was made in.
	ulong frozen; /// Which levels are frozen (`L-Freeze`), a bit per level index of the evaluation.
}

/// How a declaration's evaluation went.
enum Outcome : ubyte {
	answered, /// It has its answer.
	failed, /// It has none, and why was reported.
	pending, /// It needs what the full compiler does not do yet, said by `Evaluated.reason`.
}

/// The value of `Evaluate`: how the evaluation went, why and where it is pending if it is, and whether its reads depended on a target backend (`T-Split`).
struct Evaluated {
	mixin ecrs.relation.Relates!"at"; /// The call it is pending at, or `invalidEntity`.
	Outcome outcome; /// How it went.
	string reason; /// Why it is pending, a static string; empty otherwise.
	bool targetDependent = false; /// True when recorded reads or sensitivity touched a target-specific entity (`T-Split`).
}


// --- lifecycle ---------------------------------------------------------------

/// Attaches `semantics` to `engine`, whose store holds `levels`, the roots of the build's levels, the highest first and the builtin block last (`L-Tower`); the queries of `engine` evaluate through it from now on.
/// Returns false on a refused allocation.
///
/// Params:
///   semantics = Empty; it must not move afterwards.
///   engine = The engine, whose `strings` are set.
///   levels = The levels' roots.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// assert(attach(semantics, engine, null));
/// assert(engine.semantics is &semantics);
/// ---
bool attach(ref Semantics semantics, ref doir.query.QueryEngine engine, const(ecrs.registry.EntityId)[] levels) {
	assert(engine.semantics is null, "attaching two semantics to one engine");

	semantics.engine = &engine;
	semantics.revision = engine.revision;
	semantics.evaluation = doir.core.evaluation.Evaluation(engine.store, engine.strings, &engine.positions);
	semantics.evaluation.profile = doir.core.profile.Profile.full;
	semantics.evaluation.demand = doir.core.evaluation.DemandHooks(
		&semantics,
		&demandValue,
		&createOwned,
		&recordQueryRead,
		null,
		null,
		&readOverloadsAt,
		&resolveOverloadCallback,
		&checkBlockTermCallback,
		&indexBlockCallback,
	);
	foreach (root; levels)
		if (!doir.core.evaluation.addLevel(semantics.evaluation, root)) return false;
	engine.semantics = &semantics;
	engine.onEntityRemoved = &evictDeclaration;
	return true;
}

/// Frees what `semantics` owns and detaches it from its engine.
///
/// Params:
///   semantics = Semantics.
/// Examples:
/// ---
/// Semantics semantics;
/// free(semantics);
/// assert(semantics.engine is null);
/// ---
void free(ref Semantics semantics) {
	if (semantics.engine !is null) {
		if (semantics.engine.semantics is &semantics) semantics.engine.semantics = null;
		if (semantics.engine.onEntityRemoved is &evictDeclaration) semantics.engine.onEntityRemoved = null;
	}
	semantics.engine = null;
	doir.core.evaluation.free(semantics.evaluation);
}


// --- freezing ----------------------------------------------------------------

/// `freeze_level`: once level `level`'s comptime has run, folds its effect logs into the components readers in other levels read by entity alone (`L-Freeze`, `doir.effects.freezeLevel`), and marks it frozen.
/// It is an input commit, not a query: it starts a revision, and marks an entity changed only where a folded value differs from the last freeze, so early cutoff reaches across levels.
/// Returns false on a refused allocation, leaving the level unfrozen.
///
/// Params:
///   semantics = Attached semantics, with no query running.
///   level = The level's index in the evaluation, below `doir.core.evaluation.maxTowerLevels`.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// immutable ecrs.registry.EntityId[1] levels = [ecrs.context.addEntity(store)];
/// assert(attach(semantics, engine, levels[]));
/// assert(freezeLevel(semantics, 0));
/// assert(isFrozen(semantics, 0));
/// ---
bool freezeLevel(ref Semantics semantics, size_t level) {
	assert(level < fp.dynarray.size(semantics.evaluation.levels), "freezing a level the evaluation does not have");
	assert(doir.query.currentQuery(*semantics.engine) == ecrs.registry.invalidEntity, "freezing a level inside a query");

	doir.query.beginRevision(*semantics.engine);
	if (!doir.effects.freezeLevel(*semantics.engine, semantics.evaluation.levels[level])) return false;
	semantics.frozen |= 1UL << level;
	return true;
}

/// Whether level `level` is frozen: its comptime has run and no edit has reached it since (`L-Freeze`).
///
/// Params:
///   semantics = Semantics.
///   level = A level's index.
///
/// Returns: True if it is frozen.
/// Examples:
/// ---
/// Semantics semantics;
/// assert(!isFrozen(semantics, 0));
/// ---
bool isFrozen(ref const Semantics semantics, size_t level) {
	return level < doir.core.evaluation.maxTowerLevels && (semantics.frozen & (1UL << level)) != 0;
}

/// Unfreezes the level rooted at `root`, which an edit reached, and every level above it, those that see it through any chain of levels (`L-Freeze`); a flag per level, walking no dependency edge.
/// A root that is no level unfreezes nothing.
///
/// Params:
///   semantics = Attached semantics.
///   root = The root of the level the edit changed.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// immutable ecrs.registry.EntityId[2] levels = [ecrs.context.addEntity(store), ecrs.context.addEntity(store)];
/// assert(attach(semantics, engine, levels[]));
/// assert(freezeLevel(semantics, 1));
/// assert(freezeLevel(semantics, 0));
/// unfreeze(semantics, levels[1]);
/// assert(!isFrozen(semantics, 0));
/// assert(!isFrozen(semantics, 1));
/// ---
void unfreeze(ref Semantics semantics, ecrs.registry.EntityId root) {
	immutable edited = doir.core.evaluation.levelOf(semantics.evaluation, root);
	if (edited == fp.pointer.notFound || edited >= doir.core.evaluation.maxTowerLevels) return;
	ulong reached = 1UL << edited;
	immutable count = fp.dynarray.size(semantics.evaluation.levels);
	// A level above one reached is reached; each round adds at least one level or ends.
	foreach (round; 0 .. count) {
		immutable before = reached;
		foreach (from; 0 .. count)
			foreach (to; 0 .. count)
				if ((reached & (1UL << to)) && doir.core.evaluation.sees(semantics.evaluation, from, to)) reached |= 1UL << from;
		if (reached == before) break;
	}
	semantics.frozen &= ~reached;
	foreach (levelIndex; 0 .. count)
		if ((reached & (1UL << levelIndex)) != 0 && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*semantics.engine.store, semantics.evaluation.levels[levelIndex]))
			cast(void) ecrs.context.removeComponent!(doir.core.components.effects.FrozenRoot)(*semantics.engine.store, semantics.evaluation.levels[levelIndex]);
	assert(!isFrozen(semantics, edited), "the edited level stays frozen");
}

/// Evicts every target-dependent `Evaluate` query (and any query in `levelRoots` that transitively read one) across `levelRoots`, leaving target-independent memos intact, and clears cached type layouts before switching active targets (`T-Split`).
///
/// Params:
///   semantics = Attached semantics.
///   levelRoots = Root block entities of the shared levels (e.g. `std` and program).
///
/// Returns: Number of target-dependent declarations evicted.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// assert(attach(semantics, engine, null));
/// immutable ecrs.registry.EntityId[1] roots = [ecrs.context.addEntity(store)];
/// assert(evictTargetDependent(semantics, roots[]) == 0);
/// ---
size_t evictTargetDependent(ref Semantics semantics, const(ecrs.registry.EntityId)[] levelRoots) {
	if (semantics.engine is null || levelRoots.length == 0) return 0;
	fp.dynarray.free(semantics.evaluation.layouts);
	fp.dynarray.free(semantics.evaluation.states);
	doir.core.evaluation.clearLocalTypeMemos(semantics.evaluation);
	semantics.evaluation.useIndex.valid = false;
	auto store = semantics.engine.store;
	immutable keyId = ecrs.registry.componentId!(doir.components.query.QueryKey!Evaluate)();
	auto storage = keyId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, keyId);
	if (storage is null) return 0;

	struct Candidate {
		ecrs.registry.EntityId owner;
		ecrs.registry.EntityId declaration;
		bool evict;
	}
	fp.dynarray.DynamicArray!Candidate candidates;
	scope(exit) fp.dynarray.free(candidates);
	size_t maxEntityId = 0;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const cached = ecrs.context.findComponent!(doir.components.query.QueryValue!Evaluate)(*store, owner);
		if (cached is null) continue;
		immutable declaration = ecrs.context.getComponent!(doir.components.query.QueryKey!Evaluate)(*store, owner).key.related[0];
		if (!belongsToAnyLevel(semantics, declaration, levelRoots)) continue;
		if (cast(size_t) declaration > maxEntityId) maxEntityId = cast(size_t) declaration;
		if (!fp.dynarray.pushBack(candidates, Candidate(owner, declaration, cached.value.targetDependent))) return 0;
	}

	fp.dynarray.DynamicArray!ubyte evictedMap;
	scope(exit) fp.dynarray.free(evictedMap);
	if (!fp.dynarray.resize(evictedMap, maxEntityId + 1)) return 0;
	auto evictedFlags = fp.dynarray.slice(evictedMap);
	evictedFlags[] = 0;
	auto items = fp.dynarray.slice(candidates);
	foreach (ref item; items)
		if (item.evict) evictedFlags[cast(size_t) item.declaration] = 1;

	// Fixed-point closure: if a shared query read an entity whose evaluation is evicted, evict it too so no stale target-0 type/alias survives (`T-Split`).
	foreach (round; 0 .. items.length) {
		bool added = false;
		foreach (ref item; items) {
			if (item.evict) continue;
			const reads = ecrs.context.findComponent!(doir.components.query.Reads)(*store, item.owner);
			if (reads is null) continue;
			foreach (readEntity; fp.dynarray.slice(reads.related)) {
				immutable readIndex = cast(size_t) readEntity;
				if (readIndex >= evictedFlags.length || evictedFlags[readIndex] == 0) continue;
				item.evict = true;
				evictedFlags[cast(size_t) item.declaration] = 1;
				added = true;
				break;
			}
		}
		if (!added) break;
	}

	size_t evicted = 0;
	foreach (ref item; items) {
		if (!item.evict) continue;
		doir.query.evict!Evaluate(*semantics.engine, Evaluate.Key([item.declaration]));
		++evicted;
	}
	evictOverloadsFor(*semantics.engine, evictedFlags);
	return evicted;
}

private void evictOverloadsFor(ref doir.query.QueryEngine engine, const(ubyte)[] evictedFlags) {
	immutable keyId = ecrs.registry.componentId!(doir.components.query.QueryKey!ResolveOverload)();
	auto storage = keyId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *engine.store, keyId);
	if (storage is null) return;
	fp.dynarray.DynamicArray!(ResolveOverload.Key) keys;
	scope(exit) fp.dynarray.free(keys);
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const key = ecrs.context.findComponent!(doir.components.query.QueryKey!ResolveOverload)(*engine.store, owner);
		if (key is null) continue;
		immutable callIdx = cast(size_t) key.key.call;
		if (callIdx < evictedFlags.length && evictedFlags[callIdx] != 0)
			cast(void) fp.dynarray.pushBack(keys, key.key);
	}
	foreach (key; fp.dynarray.slice(keys))
		doir.query.evict!ResolveOverload(engine, key);
}

private bool belongsToAnyLevel(ref const Semantics semantics, ecrs.registry.EntityId entity, const(ecrs.registry.EntityId)[] levelRoots) {
	foreach (root; levelRoots)
		if (belongsToLevel(semantics, entity, root)) return true;
	return false;
}

/// Counts how many cached `Evaluate` queries inside `levelRoot` were target-independent (`sharedOnce`) versus target-dependent (`perTarget`) (`T-Split`).
///
/// Params:
///   semantics = Attached semantics.
///   levelRoot = Root entity of a shared level.
///   sharedOnce = Incremented for each target-independent cached query in `levelRoot`.
///   perTarget = Incremented for each target-dependent cached query in `levelRoot`.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// assert(attach(semantics, engine, null));
/// size_t sharedOnce = 0, perTarget = 0;
/// countLevelSharing(semantics, ecrs.context.addEntity(store), sharedOnce, perTarget);
/// assert(sharedOnce == 0);
/// assert(perTarget == 0);
/// ---
void countLevelSharing(ref const Semantics semantics, ecrs.registry.EntityId levelRoot, ref size_t sharedOnce, ref size_t perTarget) {
	if (semantics.engine is null || levelRoot == ecrs.registry.invalidEntity) return;
	auto store = semantics.engine.store;
	immutable keyId = ecrs.registry.componentId!(doir.components.query.QueryKey!Evaluate)();
	auto storage = keyId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, keyId);
	if (storage is null) return;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const cached = ecrs.context.findComponent!(doir.components.query.QueryValue!Evaluate)(*store, owner);
		if (cached is null) continue;
		immutable declaration = ecrs.context.getComponent!(doir.components.query.QueryKey!Evaluate)(*store, owner).key.related[0];
		if (!belongsToLevel(semantics, declaration, levelRoot)) continue;
		if (cached.value.targetDependent) ++perTarget;
		else ++sharedOnce;
	}
}

private bool belongsToLevel(ref const Semantics semantics, ecrs.registry.EntityId entity, ecrs.registry.EntityId levelRoot) {
	auto store = semantics.engine.store;
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. doir.core.limits.maxChain) {
		if (cursor == levelRoot) return true;
		if (cursor != entity && doir.core.evaluation.levelOf(semantics.evaluation, cursor) != fp.pointer.notFound)
			return false;
		if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor)) cursor = parent.parent;
		else if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, cursor)) cursor = made.declaration;
		else break;
	}
	return false;
}


// --- queries -----------------------------------------------------------------

/// Evaluates one declaration with DOIRcore, recording what it read as `Reads` and what it wrote as `Outputs`.
struct Evaluate {
	alias Key = ecrs.relation.Relation!1; /// The declaration.
	alias Value = Evaluated; /// How it went.

	/// Runs the core on the declaration `key` names, under the engine's attached `Semantics`.
	///
	/// Params:
	///   engine = The engine, with semantics attached.
	///   key = The declaration.
	///
	/// Returns: How it went.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static import ecrs.context;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// Semantics semantics;
	/// scope(exit) free(semantics);
	/// assert(attach(semantics, engine, null));
	/// assert(doir.query.query!Evaluate(engine, Evaluate.Key([ecrs.context.addEntity(store)])) !is null);
	/// ---
	static Evaluated compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto semantics = cast(Semantics*) engine.semantics;
		assert(semantics !is null, "a semantic query with no semantics attached");
		return evaluateOwned(*semantics, key.related[0]);
	}
}

/// Builds a block's `NameIndex` and checks duplicate declarations (`WF-Unique`, `R-Merge`) as one memoized query per block.
struct IndexBlock {
	/// Query key identifying the block plus `nameIndexEpoch` so mid-revision `paste_file` or `std.import` updates rebuild `NameIndex`.
	struct Key {
		mixin ecrs.relation.Relates!"block";
		uint epoch; /// Current `Evaluation.nameIndexEpoch`.
	}
	alias Value = bool; /// True once indexed.

	/// Indexes `key.block` under the engine's attached `Semantics`, owning its `NameIndex` output and `WF-Unique` diagnostics.
	///
	/// Params:
	///   engine = Query engine with semantics attached.
	///   key = Block entity and epoch key.
	///
	/// Returns: True on success, false on refusal.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static import ecrs.context;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// Semantics semantics;
	/// scope(exit) free(semantics);
	/// assert(attach(semantics, engine, null));
	/// assert(doir.query.query!IndexBlock(engine, IndexBlock.Key([ecrs.context.addEntity(store)], 0)) !is null);
	/// ---
	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto semantics = cast(Semantics*) engine.semantics;
		assert(semantics !is null, "an index query with no semantics attached");
		return indexBlockOwned(*semantics, key.block);
	}
}

/// Validates semantic block termination (`WF-Term`, `L-Entry`) as one memoized query per block.
struct CheckBlockTerm {
	alias Key = ecrs.relation.Relation!1; /// The block entity.
	alias Value = bool; /// True when termination is valid.

	/// Validates `key.related[0]` under the engine's attached `Semantics`.
	///
	/// Params:
	///   engine = Query engine with semantics attached.
	///   key = Block entity key.
	///
	/// Returns: True if the block terminates properly or is exempt.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static import ecrs.context;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// Semantics semantics;
	/// scope(exit) free(semantics);
	/// assert(attach(semantics, engine, null));
	/// assert(doir.query.query!CheckBlockTerm(engine, CheckBlockTerm.Key([ecrs.context.addEntity(store)])) !is null);
	/// ---
	static bool compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto semantics = cast(Semantics*) engine.semantics;
		assert(semantics !is null, "a block-termination query with no semantics attached");
		return checkBlockTermOwned(*semantics, key.related[0]);
	}
}

/// Evaluates every declaration and executable block under `root` and emits their semantic diagnostics into `manager` in deterministic lexical preorder.
/// Returns false on allocation refusal.
///
/// Params:
///   engine = Query engine with semantics attached.
///   root = Root block of the file to check.
///   manager = Diagnostic manager receiving emitted semantic diagnostics.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import diagnose;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "t : type = {}\n") == 0);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// immutable ecrs.registry.EntityId[1] levels = [doir.source.rootOf(engine, file)];
/// assert(attach(semantics, engine, levels[]));
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(checkFile(engine, levels[0], manager));
/// ---
bool checkFile(ref doir.query.QueryEngine engine, ecrs.registry.EntityId root, ref diagnose.Manager manager) {
	auto semantics = cast(Semantics*) engine.semantics;
	assert(semantics !is null, "checking a file with no semantics attached");
	diagnose.Manager* savedManager;
	savedManager = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedManager;
	auto evaluation = &semantics.evaluation;
	evaluation.refused = false;
	immutable ok = doir.core.evaluation.evaluateFile!((ref state, declaration) {
		const evaluated = doir.query.query!Evaluate(engine, Evaluate.Key([declaration]));
		return evaluated !is null;
	})(*evaluation, root);
	if (!ok || evaluation.refused || engine.refused) {
		evaluation.refused = false;
		return false;
	}
	engine.diagnostics = &manager;
	return collectBlockDiagnostics(engine, root, 0);
}

/// Value returned by `ResolveOverload`: the selected member function and status (`TF-Overload`).
struct ResolvedOverload {
	mixin ecrs.relation.Relates!"chosen"; /// Winning member function entity, or `invalidEntity`.
	doir.core.evaluation.OverloadStatus status; /// Resolution status.
}

/// Resolves an overload-set call at `(call, position)` via positioned `OverloadsLog` / frozen `Overloads` (`TF-Overload`, `C-Order`).
struct ResolveOverload {
	/// Query key identifying the call, overload set, and lexical call-site position.
	struct Key {
		mixin ecrs.relation.Relates!("call", "set");
		doir.core.positions.Position at; /// Lexical position of the call site.
	}
	alias Value = ResolvedOverload; /// The chosen member and status.

	/// Runs overload resolution under the engine's attached `Semantics`.
	///
	/// Params:
	///   engine = Query engine with semantics attached.
	///   key = Call, overload set, and position key.
	///
	/// Returns: Selected member and status.
	/// Examples:
	/// ---
	/// static import doir.core.positions;
	/// static import doir.query;
	/// static import ecrs.context;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// Semantics semantics;
	/// scope(exit) free(semantics);
	/// assert(attach(semantics, engine, null));
	/// immutable call = ecrs.context.addEntity(store), set = ecrs.context.addEntity(store);
	/// assert(doir.query.query!ResolveOverload(engine, ResolveOverload.Key([call, set], doir.core.positions.end)) !is null);
	/// ---
	static ResolvedOverload compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto semantics = cast(Semantics*) engine.semantics;
		assert(semantics !is null, "a semantic query with no semantics attached");
		auto evaluation = &semantics.evaluation;
		immutable savedHook = evaluation.demand.resolveOverload;
		immutable reported = fp.dynarray.size(evaluation.diagnostics);
		evaluation.demand.resolveOverload = null;
		scope(exit) evaluation.demand.resolveOverload = savedHook;
		immutable picked = doir.core.typing.selectOverload(*evaluation, key.call, key.set, key.at);
		reportThrough(engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(engine);
		}
		return ResolvedOverload([picked.chosen], picked.status);
	}
}

/// `type_of`: the type `declaration` is declared with, through its aliases, evaluating it first (`R-Order`); `invalidEntity` if it has none or could not be evaluated, which is reported.
///
/// Params:
///   engine = The engine, with semantics attached.
///   declaration = A declaration of its store.
///
/// Returns: Its type's entity, or `invalidEntity`.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// assert(attach(semantics, engine, null));
/// assert(typeOf(engine, ecrs.context.addEntity(store)) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId typeOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId declaration) {
	const evaluated = doir.query.query!Evaluate(engine, Evaluate.Key([declaration]));
	if (evaluated is null || evaluated.outcome == Outcome.failed || !doir.query.read(engine, declaration)) return ecrs.registry.invalidEntity;
	const type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*engine.store, declaration);
	return type is null ? ecrs.registry.invalidEntity : doir.core.types.through(*engine.store, type.type);
}

/// `evaluate_comptime`: the value `declaration` folds to, evaluating it first (`C-Order`); null if it folds to none.
///
/// Params:
///   engine = The engine, with semantics attached.
///   declaration = A declaration of its store.
///
/// Returns: Its value, or an empty `Nullable`.
/// Examples:
/// ---
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// Semantics semantics;
/// scope(exit) free(semantics);
/// assert(attach(semantics, engine, null));
/// assert(comptimeValue(engine, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!(doir.core.components.semantics.Comptime) comptimeValue(ref doir.query.QueryEngine engine, ecrs.registry.EntityId declaration) {
	const evaluated = doir.query.query!Evaluate(engine, Evaluate.Key([declaration]));
	if (evaluated is null || evaluated.outcome != Outcome.answered || !doir.query.read(engine, declaration)) return typeof(return).init;
	const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*engine.store, declaration);
	if (folded !is null) return typeof(return)(*folded);
	return doir.core.folding.valueOf((cast(Semantics*) engine.semantics).evaluation, declaration);
}


// --- helpers -----------------------------------------------------------------

version(unittest) package(doir) __gshared size_t runs; // How many evaluations ran, for the tests of what an edit re-runs.

// Runs the core on `declaration` as the running query: a state of its own, its reads, writes and diagnostics the query's.
private Evaluated evaluateOwned(ref Semantics semantics, ecrs.registry.EntityId declaration) {
	version(unittest) ++runs;
	auto evaluation = &semantics.evaluation;
	auto engine = semantics.engine;
	// A pre-evaluated declaration from a frozen `.bin.doir` module or IR synthesis (`markAnswered`) is already final; never re-run side-effecting builtins on it.
	if (doir.core.evaluation.persistentStateOf(*evaluation, declaration, doir.core.evaluation.Question.value) == doir.core.evaluation.State.answered) {
		cast(void) doir.query.read(*engine, declaration);
		return Evaluated([ecrs.registry.invalidEntity], Outcome.answered);
	}
	// A memo of layouts made before an edit may be stale; the evaluations that made it re-run as the edit reaches them.
	if (semantics.revision != engine.revision) {
		fp.dynarray.free(evaluation.layouts);
		semantics.revision = engine.revision;
	}
	// Stack-resident sparse state frame isolates this query in O(1) memory instead of reallocating dense `evaluation.states`.
	doir.core.evaluation.QueryStateFrame queryStates;
	doir.core.evaluation.QueryStateFrame* outerQueryStates;
	outerQueryStates = evaluation.activeQueryStates;
	evaluation.activeQueryStates = &queryStates;
	doir.core.evaluation.WriteLog* outerWrites = null;
	std.algorithm.mutation.swap(outerWrites, evaluation.writes);
	immutable outerOwner = evaluation.logOwner, outerPendingAt = evaluation.pendingAt;
	immutable outerReason = evaluation.pendingReason;
	immutable outerSensitivity = evaluation.targetSensitivity;
	immutable outerChildDep = semantics.childTargetDependent;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	doir.core.evaluation.WriteLog writes;
	doir.core.evaluation.ReadLog reads;
	scope(exit) {
		reportThrough(*engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(*engine);
		}
		doir.core.evaluation.free(writes);
		doir.core.evaluation.free(reads);
		evaluation.activeQueryStates = outerQueryStates;
		doir.core.evaluation.free(queryStates);
		std.algorithm.mutation.swap(outerWrites, evaluation.writes);
		evaluation.logOwner = outerOwner;
		evaluation.pendingAt = outerPendingAt;
		evaluation.pendingReason = outerReason;
		evaluation.targetSensitivity = cast(doir.core.evaluation.TargetSensitivity) (outerSensitivity | evaluation.targetSensitivity);
		semantics.childTargetDependent = outerChildDep;
	}
	immutable track = engine.trackDependencies || semantics.targetEntityHook !is null;
	evaluation.writes = engine.trackDependencies ? &writes : null;
	evaluation.logOwner = doir.query.currentQuery(*engine);
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	semantics.childTargetDependent = false;
	immutable answered = doir.core.semantics.evaluate(*evaluation, declaration, track ? &reads : null);
	immutable isTargetDep = semantics.childTargetDependent
		|| evaluation.targetSensitivity != doir.core.evaluation.TargetSensitivity.none
		|| (track && readsTargetEntity(semantics, fp.dynarray.slice(reads.entities)));
	Evaluated result = Evaluated([ecrs.registry.invalidEntity], answered ? Outcome.answered : Outcome.failed, null, isTargetDep);
	if (evaluation.pendingAt != ecrs.registry.invalidEntity) result = Evaluated([evaluation.pendingAt], Outcome.pending, evaluation.pendingReason, isTargetDep);
	if (!engine.trackDependencies) return result;
	// What it wrote is recorded even when it failed, so a re-run strips it.
	foreach (ref item; fp.dynarray.slice(writes.items))
		if (!doir.query.recordOutput(*engine, doir.components.query.Output(item.component, item.strip, item.hash, [item.entity]), doir.query.OutputUniqueness.shared_)) return result;
	foreach (entity; fp.dynarray.slice(reads.entities))
		if (entity != declaration && !doir.query.read(*engine, entity)) return result;
	cast(void) doir.query.read(*engine, declaration);
	return result;
}

// Returns true when any recorded read entity belongs to a target-specific backend level or already evaluated as target-dependent (`T-Split`).
private bool readsTargetEntity(ref Semantics semantics, const(ecrs.registry.EntityId)[] entities) {
	if (semantics.targetEntityHook is null) return false;
	auto store = semantics.engine.store;
	foreach (entity; entities) {
		if (semantics.targetEntityHook(semantics.targetEntityContext, entity)) return true;
		immutable queryEntity = doir.query.find!Evaluate(*semantics.engine, Evaluate.Key([entity]));
		if (queryEntity == ecrs.registry.invalidEntity) continue;
		const cached = ecrs.context.findComponent!(doir.components.query.QueryValue!Evaluate)(*store, queryEntity);
		if (cached !is null && cached.value.targetDependent) return true;
	}
	return false;
}

// Reports diagnostics collected in `evaluation` since `from` onto the running query.
private bool readOverloadsAt(void* rawContext, ecrs.registry.EntityId setEntity, doir.core.positions.Position at, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) outMembers) {
	auto semantics = cast(Semantics*) rawContext;
	auto engine = semantics.engine;
	if (!doir.query.read(*engine, setEntity)) return false;
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.Overloads)(*engine.store, setEntity)) {
		foreach (member; fp.dynarray.slice(frozen.related)) {
			bool seen = false;
			foreach (existing; fp.dynarray.slice(outMembers))
				if (existing == member) { seen = true; break; }
			if (!seen && !fp.dynarray.pushBack(outMembers, member)) {
				semantics.evaluation.refused = true;
				return false;
			}
		}
		return true;
	}
	if (!doir.effects.entitiesAt!(doir.core.components.effects.OverloadsLog)(*engine, setEntity, at, outMembers)) {
		semantics.evaluation.refused = true;
		return false;
	}
	return true;
}

private doir.core.evaluation.OverloadSelection resolveOverloadCallback(void* rawContext, ecrs.registry.EntityId call, ecrs.registry.EntityId setEntity, doir.core.positions.Position at) {
	auto semantics = cast(Semantics*) rawContext;
	const resolved = doir.query.query!ResolveOverload(*semantics.engine, ResolveOverload.Key([call, setEntity], at));
	if (resolved is null) return doir.core.evaluation.OverloadSelection.init;
	return doir.core.evaluation.OverloadSelection(resolved.chosen, resolved.status);
}

// Moves the diagnostics the core reported since `from` to the running query (Q-Cycle, and every rule the core checks).
private void reportThrough(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, size_t from) {
	auto diagnostics = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref diagnostic; diagnostics[from .. $]) {
		doir.core.diagnostics.Related[8] related;
		size_t count = 0;
		foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations))
			if (count < related.length) related[count++] = doir.core.diagnostics.Related([annotation.target], fp.string.slice(annotation.message));
		cast(void) doir.query.report(engine, diagnostic.subject, diagnostic.kind, fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint), related[0 .. count]); // a refusal fails the running queries
	}
	foreach (ref diagnostic; diagnostics[from .. $]) doir.core.diagnostics.free(diagnostic);
	cast(void) fp.dynarray.removeLast(evaluation.diagnostics, diagnostics.length - from);
}

// The core's demand of another declaration, as that declaration's query.
private bool demandValue(void* context, ecrs.registry.EntityId declaration) {
	auto semantics = cast(Semantics*) context;
	const evaluated = doir.query.query!Evaluate(*semantics.engine, Evaluate.Key([declaration]));
	if (evaluated !is null && evaluated.targetDependent) semantics.childTargetDependent = true;
	return evaluated !is null && evaluated.outcome != Outcome.failed;
}

// An entity the core makes, owned by the running query, so its re-run hands back the same id.
private ecrs.registry.EntityId createOwned(void* context, ecrs.registry.EntityId origin) {
	auto semantics = cast(Semantics*) context;
	if (doir.query.runtime.runsNoQuery(*semantics.engine))
		return ecrs.context.addEntity(*semantics.engine.store);
	return doir.query.createEntity(*semantics.engine, origin);
}

private bool indexBlockOwned(ref Semantics semantics, ecrs.registry.EntityId block) {
	auto evaluation = &semantics.evaluation;
	auto engine = semantics.engine;
	if (engine.trackDependencies && !doir.query.read(*engine, block)) return false;
	doir.core.evaluation.WriteLog* outerWrites = null;
	std.algorithm.mutation.swap(outerWrites, evaluation.writes);
	immutable outerOwner = evaluation.logOwner;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	doir.core.evaluation.WriteLog writes;
	scope(exit) {
		reportThrough(*engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(*engine);
		}
		doir.core.evaluation.free(writes);
		std.algorithm.mutation.swap(outerWrites, evaluation.writes);
		evaluation.logOwner = outerOwner;
	}
	evaluation.writes = engine.trackDependencies ? &writes : null;
	evaluation.logOwner = doir.query.currentQuery(*engine);
	immutable indexed = doir.core.resolution.buildBlockIndex(*evaluation, block, semantics.indexDepth);
	if (engine.trackDependencies) {
		foreach (ref item; fp.dynarray.slice(writes.items))
			if (!doir.query.recordOutput(*engine, doir.components.query.Output(item.component, item.strip, item.hash, [item.entity]), doir.query.OutputUniqueness.shared_)) {
				cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*engine.store, block);
				return false;
			}
	}
	return !evaluation.refused && indexed;
}

private bool isFrozenEntity(ref const Semantics semantics, ecrs.registry.EntityId entity) {
	if (semantics.frozen == 0) return false;
	auto store = semantics.engine.store;
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. doir.core.limits.maxChain) {
		immutable level = doir.core.evaluation.levelOf(semantics.evaluation, cursor);
		if (level != fp.pointer.notFound) return isFrozen(semantics, level);
		if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor)) cursor = parent.parent;
		else break;
	}
	return false;
}

private bool indexBlockCallback(void* rawContext, ecrs.registry.EntityId block, size_t depth) {
	auto semantics = cast(Semantics*) rawContext;
	auto engine = semantics.engine;
	if (engine.edgesMissing && isFrozenEntity(*semantics, block)
		&& ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*engine.store, block))
		return true;
	immutable savedDepth = semantics.indexDepth;
	semantics.indexDepth = depth;
	scope(exit) semantics.indexDepth = savedDepth;
	const indexed = doir.query.query!IndexBlock(*engine, IndexBlock.Key([block], semantics.evaluation.nameIndexEpoch));
	return indexed !is null && *indexed;
}

private bool checkBlockTermOwned(ref Semantics semantics, ecrs.registry.EntityId block) {
	auto evaluation = &semantics.evaluation;
	auto engine = semantics.engine;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	doir.core.evaluation.ReadLog reads;
	scope(exit) {
		reportThrough(*engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(*engine);
		}
		doir.core.evaluation.free(reads);
	}
	immutable valid = doir.core.semantics.checkBlockTermination(*evaluation, block, engine.trackDependencies ? &reads : null);
	if (engine.trackDependencies) {
		foreach (entity; fp.dynarray.slice(reads.entities))
			if (entity != block && !doir.query.read(*engine, entity)) return false;
		if (!doir.query.read(*engine, block)) return false;
	}
	return !evaluation.refused && valid;
}

private bool recordQueryRead(void* rawContext, ecrs.registry.EntityId entity) {
	auto semantics = cast(Semantics*) rawContext;
	if (doir.query.runtime.runsNoQuery(*semantics.engine)) return true;
	return doir.query.read(*semantics.engine, entity);
}

private bool checkBlockTermCallback(void* rawContext, ref doir.core.evaluation.Evaluation, ecrs.registry.EntityId block) {
	auto semantics = cast(Semantics*) rawContext;
	const checked = doir.query.query!CheckBlockTerm(*semantics.engine, CheckBlockTerm.Key([block]));
	return checked !is null;
}

// bounded: `doir.core.limits.maxNesting`, checked on entry
private bool collectBlockDiagnostics(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, size_t depth) {
	if (depth > doir.core.limits.maxNesting) return true;
	auto semantics = cast(Semantics*) engine.semantics;
	immutable epoch = semantics is null ? 0 : semantics.evaluation.nameIndexEpoch;
	if (!doir.query.runtime.emitQueryDiagnostics(engine, doir.query.find!IndexBlock(engine, IndexBlock.Key([block], epoch)))) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, block);
	if (entries !is null) {
		foreach (child; fp.dynarray.slice(entries.related)) {
			if (!doir.query.runtime.emitQueryDiagnostics(engine, doir.query.find!Evaluate(engine, Evaluate.Key([child])))) return false;
			if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*engine.store, child))
				if (!collectBlockDiagnostics(engine, child, depth + 1)) return false;
		}
	}
	return doir.query.runtime.emitQueryDiagnostics(engine, doir.query.find!CheckBlockTerm(engine, CheckBlockTerm.Key([block])));
}

// Evicts a removed declaration's evaluation, stripping any shared-log effects it wrote on live entities and marking them changed.
private void evictDeclaration(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	auto semantics = cast(Semantics*) engine.semantics;
	immutable epoch = semantics is null ? 0 : semantics.evaluation.nameIndexEpoch;
	doir.query.evict!IndexBlock(engine, IndexBlock.Key([entity], epoch));
	doir.query.evict!CheckBlockTerm(engine, CheckBlockTerm.Key([entity]));
	immutable queryEntity = doir.query.find!Evaluate(engine, Evaluate.Key([entity]));
	if (queryEntity == ecrs.registry.invalidEntity) return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) targets;
	scope(exit) fp.dynarray.free(targets);
	if (auto outputs = ecrs.context.findComponent!(doir.components.query.Outputs)(*engine.store, queryEntity)) {
		foreach (ref item; fp.dynarray.slice(outputs.items)) {
			if (item.entity == entity) continue;
			if (!ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(*engine.store, item.entity)
				&& !ecrs.context.hasComponent!(doir.core.components.effects.OverloadsLog)(*engine.store, item.entity)
				&& !ecrs.context.hasComponent!(doir.core.components.effects.OnLog)(*engine.store, item.entity)
				&& !ecrs.context.hasComponent!(doir.core.components.effects.AlignmentLog)(*engine.store, item.entity))
				continue;
			cast(void) fp.dynarray.pushBack(targets, item.entity); // best effort on refusal; outputs still strip below
		}
	}
	doir.query.evict!Evaluate(engine, Evaluate.Key([entity]));
	foreach (target; fp.dynarray.slice(targets)) cast(void) doir.query.markChanged(engine, target); // best effort
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.build;
	static import fp.io;

	// A build of the builtin block and two files in one engine: `lib.doir` below `main.doir`.
	private struct Fixture {
		ecrs.context.Context store;
		doir.query.QueryEngine engine;
		doir.core.strings.Strings strings;
		diagnose.Manager manager;
		Semantics semantics;
		ecrs.registry.EntityId[3] files;
	}

	private void setUp(ref Fixture fixture, const(char)[] lib, const(char)[] main) {
		fixture.store = ecrs.context.create();
		fixture.engine = doir.query.create(fixture.store);
		fixture.engine.strings = &fixture.strings;
		fixture.engine.diagnostics = &fixture.manager;
		static immutable string[3] paths = ["main.doir", "lib.doir", "compiler.doir"];
		foreach (i, path; paths) fixture.files[i] = doir.source.addFile(fixture.engine, fixture.strings, path);
		assert(doir.source.commit(fixture.engine, fixture.strings, fixture.files[2], doir.build.builtinText) == 0, "the builtin block commits");
		commit(fixture, lib, main);
		immutable ecrs.registry.EntityId[3] levels = [doir.source.rootOf(fixture.engine, fixture.files[0]), doir.source.rootOf(fixture.engine, fixture.files[1]), doir.source.rootOf(fixture.engine, fixture.files[2])];
		assert(attach(fixture.semantics, fixture.engine, levels[]), "the semantics attach");
	}

	private void commit(ref Fixture fixture, const(char)[] lib, const(char)[] main) {
		assert(doir.source.commit(fixture.engine, fixture.strings, fixture.files[1], lib) == 0, "the library commits");
		assert(doir.source.commit(fixture.engine, fixture.strings, fixture.files[0], main) == 0, "the program commits");
	}

	private void tearDown(ref Fixture fixture) {
		free(fixture.semantics);
		diagnose.free(fixture.manager);
		doir.query.free(fixture.engine);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	// Appends `parts` to `into`.
	private void put(ref fp.string.String into, const(char)[][] parts...) {
		foreach (part; parts) assert(fp.string.concatenate(into, part), "the description grows");
	}

	// Appends ` <prefix><number>` to `into`.
	private void putNumber(ref fp.string.String into, string prefix, ulong number) {
		auto text = fp.string.format(" %s%llu", prefix.ptr, number);
		assert(!text.isNull, "the number formats");
		put(into, fp.string.slice(text.get));
		fp.string.free(text.get);
	}

	// Appends one line per declaration of `block`, the library's and then the program's: its name, outcome, type and value; nested namespaces too.
	private void describeBlock(ref Fixture fixture, ecrs.registry.EntityId block, ref fp.string.String into) {
		foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, block).related)) {
			const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(fixture.store, entity);
			put(into, name is null ? "_" : doir.core.strings.text(fixture.strings, name.value));
			const evaluated = doir.query.query!Evaluate(fixture.engine, Evaluate.Key([entity]));
			assert(evaluated !is null, "the evaluation is answered");
			static immutable string[3] outcomes = [" answered", " failed", " pending"];
			put(into, outcomes[evaluated.outcome]);
			// What a reader of the declaration sees, through an alias it is (A-Transparent).
			immutable seen = doir.core.types.through(fixture.store, entity);
			immutable type = typeOf(fixture.engine, seen);
			const typeName = type == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.Name)(fixture.store, type);
			put(into, " : ", typeName is null ? "?" : doir.core.strings.text(fixture.strings, typeName.value));
			auto value = comptimeValue(fixture.engine, seen);
			if (!value.isNull && value.get.kind == doir.core.components.semantics.ComptimeKind.integer) putNumber(into, "= ", value.get.bits);
			const layout = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(fixture.store, seen);
			if (layout !is null && layout.size) putNumber(into, "size ", layout.size);
			put(into, "\n");
			const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(fixture.store, entity);
			if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace)) describeBlock(fixture, entity, into);
		}
	}

	// The fixture's answers and the diagnostics they report, as text.
	private fp.string.String describe(ref Fixture fixture) {
		diagnose.free(fixture.manager);
		fixture.manager = diagnose.Manager.init;
		fp.string.String into;
		describeBlock(fixture, doir.source.rootOf(fixture.engine, fixture.files[1]), into);
		describeBlock(fixture, doir.source.rootOf(fixture.engine, fixture.files[0]), into);
		foreach (ref diagnostic; fp.dynarray.slice(fixture.manager.diagnostics)) put(into, "! ", fp.string.slice(diagnostic.message), "\n");
		return into;
	}

	private enum string libraryText = "machine : namespace = {\n\t%8 : compiler.pointer_sized = 8\n\tu8 : type = compiler.base_type(%8, %8)\n\twidth : compiler.pointer_sized = 16\n}\n";
	private enum string programText = "a : machine.u8 = 1\np : type = compiler.pointer(machine.u8)\nq : p\nt : type = compiler.base_type(machine.width, machine.width)\nunrelated : compiler.pointer_sized = 9\n";
}

@system unittest { // each declaration is answered by its own evaluation, a forward reference through the other's (R-Order), and an edit re-runs only what read the edited declaration
	Fixture fixture;
	setUp(fixture, libraryText, programText);
	scope(exit) tearDown(fixture);
	auto before = describe(fixture);
	scope(exit) fp.string.free(before);
	assert(fp.string.contains(fp.string.slice(before), "a answered : u8"), "a is typed by the library's u8");
	assert(fp.string.contains(fp.string.slice(before), "t answered : type size 16"), "t is as wide as the library's width");
	assert(fp.string.contains(fp.string.slice(before), "unrelated answered : pointer_sized = 9"), "unrelated folds");

	// The width changes: its own evaluation and t's re-run; a's, p's, q's and unrelated's do not.
	commit(fixture, "machine : namespace = {\n\t%8 : compiler.pointer_sized = 8\n\tu8 : type = compiler.base_type(%8, %8)\n\twidth : compiler.pointer_sized = 32\n}\n", programText);
	immutable beforeRuns = runs;
	auto after = describe(fixture);
	scope(exit) fp.string.free(after);
	assert(fp.string.contains(fp.string.slice(after), "t answered : type size 32"), "t sees the new width");
	assert(fp.string.contains(fp.string.slice(after), "a answered : u8"), "a is still typed");
	assert(runs - beforeRuns <= 3, "only the width's evaluation and its readers re-run");
}

@system unittest { // two aliases of each other are a cycle where one is used, reported with its chain (Q-Cycle)
	Fixture fixture;
	setUp(fixture, libraryText, "x : alias = y\ny : alias = x\nuse : x\n");
	scope(exit) tearDown(fixture);
	auto described = describe(fixture);
	scope(exit) fp.string.free(described);
	assert(fp.string.contains(fp.string.slice(described), "Q-Cycle"), "the cycle is reported");
}

@system unittest { // seeded: after each random edit, the incremental answers and diagnostics equal those of a cold build of the same text
	static immutable string[6] widths = ["1", "4", "8", "16", "32", "64"];
	static immutable string[5] programs = [programText,
		"a : machine.u8 = 2\np : type = compiler.pointer(machine.u8)\nq : p\nt : type = compiler.base_type(machine.width, machine.width)\nunrelated : compiler.pointer_sized = 9\n",
		"t : type = compiler.base_type(machine.width, machine.width)\na : machine.u8 = 1\n",
		"a : machine.missing = 1\nunrelated : compiler.pointer_sized = 9\n",
		"p : type = compiler.pointer(machine.u8)\npp : type = compiler.pointer(p)\nq : pp\n"];
	foreach (seed; 0 .. 8) {
		auto random = fp.algorithms.createRandom(seed + 1);
		Fixture incremental;
		setUp(incremental, libraryText, programText);
		scope(exit) tearDown(incremental);
		fp.string.free(describe(incremental));
		foreach (step; 0 .. 6) {
			auto lib = fp.string.joined("machine : namespace = {\n\t%8 : compiler.pointer_sized = 8\n\tu8 : type = compiler.base_type(%8, %8)\n\twidth : compiler.pointer_sized = ", widths[fp.algorithms.randomBelow(random, widths.length)], "\n}\n").get;
			scope(exit) fp.string.free(lib);
			const main = programs[fp.algorithms.randomBelow(random, programs.length)];
			commit(incremental, fp.string.slice(lib), main);
			auto warm = describe(incremental);
			scope(exit) fp.string.free(warm);
			Fixture cold;
			setUp(cold, fp.string.slice(lib), main);
			scope(exit) tearDown(cold);
			auto fresh = describe(cold);
			scope(exit) fp.string.free(fresh);
			if (fp.string.slice(warm) != fp.string.slice(fresh)) cast(void) fp.io.print("seed ", seed, " step ", step, "\nincremental:\n", warm, "cold:\n", fresh);
			assert(fp.string.slice(warm) == fp.string.slice(fresh), "incremental equals cold");
		}
	}
}

@system unittest { // freezing is per level; an edit of the library unfreezes it and the program above it, not the builtin block beneath (L-Freeze)
	Fixture fixture;
	setUp(fixture, libraryText, programText);
	scope(exit) tearDown(fixture);
	fp.string.free(describe(fixture));
	foreach_reverse (level; 0 .. 3) assert(freezeLevel(fixture.semantics, level), "each level freezes, the lowest first");
	foreach (level; 0 .. 3) assert(isFrozen(fixture.semantics, level), "every level is frozen");
	commit(fixture, libraryText, programText);
	unfreeze(fixture.semantics, doir.source.rootOf(fixture.engine, fixture.files[1]));
	assert(!isFrozen(fixture.semantics, 1), "the edited library is not frozen");
	assert(!isFrozen(fixture.semantics, 0), "nor the program above it");
	assert(isFrozen(fixture.semantics, 2), "the builtin block beneath it stays frozen");
	unfreeze(fixture.semantics, ecrs.context.addEntity(fixture.store));
	assert(isFrozen(fixture.semantics, 2), "an entity that is no level unfreezes nothing");
	assert(freezeLevel(fixture.semantics, 1), "the library re-freezes after the edit");
	assert(freezeLevel(fixture.semantics, 0), "and the program");
	fp.string.free(describe(fixture));
	assert(isFrozen(fixture.semantics, 0), "answers read after the freeze leave it frozen");
}

@system unittest { // editing a declaration from a named type to an inline function type keeps its parser-owned TypeOf, and deleting a modifier strips its FlagsLog entry
	Fixture fixture;
	setUp(fixture, libraryText, "f : machine.u8 = 1\n");
	scope(exit) tearDown(fixture);
	auto before = describe(fixture);
	scope(exit) fp.string.free(before);
	assert(fp.string.contains(fp.string.slice(before), "f answered : u8"), "f starts with named type u8");

	commit(fixture, libraryText, "f : (a: machine.u8) -> machine.u8 = {\n\t_ : _ = a\n}\n");
	auto after = describe(fixture);
	scope(exit) fp.string.free(after);
	immutable declaration = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, doir.source.rootOf(fixture.engine, fixture.files[0])).related[0];
	const fnType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(fixture.store, declaration);
	assert(fnType !is null, "re-running f preserves its parser-written TypeOf");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, fnType.type), "re-running f preserves its inline function type");

	// Deleting a declaration whose evaluation wrote a FlagsLog entry strips that entry from the still-live type.
	commit(fixture, libraryText, "s : type = {\n\ta : machine.u8\n}\n_ : type = compiler.never_comptime(s)\n");
	fp.string.free(describe(fixture));
	immutable structDecl = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, doir.source.rootOf(fixture.engine, fixture.files[0])).related[0];
	assert((doir.core.types.flagsAt(fixture.semantics.evaluation, structDecl, doir.core.positions.end) & doir.core.components.ast.Flags.NeverComptime) != 0, "modifier applied NeverComptime");
	commit(fixture, libraryText, "s : type = {\n\ta : machine.u8\n}\n");
	assert((doir.core.types.flagsAt(fixture.semantics.evaluation, structDecl, doir.core.positions.end) & doir.core.components.ast.Flags.NeverComptime) == 0, "deleting the modifier stripped NeverComptime from s");
}
