/// Flag modifiers (`M-Flag`): `c : type = μ(a)` adds μ's flag to what `a` stands for (`M-Alias`), as an entry of its positioned log owned by `c`, and makes `c` an alias of it (`A-Bind`).
/// A read at a position sees the flags applied before it (`M-Lexical`, `C-Order`), whatever order demand evaluated them in; applying one twice is applying it once, and order does not matter (`M-Idempotent`, `M-Commute`).
/// A type both `AlwaysComptime` and `NeverComptime`, `AlwaysComptime` and `SharedBody`, or `Inline` and `NeverInline` is ill-formed (`M-Flag`), and a type of a lower level is frozen before this one runs (`M-Freeze`).
/// `freeze` folds every log of a level once into the `FrozenFlags` that cross-level readers read by entity alone (`L-Freeze`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable t = ecrs.context.addEntity(store), c = ecrs.context.addEntity(store);
/// assert(apply(evaluation, c, t, doir.core.components.ast.Flags.Packed));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Alias)(store, c).target == t);
/// ---
module doir.core.modifiers;

static import fp.dynarray;
static import fp.pointer;
static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;
static import ecrs.registry;
static import ecrs.storage;

static import doir.core.limits;
static import doir.core.logs;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.diagnostics;
static import doir.core.types;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.source;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// The pairs of flags no entity may carry both of (`M-Flag`).
static immutable uint[2][3] contradictions = [
	[doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.NeverComptime],
	[doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.SharedBody],
	[doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.NeverInline],
];

/// How to fix contradictory flags (`M-Flag`).
enum contradictionHint = "remove one of the two modifiers; no type is both AlwaysComptime and NeverComptime, AlwaysComptime and SharedBody, or Inline and NeverInline";

/// How to fix a modifier of a lower level's type (`M-Freeze`).
enum frozenHint = "make a variant of the type with std.types.distinct_copy, and modify that; a lower level's types are frozen before this level runs";

/// The flags of the flag modifiers, as `apply` takes them (`M-Flag`).
enum uint modifierFlags = doir.core.components.ast.Flags.AlwaysComptime | doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.SharedBody
	| doir.core.components.ast.Flags.Union | doir.core.components.ast.Flags.Packed | doir.core.components.ast.Flags.ReadOnly
	| doir.core.components.ast.Flags.Inline | doir.core.components.ast.Flags.NeverInline | doir.core.components.ast.Flags.Flatten;


// --- levels ------------------------------------------------------------------

/// The root of the level `e` belongs to: the root its `Parent` chain reaches, or, for an entity evaluation made, that of the declaration it was made for (`L-Tower`); invalid if it reaches none.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable e = ecrs.context.addEntity(store);
/// assert(rootOf(store, e) == e);
/// ---
EntityId rootOf(ref const ecrs.context.Context store, EntityId e) {
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, e)) e = parent.parent;
		else if (auto made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(store, e)) e = made.declaration;
		else return e;
	}
	return invalidEntity;
}

// Where `e`'s level is among the levels, the program's 0, or `fp.pointer.notFound`.
private size_t levelIndex(ref const doir.core.evaluation.Evaluation evaluation, EntityId e) {
	immutable root = rootOf(*evaluation.store, e);
	return root == invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, root);
}


// --- applying ----------------------------------------------------------------

// Appends `name`'s spelling, or a description of it, to `into`; false on refusal.
private bool describe(ref const doir.core.evaluation.Evaluation evaluation, EntityId e, ref char* into) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, e);
	if (name is null || evaluation.strings is null) return fp.string.concatenate(into, "this type");
	return fp.string.concatenate(into, "`") && fp.string.concatenate(into, doir.core.strings.text(*evaluation.strings, name.value)) && fp.string.concatenate(into, "`");
}

// Reports at `c` that its modifier of `target` would give it both flags of `pair`, annotating where the other was applied.
private void reportContradiction(ref doir.core.evaluation.Evaluation evaluation, EntityId c, EntityId target, uint flag, uint existing) {
	uint other = 0;
	foreach (pair; contradictions) {
		immutable candidate = pair[0] == flag ? pair[1] : pair[1] == flag ? pair[0] : 0;
		if (candidate != 0 && (existing & candidate) != 0) {
			other = candidate;
			break;
		}
	}
	EntityId applied = invalidEntity;
	if (auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(*evaluation.store, target))
		foreach (ref entry; fp.dynarray.slice(log.entries))
			if ((entry.effect & other) != 0) applied = entry.owner;
	char* message = null;
	scope(exit) fp.string.free(message);
	if (!fp.string.concatenate(message, "M-Flag: this would make ") || !describe(evaluation, target, message) || !fp.string.concatenate(message, " carry two flags that contradict each other")) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[2] related = [doir.core.diagnostics.Related([target], "the type both flags would be on"), doir.core.diagnostics.Related([applied == invalidEntity ? target : applied], "the other flag is applied here")];
	cast(void) doir.core.evaluation.report(evaluation, c, diagnose.Kind.error, fp.string.slice(message), contradictionHint, related[0 .. applied == invalidEntity ? 1 : 2]); // a refusal sets `refused`
}

// Reports at `c` that it modifies `target`, a type of a level below its own, frozen before it runs (M-Freeze).
private void reportFrozen(ref doir.core.evaluation.Evaluation evaluation, EntityId c, EntityId target) {
	char* message = null;
	scope(exit) fp.string.free(message);
	if (!fp.string.concatenate(message, "M-Freeze: this modifies ") || !describe(evaluation, target, message) || !fp.string.concatenate(message, ", a type of a lower level, which is frozen before this level runs")) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], "the type is declared here, in a lower level")];
	cast(void) doir.core.evaluation.report(evaluation, c, diagnose.Kind.error, fp.string.slice(message), frozenHint, related[]); // a refusal sets `refused`
}

/// Applies the flag modifier of `flag` from declaration `c` to what `target` stands for (`M-Flag`, `M-Alias`): an entry of its positioned log at `c`'s position, owned by `c`, and `c` made an alias of it (`A-Bind`).
/// A target of a lower level than `c`'s is `M-Freeze`, and one that would carry two contradictory flags is `M-Flag`, both reported at `c` with nothing applied.
/// Returns false for those and on a refused allocation, which sets `evaluation.refused` and applies nothing.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable t = ecrs.context.addEntity(store), c = ecrs.context.addEntity(store), d = ecrs.context.addEntity(store);
/// assert(apply(evaluation, c, t, doir.core.components.ast.Flags.AlwaysComptime));
/// assert(!apply(evaluation, d, t, doir.core.components.ast.Flags.NeverComptime));
/// ---
bool apply(ref doir.core.evaluation.Evaluation evaluation, EntityId c, EntityId target, uint flag) {
	assert(flag != 0 && (flag & ~modifierFlags) == 0 && (flag & (flag - 1)) == 0, "doir.core.modifiers: applying a flag no modifier has (M-Flag)");
	auto store = evaluation.store;
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, target);
		if (alias_ is null) break;
		target = alias_.target;
	}
	immutable own = levelIndex(evaluation, c), targets = levelIndex(evaluation, target);
	if (own != fp.pointer.notFound && targets != fp.pointer.notFound && targets > own) {
		reportFrozen(evaluation, c, target);
		return false;
	}
	immutable existing = doir.core.types.flagsAt(evaluation, target, doir.core.positions.end);
	immutable flags = existing | flag;
	foreach (pair; contradictions)
		if ((flags & pair[0]) != 0 && (flags & pair[1]) != 0) {
			reportContradiction(evaluation, c, target, flag, existing);
			return false;
		}
	auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, c);
	immutable at = key is null ? doir.core.positions.end : key.at;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.FlagsLog)(*store, target);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, doir.core.logs.Entry!uint([c], at, flag))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, doir.core.logs.Entry!uint([c], at, flag)))) {
		if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, c, doir.core.components.ast.Alias([target]))) return true;
		doir.core.logs.removeOwnerEntries!(doir.core.components.effects.FlagsLog)(*store, target, 0, c);
	}
	evaluation.refused = true;
	return false;
}


// --- freezing ----------------------------------------------------------------

/// Folds the flags log of every entity of the level rooted at `root` into its `FrozenFlags`, the flags with every modifier applied, which readers across levels read by entity alone (`L-Freeze`, `M-Freeze`).
/// Returns false on a refused allocation, which sets `evaluation.refused`; the entities frozen before it keep their `FrozenFlags`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(freeze(evaluation, ecrs.context.addEntity(store)));
/// ---
bool freeze(ref doir.core.evaluation.Evaluation evaluation, EntityId root) {
	auto store = evaluation.store;
	immutable id = ecrs.registry.componentId!(doir.core.components.effects.FlagsLog)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, id);
	if (storage is null) return true;
	// Every entity with a log, former results included, which have no place in the tree but a level all the same.
	foreach (e; ecrs.storage.slotOwnersOf(*storage)) {
		if (e == invalidEntity || rootOf(*store, e) != root) continue;
		immutable flags = doir.core.types.flagsAt(evaluation, e, doir.core.positions.end);
		if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenFlags)(*store, e, doir.core.components.effects.FrozenFlags(flags))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		EntityId root;
	}

	private void setUp(ref Fixture f, const(char)[] text, const(char)[] lower = null) {
		f.store = ecrs.context.create();
		f.evaluation = doir.core.evaluation.Evaluation(&f.store, &f.strings, &f.positions);
		f.root = doir.core.parse.parse(f.store, f.strings, f.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(f.evaluation, f.root));
		if (lower !is null) assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, lower).get.root));
	}

	private void tearDown(ref Fixture f) {
		doir.core.evaluation.free(f.evaluation);
		doir.core.positions.free(f.positions);
		doir.core.strings.free(f.strings);
		ecrs.context.free(f.store);
	}

	private EntityId entry(ref Fixture f, EntityId block, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, block).related[i];
	}

	private doir.core.positions.Position keyOf(ref Fixture f, EntityId e) {
		return ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(f.store, e).at;
	}
}

unittest { // seeded: applications in any demand order are read in lexical order, idempotent and commuting, and a refused one applies nothing
	static import fp.algorithms;
	enum targets = 3, appliers = 10;
	static immutable uint[6] flags = [doir.core.components.ast.Flags.Packed, doir.core.components.ast.Flags.Union, doir.core.components.ast.Flags.ReadOnly,
		doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.Flatten];
	auto random = fp.algorithms.createRandom(0x30D1);
	foreach (round; 0 .. 60) {
		Fixture f;
		setUp(f, "t0 : type = {}\nt1 : type = {}\nt2 : type = {}\nc0 : T\nc1 : T\nc2 : T\nc3 : T\nc4 : T\nc5 : T\nc6 : T\nc7 : T\nc8 : T\nc9 : T\n");
		scope(exit) tearDown(f);
		size_t[appliers] target;
		uint[appliers] flag;
		bool[appliers] applied;
		size_t[appliers] order;
		foreach (i; 0 .. appliers) {
			target[i] = fp.algorithms.randomBelow(random, targets);
			flag[i] = flags[fp.algorithms.randomBelow(random, flags.length)];
			order[i] = i;
		}
		foreach (i; 0 .. appliers) {
			immutable j = i + fp.algorithms.randomBelow(random, appliers - i);
			immutable swapped = order[i];
			order[i] = order[j];
			order[j] = swapped;
		}
		// Demand evaluates the applications in a random order, some refused, each retried until it applies.
		foreach (i; order) {
			immutable c = entry(f, f.root, targets + i), t = entry(f, f.root, target[i]);
			for (;;) {
				auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(f.store, t);
				immutable before = log is null ? 0 : fp.dynarray.length(log.entries);
				auto allocator = fp.testing.limitAllocations(fp.algorithms.randomBelow(random, 3) == 0 ? fp.algorithms.randomBelow(random, 2) : size_t.max);
				immutable ok = apply(f.evaluation, c, t, flag[i]);
				fp.testing.restoreAllocator(allocator);
				log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(f.store, t);
				immutable after = log is null ? 0 : fp.dynarray.length(log.entries);
				if (ok) {
					assert(after == before + 1 && ecrs.context.getComponent!(doir.core.components.ast.Alias)(f.store, c).target == t);
					break;
				}
				assert(f.evaluation.refused && after == before && !ecrs.context.hasComponent!(doir.core.components.ast.Alias)(f.store, c), "a refused application applies nothing");
				f.evaluation.refused = false;
			}
			applied[i] = true;
		}
		assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);
		// A read at each applier's position sees exactly the applications above it (M-Lexical).
		foreach (k; 0 .. appliers + 1) {
			immutable at = k == appliers ? doir.core.positions.end : keyOf(f, entry(f, f.root, targets + k));
			foreach (t; 0 .. targets) {
				uint expected = 0;
				foreach (i; 0 .. (k == appliers ? appliers : k)) if (target[i] == t) expected |= flag[i];
				assert(doir.core.types.flagsAt(f.evaluation, entry(f, f.root, t), at) == expected);
			}
		}
		// Freezing folds each log once (L-Freeze).
		assert(freeze(f.evaluation, f.root));
		foreach (t; 0 .. targets) {
			auto frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(f.store, entry(f, f.root, t));
			assert((frozen is null) == (doir.core.types.flagsAt(f.evaluation, entry(f, f.root, t), doir.core.positions.end) == 0 && !ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(f.store, entry(f, f.root, t))));
			if (frozen !is null) assert(frozen.flags == doir.core.types.flagsAt(f.evaluation, entry(f, f.root, t), doir.core.positions.end));
		}
	}
}

unittest { // reports: contradictory flags annotate the other application, a lower level's type is frozen, and a modifier through an alias modifies its target
	Fixture f;
	setUp(f, "t : type = {}\nview : alias = t\nfirst : T\nsecond : T\nthird : T\nfourth : T\n", "lower : type = {}\n");
	scope(exit) tearDown(f);
	immutable t = entry(f, f.root, 0), view = entry(f, f.root, 1), first = entry(f, f.root, 2), second = entry(f, f.root, 3), third = entry(f, f.root, 4), fourth = entry(f, f.root, 5);
	ecrs.context.addComponent!(doir.core.components.ast.Alias)(f.store, view).target = t;
	assert(apply(f.evaluation, first, view, doir.core.components.ast.Flags.AlwaysComptime));
	assert(doir.core.types.flagsAt(f.evaluation, t, doir.core.positions.end) == doir.core.components.ast.Flags.AlwaysComptime, "a modifier through an alias modifies its target (M-Alias)");
	assert(!apply(f.evaluation, second, t, doir.core.components.ast.Flags.NeverComptime));
	auto contradiction = f.evaluation.diagnostics[0];
	assert(fp.string.slice(contradiction.message) == "M-Flag: this would make `t` carry two flags that contradict each other" && fp.string.slice(contradiction.hint) == contradictionHint);
	assert(contradiction.subject == second && contradiction.annotations[0].target == t && contradiction.annotations[1].target == first);
	assert(!apply(f.evaluation, third, t, doir.core.components.ast.Flags.SharedBody), "AlwaysComptime and SharedBody contradict too");
	assert(apply(f.evaluation, third, t, doir.core.components.ast.Flags.Inline) && !apply(f.evaluation, fourth, t, doir.core.components.ast.Flags.NeverInline));
	immutable lower = entry(f, f.evaluation.levels[1], 0);
	assert(!apply(f.evaluation, fourth, lower, doir.core.components.ast.Flags.Packed));
	auto frozen = f.evaluation.diagnostics[fp.dynarray.length(f.evaluation.diagnostics) - 1];
	assert(fp.string.slice(frozen.message) == "M-Freeze: this modifies `lower`, a type of a lower level, which is frozen before this level runs" && fp.string.slice(frozen.hint) == frozenHint);
	assert(frozen.subject == fourth && frozen.annotations[0].target == lower);
	assert(!ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(f.store, lower));
}

unittest { // the floor's modifiers fold through the bootstrap, and the declaration aliases what it modified (A-Bind)
	static import doir.core.semantics;
	Fixture f;
	setUp(f, "t : type = {}\n_ : type = compiler.never_comptime(t)\n_ : type = compiler.always_inline(t)\n", "type : type = {}\ncompiler : namespace = {\n\tnever_comptime : type\n\talways_inline : type\n\tshare_body_across_values : type\n}\n");
	scope(exit) tearDown(f);
	immutable t = entry(f, f.root, 0);
	assert(doir.core.semantics.evaluate(f.evaluation, entry(f, f.root, 1), null) && doir.core.semantics.evaluate(f.evaluation, entry(f, f.root, 2), null));
	assert(doir.core.types.flagsAt(f.evaluation, t, doir.core.positions.end) == (doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.Inline));
	assert(doir.core.types.flagsAt(f.evaluation, t, keyOf(f, entry(f, f.root, 2))) == doir.core.components.ast.Flags.NeverComptime);
	assert(ecrs.context.getComponent!(doir.core.components.ast.Alias)(f.store, entry(f, f.root, 1)).target == t);
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);
}
