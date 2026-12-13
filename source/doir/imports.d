/// Imports as finished files (`I-Import`): an import is a query keyed by the file and the importing level, whose value is the root of the file evaluated to completion and frozen, as `freezeLevel` freezes a level.
/// The importer reads its entities by entity alone, its effects never enter the importer's logs, and two levels that import one file each get their own copy of its entities (`L-Tower`).
///
/// The level supplies the semantics: its `LevelEvaluator` builds a file's entities through `createEntity` and `produce`, so the copy belongs to the import query, and runs its comptime.
/// Two files that import each other are a cycle (`Q-Cycle`), as is an import whose path depends on the lookup it would answer.
/// Editing an imported file re-runs its import, and early cutoff stops at importers whose reads of it are unchanged.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.components.ast;
/// static import doir.components.levels;
/// static ecrs.registry.EntityId empty(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, ecrs.registry.EntityId level) @nogc nothrow {
/// 	immutable root = doir.query.createEntity(engine, file);
/// 	cast(void) doir.query.produce!(doir.core.components.ast.Block)(engine, root);
/// 	return root;
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable file = ecrs.context.addEntity(store), level = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.components.levels.LevelEvaluator)(store, level).evaluate = &empty;
/// immutable root = doir.query.query!Import(engine, Import.Key([file, level])).root;
/// assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, root));
/// ---
module doir.imports;

static import diagnose;
static import doir.components.levels;
static import doir.components.source;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.diagnostics;
static import doir.core.strings;
static import doir.effects;
static import doir.names;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;

@nogc nothrow:


// --- queries -----------------------------------------------------------------

/// The import of `file` into `level`: its root block, evaluated by the level's `LevelEvaluator` and frozen (`I-Import`, `L-Freeze`), or `ecrs.registry.invalidEntity` if the level has no evaluator or the evaluation failed.
struct Import {
	/// The imported file's input entity and the importing level.
	struct Key {
		mixin ecrs.relation.Relates!("file", "level");
	}
	/// The imported file's root block.
	struct Value {
		mixin ecrs.relation.Relates!"root";
	}

	/// Evaluates and freezes the file.
	///
	/// Params:
	///   engine = Input `engine`.
	///   key = Input `key`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import ecrs.context;
	/// static import doir.query;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// immutable file = ecrs.context.addEntity(store), level = ecrs.context.addEntity(store);
	/// assert(doir.query.query!Import(engine, Import.Key([file, level])).root == ecrs.registry.invalidEntity);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		if (!doir.query.read(engine, key.file) || !doir.query.read(engine, key.level)) return Value([ecrs.registry.invalidEntity]);
		auto evaluator = ecrs.context.findComponent!(doir.components.levels.LevelEvaluator)(*engine.store, key.level);
		if (evaluator is null) {
			cast(void) doir.query.report(engine, key.file, diagnose.Kind.error, "I-Import: the importing level cannot evaluate files", "import the file from a level that declares an evaluator, or give this level one"); // a refusal fails this query
			return Value([ecrs.registry.invalidEntity]);
		}
		immutable root = evaluator.evaluate(engine, key.file, key.level);
		if (root == ecrs.registry.invalidEntity || !doir.effects.freezeLevel(engine, root)) return Value([ecrs.registry.invalidEntity]);
		return Value([root]);
	}
}

/// The exported declaration named `name` that one of `block`'s imports into `level` makes visible, or `ecrs.registry.invalidEntity` if none does (`I-Import`, `I-Export`).
/// A lookup that misses `block`'s own declarations calls it, demanding the block's imports as a forward reference demands a declaration (`R-Order`), so the import is visible on every line.
/// Two imports that make one name visible as different entities are a collision, reported (`WF-Unique`); the first is returned.
/// An import that is a cycle (`Q-Cycle`) makes nothing visible.
///
/// Params:
///   engine = Input `engine`.
///   block = Input `block`.
///   level = Input `level`.
///   name = Input `name`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// immutable block = ecrs.context.addEntity(store), level = ecrs.context.addEntity(store);
/// assert(findImported(engine, block, level, doir.core.strings.StringId(0)) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findImported(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, ecrs.registry.EntityId level, doir.core.strings.StringId name) {
	if (!doir.query.read(engine, block)) return ecrs.registry.invalidEntity;
	auto imports = ecrs.context.findComponent!(doir.components.source.Imports)(*engine.store, block);
	if (imports is null) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId found = ecrs.registry.invalidEntity;
	immutable nameId = fp.dynarray.size(imports.related);
	foreach (i; 0 .. nameId) {
		immutable file = ecrs.context.getComponent!(doir.components.source.Imports)(*engine.store, block).related[i];
		auto root = doir.query.query!Import(engine, Import.Key([file, level]));
		if (root is null || root.root == ecrs.registry.invalidEntity) continue;
		immutable entity = doir.names.entryNamed(engine, root.root, name);
		if (entity == ecrs.registry.invalidEntity || !(doir.effects.flags(engine, entity) & doir.core.components.ast.Flags.Export)) continue;
		if (found == ecrs.registry.invalidEntity) found = entity;
		else if (found != entity) {
			immutable doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([found], "first made visible here")];
			cast(void) doir.query.report(engine, entity, diagnose.Kind.error, "WF-Unique: two imports make the same name visible", "rename or stop exporting one of the two, or drop one of the imports", first[]); // a refusal fails the running queries or sets engine.refused
		}
	}
	return found;
}


version(unittest) {
	static import doir.core.positions;
	static import doir.core.testing;
	static import doir.query;
	static import fp.string;

	private __gshared doir.core.strings.Strings strings;
	private __gshared ecrs.registry.EntityId fileA, fileB, fileC;
	private __gshared uint modifier = doir.core.components.ast.Flags.ReadOnly;
	private __gshared int evaluations, readerRuns;

	// B and C hold `export t : type = {} ; _ : _ = std.pointers.read_only(t)`; C adds an unexported `u`.
	private ecrs.registry.EntityId evaluate(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, ecrs.registry.EntityId level) {
		++evaluations;
		assert(doir.query.read(engine, file), "doir.query.read(engine, file)");
		immutable root = doir.query.createEntity(engine, file);
		auto block = doir.query.produce!(doir.core.components.ast.Block)(engine, root);
		assert(block !is null, "block !is null");
		if (auto imports = ecrs.context.findComponent!(doir.components.source.Imports)(*engine.store, file))
			foreach (other; fp.dynarray.slice(imports.related)) {
				const imported = doir.query.query!Import(engine, Import.Key([other, level]));
				if (imported is null || imported.root == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
			}
		if (file != fileB && file != fileC) return root;

		immutable target = doir.query.createEntity(engine, file);
		doir.query.produce!(doir.core.components.ast.Name)(engine, target).value = doir.core.strings.intern(strings, "t");
		doir.query.produce!(doir.core.components.ast.Parent)(engine, target).parent = root;
		doir.query.produce!(doir.core.components.ast.Flags)(engine, target).flags = doir.core.components.ast.Flags.Export;
		immutable pushed = fp.dynarray.pushBack(block.related, target);
		assert(pushed, "pushed");
		if (file == fileC) {
			immutable usingEntity = doir.query.createEntity(engine, file);
			doir.query.produce!(doir.core.components.ast.Name)(engine, usingEntity).value = doir.core.strings.intern(strings, "u");
			doir.query.produce!(doir.core.components.ast.Parent)(engine, usingEntity).parent = root;
			immutable pushedU = fp.dynarray.pushBack(block.related, usingEntity);
			assert(pushedU, "pushedU");
		}
		immutable pt = doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
		immutable pm = doir.core.positions.between(engine.positions, doir.core.positions.root, pt, doir.core.positions.end);
		assert(doir.effects.applyFlags(engine, target, pm, modifier), "doir.effects.applyFlags(engine, t, pm, modifier)");
		// Inside B, a read on t's own line still sees it unmodified.
		assert(doir.effects.flagsAt(engine, target, pt).get == doir.core.components.ast.Flags.Export, "doir.effects.flagsAt(engine, t, pt).get == doir.core.comp...");
		return root;
	}

	// A declaration of the importing file, on a line above its import, reading `t`'s flags.
	private struct ReadImported {
		struct Key {
			mixin ecrs.relation.Relates!("block", "level");
		}
		alias Value = ulong;
		static ulong compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++readerRuns;
			immutable target = findImported(engine, key.block, key.level, doir.core.strings.intern(strings, "t"));
			return target == ecrs.registry.invalidEntity ? 0 : doir.effects.flags(engine, target);
		}
	}
}

@system unittest { // an imported file arrives finished, once per level, and its edits stop at unchanged importers
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.diagnostics = &manager;
	scope(exit) doir.core.strings.free(strings);

	fileA = doir.core.testing.addEntity(store);
	fileB = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!(doir.components.source.SourceFile)(store, fileA).path = doir.core.strings.intern(strings, "a.doir");
	doir.core.testing.addComponent!(doir.components.source.SourceFile)(store, fileB).path = doir.core.strings.intern(strings, "b.doir");
	immutable level = doir.core.testing.addEntity(store), other = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!(doir.components.levels.LevelEvaluator)(store, level).evaluate = &evaluate;
	doir.core.testing.addComponent!(doir.components.levels.LevelEvaluator)(store, other).evaluate = &evaluate;
	auto rootA = doir.core.builders.createRoot(store);
	immutable pushed = fp.dynarray.pushBack(doir.core.testing.addComponent!(doir.components.source.Imports)(store, rootA.block).related, fileB);
	assert(pushed, "pushed");
	immutable ecrs.registry.EntityId[5] inputs = [fileA, fileB, level, other, rootA.block];
	foreach (entity; inputs) assert(doir.query.markChanged(engine, entity), "doir.query.markChanged(engine, e)");

	// A read of the imported type, whatever line it is on, sees every modifier the imported file applied.
	evaluations = readerRuns = 0;
	assert(*doir.query.query!ReadImported(engine, ReadImported.Key([rootA.block, level])) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "*doir.query.query!ReadImported(engine, ReadImported.Key([...");
	assert(evaluations == 1, "evaluations == 1");
	assert(!ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(store, rootA.block), "!ecrs.context.hasComponent!(doir.core.components.effects....");

	// Another level importing the same file gets its own copy.
	immutable here = doir.query.query!Import(engine, Import.Key([fileB, level])).root;
	immutable there = doir.query.query!Import(engine, Import.Key([fileB, other])).root;
	assert(here != there, "here != there");
	assert(evaluations == 2, "evaluations == 2");

	// Editing the file without changing what it makes re-runs the import, and early cutoff stops at the importer.
	doir.query.beginRevision(engine);
	assert(doir.query.markChanged(engine, fileB), "doir.query.markChanged(engine, fileB)");
	assert(*doir.query.query!ReadImported(engine, ReadImported.Key([rootA.block, level])) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.ReadOnly), "*doir.query.query!ReadImported(engine, ReadImported.Key([...");
	assert(evaluations == 3, "evaluations == 3");
	assert(readerRuns == 1, "readerRuns == 1");
	assert(doir.query.query!Import(engine, Import.Key([fileB, level])).root == here, "doir.query.query!Import(engine, Import.Key([fileB, level]...");

	// An edit that changes the modifier reaches the importer.
	doir.query.beginRevision(engine);
	modifier = doir.core.components.ast.Flags.Packed;
	assert(doir.query.markChanged(engine, fileB), "doir.query.markChanged(engine, fileB)");
	assert(*doir.query.query!ReadImported(engine, ReadImported.Key([rootA.block, level])) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed), "*doir.query.query!ReadImported(engine, ReadImported.Key([...");
	assert(readerRuns == 2, "readerRuns == 2");
	modifier = doir.core.components.ast.Flags.ReadOnly;

	// Two imports that make `t` visible as different entities collide (WF-Unique); the first, B's, still Packed from its last edit, wins.
	assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");
	doir.query.beginRevision(engine);
	fileC = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!(doir.components.source.SourceFile)(store, fileC).path = doir.core.strings.intern(strings, "c.doir");
	auto rootD = doir.core.builders.createRoot(store);
	auto both = &doir.core.testing.addComponent!(doir.components.source.Imports)(store, rootD.block).related;
	assert(fp.dynarray.pushBack(*both, fileB), "fp.dynarray.pushBack(*both, fileB)");
	assert(fp.dynarray.pushBack(*both, fileC), "fp.dynarray.pushBack(*both, fileC)");
	assert(doir.query.markChanged(engine, fileC), "doir.query.markChanged(engine, fileC)");
	assert(doir.query.markChanged(engine, rootD.block), "doir.query.markChanged(engine, rootD.block)");
	assert(*doir.query.query!ReadImported(engine, ReadImported.Key([rootD.block, level])) == (doir.core.components.ast.Flags.Export | doir.core.components.ast.Flags.Packed), "*doir.query.query!ReadImported(engine, ReadImported.Key([...");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	assert(fp.string.slice(manager.diagnostics[0].message) == "WF-Unique: two imports make the same name visible", "fp.string.slice(manager.diagnostics[0].message) == \"WF-Un...");
	assert(fp.string.slice(manager.diagnostics[0].note) == "rename or stop exporting one of the two, or drop one of the imports", "fp.string.slice(manager.diagnostics[0].note) == \"rename o..."); // the evaluated entities have no location
	assert(findImported(engine, rootD.block, level, doir.core.strings.intern(strings, "u")) == ecrs.registry.invalidEntity, "findImported(engine, rootD.block, level, doir.core.string..."); // I-Export

	// A level without an evaluator cannot import, and the failed import makes nothing visible.
	immutable bare = doir.core.testing.addEntity(store);
	assert(doir.query.markChanged(engine, bare), "doir.query.markChanged(engine, bare)");
	assert(*doir.query.query!ReadImported(engine, ReadImported.Key([rootA.block, bare])) == 0, "*doir.query.query!ReadImported(engine, ReadImported.Key([...");
	assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
	assert(fp.string.slice(manager.diagnostics[1].message) == "I-Import: the importing level cannot evaluate files", "fp.string.slice(manager.diagnostics[1].message) == \"I-Imp...");
	assert(fp.string.slice(manager.diagnostics[1].note) == "import the file from a level that declares an evaluator, or give this level one", "fp.string.slice(manager.diagnostics[1].note) == \"import t...");
	diagnose.clear(manager);

	// Two files that import each other are a cycle.
	doir.query.beginRevision(engine);
	immutable bImportsA = fp.dynarray.pushBack(doir.core.testing.addComponent!(doir.components.source.Imports)(store, fileB).related, fileA);
	immutable aImportsB = fp.dynarray.pushBack(doir.core.testing.addComponent!(doir.components.source.Imports)(store, fileA).related, fileB);
	assert(bImportsA, "bImportsA");
	assert(aImportsB, "aImportsB");
	assert(doir.query.markChanged(engine, fileA), "doir.query.markChanged(engine, fileA)");
	assert(doir.query.markChanged(engine, fileB), "doir.query.markChanged(engine, fileB)");
	assert(doir.query.query!Import(engine, Import.Key([fileA, level])).root == ecrs.registry.invalidEntity, "doir.query.query!Import(engine, Import.Key([fileA, level]...");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	enum prefix = "Q-Cycle: a query needs its own answer: Import -> Import -> Import";
	assert(fp.string.slice(manager.diagnostics[0].message) == prefix, "fp.string.slice(manager.diagnostics[0].message) == prefix");
	assert(fp.string.slice(manager.diagnostics[0].note) == doir.query.cycleHint, "fp.string.slice(manager.diagnostics[0].note) == doir.quer...");
}
