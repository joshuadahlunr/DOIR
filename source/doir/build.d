/// A build (`roadmap.md` Phases 6 and 7): the builtin block, the backends file, `standard.doir` and the file the build is for, read into one store, their tower read from them before anything is evaluated (`L-Scan`, `doir.tower`), and the levels evaluated once each, the lowest first (`L-Stage`), by DOIRcore under the full profile (`P-Full`).
/// The output builtins fold through `doir.emission` and the tower's through `doir.tower`, and the files the build asks for are written only once it succeeds (`O-Artifact`).
/// A build with no target gets the default backend, Mizu with the freestanding operating system and Mizu's portable binary (`T-Value`), but no backend lowers anything until descent is built, so its artifacts are the sections comptime emitted.
/// Each declaration is evaluated as its `doir.semantics.Evaluate` query, on a query engine over the build's store, so `typeOf` is the memoized `type_of`; `artifactsOf` is `emit_object`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "n : compiler.byte_pointer = \"a\"\n"));
/// assert(evaluate(build) == Outcome.built);
/// assert(artifactsOf(build).length == 0);
/// ---
module doir.build;

static import bc.threadpool;
static import diagnose;
static import doir.components.lowering;
static import doir.components.query;
static import doir.components.source;
static import doir.comptime;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.locations;
static import doir.core.modules;
static import doir.core.paste;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.strings;
static import doir.core.types;
static import doir.emission;
static import doir.emit;
static import doir.lowering;
static import doir.module_cache;
static import doir.query;
static import doir.semantics;
static import doir.source;
static import doir.tower;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import std.typecons;

version(unittest) {
	static import fp.io.directory;
	static import fp.testing;
}

@nogc nothrow:

/// The builtin block every build has, `reference/compiler.doir`, built into the executable.
enum builtinText = import("compiler.doir");

/// The path the builtin block's diagnostics name.
enum builtinFile = "reference/compiler.doir";

/// The rule tags whose every case a build decides, for `tests/conformance.py --profile full`; a reject case for any other tag that it passes is pending.
static immutable string[24] decidedTags = ["O-Section", "O-Bits", "O-Fixup", "O-Reloc", "O-Artifact", "O-Format", "L-Scan", "L-Lower", "L-Tower", "L-Sema", "L-Bind", "L-Mono", "T-Value", "OS-Target", "T-Sig", "T-Optional", "IL-Steps", "I-Import", "I-Export", "I-ExportPath", "I-ExportNS", "R-Merge", "M-Freeze", "Q-Cycle"];

/// The default backend a build with no target gets (`T-Value`): Mizu with the freestanding operating system and Mizu's portable binary, as `reference/backends.doir` pairs them, read as if it were `reference/default_backend.doir`.
enum defaultBackendText = "// The default backend (T-Value): Mizu, freestanding, writing Mizu's portable binary.\n"
	~ "machine_path : compiler.byte_pointer = \"../machines/mizu.doir\"\n_ : compiler.pointer_sized = compiler.paste_file(machine_path)\n"
	~ "os_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
	~ "format_path : compiler.byte_pointer = \"../formats/format.mizu.doir\"\noutput_path : compiler.byte_pointer = \"program.mizu\"\n"
	~ "table_hash : alias = instructions.table_hash\nformat_version : alias = instructions.format_version\n_ : compiler.pointer_sized = compiler.paste_file(format_path)\n";

/// Where a build finds the files every build has beside the builtin block: `standard.doir` and `reference/`, plus optional `--module-root` cache settings.
struct Prelude {
	const(char)[] directory; /// The directory holding them, empty for the working directory, borrowed.
	const(char)[] moduleRoot; /// Optional `--module-root` directory for mirrored `.bin.doir` caches (empty = disabled, zero disk writes), borrowed.
	const(char)[] projectRoot; /// Optional base directory for computing relative mirrored cache paths, borrowed.
}

/// What the file a build is opened for is in it (`L-Tower`).
enum Role : ubyte {
	program, /// The program, whose root runs (`L-Entry`).
	library, /// A library between `std` and the program.
	backends, /// The build's backends file, in place of `reference/backends.doir`.
}

/// The hint of the warning a pending build gets.
enum pendingHint = "the full compiler runs this once the roadmap.md phase named above is built";

/// How a build went.
enum Outcome : ubyte {
	built, /// Every declaration evaluated; its artifacts may be written.
	failed, /// It has an error, in `Build.semantics.evaluation.diagnostics` or as a syntax error.
	pending, /// It needs what this phase does not do yet, said by the evaluation's `pendingAt` and `pendingReason`.
	refused, /// An allocation was refused, so some answer may be missing.
}

/// One build's store, query engine and evaluation; it holds pointers into itself, so it must not move between `open` and `free`.
struct Build {
	ecrs.context.Context store; /// Holds every file's entities when `owned` is true; owned.
	doir.core.strings.Strings strings; /// Their interned names when `owned` is true; owned.
	doir.query.QueryEngine engine; /// The queries over the store, and the order keys of its positions, when `owned` is true; owned.
	doir.query.QueryEngine* activeEngine; /// The engine queries run on, either `&engine` or a borrowed engine.
	doir.core.strings.Strings* activeStrings; /// The string table queries read, either `&strings` or borrowed.
	doir.semantics.Semantics semantics; /// The core's evaluation under the full profile, which the engine's `Evaluate` queries run; owned.
	doir.emission.Emission emission; /// What their comptime emitted; owned.
	doir.tower.Tower tower; /// Their tower; owned.
	doir.emit.EmitState emit; /// Per-function query-owned lowering, regalloc, and emission state; owned.
	doir.lowering.Lowering lowering; /// Legacy lowering state kept for comptime runs until Slice 6; owned.
	doir.lowering.Lowering* active; /// The lowering the builtins work on, a comptime run's while one compiles, or null for `lowering`.
	doir.comptime.Host comptime; /// Runs the comptime calls the core cannot fold on Mizu (`roadmap.md` Phase 7d); set its `timeout` after `open`.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) committedFiles; /// `SourceFile` entities committed through `doir.source` for this build; owned.
	doir.module_cache.ModuleCache moduleCache; /// Optional on-disk `.bin.doir` cache when `Prelude.moduleRoot` is non-empty; owned.
	doir.module_cache.CacheBridge cacheBridge; /// Bridges `Evaluation.importHook` to `moduleCache` and `semantics.evaluation`.
	fp.string.String standardPath; /// Path of `std/standard.doir`, kept when caching `std`; owned.
	fp.string.String standardText; /// Primary text of `std/standard.doir`, kept when caching `std`; owned.
	fp.dynarray.DynamicArray!ubyte cachedStdBytes; /// Warm `_std/standard.bin.doir` payload loaded when `standardFromCache` is true; owned.
	bool standardFromCache; /// True when `std` skipped parsing and will splice Tier 1 from `cachedStdBytes`.
	ecrs.registry.EntityId subject = ecrs.registry.invalidEntity; /// The root of the file the build is for.
	ecrs.registry.EntityId topSlot = ecrs.registry.invalidEntity; /// Reserved level-0 slot for `openSharedBase`.
	bool unreadable; /// Whether a file every build has could not be read, which is reported.
	bool owned; /// True when `open` created `store`, `strings` and `engine`.
}

/// What `writeArtifacts` did.
struct Written {
	size_t files; /// How many files it wrote; none are left if it failed.
	size_t failed = fp.pointer.notFound; /// The index of the artifact that could not be written, or `fp.pointer.notFound`.
}


// --- lifecycle ---------------------------------------------------------------

/// Commits `text` as the file at `path`, in the role `role`, and the files every build has beside it through `doir.source` in a store of `build`'s own, pastes what they paste (`I-Paste`), and reads their tower (`L-Scan`).
/// The backends file is `reference/backends.doir`, unless the file is one itself or its first line names another as `backends: <path>`, relative to it.
/// Returns false if an allocation was refused, leaving `build` for `free`; a syntax error, a bad paste, an unreadable file or a malformed tower is kept for `evaluate` to report.
///
/// Params:
///   build = The build, empty; it must not move afterwards.
///   prelude = Where `standard.doir` and `reference/` are.
///   path = The file's path, which diagnostics name and pastes are relative to.
///   text = The file's text, copied.
///   role = What the file is in the build.
///   defines = Declarations given on the command line (`-D`), each one line, pasted at the end of the builtin block, so every level sees them and they name only what it declares.
///   workers = Optional borrowed thread pool for parallel file skimming, or null.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : compiler.pointer_sized = 1\n"));
/// assert(build.subject != ecrs.registry.invalidEntity);
/// ---
bool open(ref Build build, const Prelude prelude, const(char)[] path, const(char)[] text, Role role = Role.program, const(char[])[] defines = null, bc.threadpool.ThreadPool* workers = null) {
	assert(build.semantics.engine is null, "opening a build twice");

	build.store = ecrs.context.create();
	doir.query.initialize(build.engine, build.store);
	build.engine.strings = &build.strings;
	build.engine.workers = workers;
	build.owned = true;
	build.activeEngine = &build.engine;
	build.activeStrings = &build.strings;
	return setupBuild(build, prelude, path, text, ecrs.registry.invalidEntity, role, defines, false);
}

/// Attaches `build` onto an existing `engine` and `strings` whose store already holds `subjectFile` committed through `doir.source`, committing the remaining build files into that same store without re-parsing `subjectFile` (`roadmap.md` Phase 7b).
/// Returns false if an allocation was refused, leaving `build` for `free`.
///
/// Params:
///   build = The build, empty; it must not move afterwards.
///   engine = Borrowed query engine holding `subjectFile`.
///   strings = Borrowed interned string table.
///   prelude = Where `standard.doir` and `reference/` are.
///   subjectFile = Already-committed `SourceFile` entity for the file being built.
///   role = What the file is in the build.
///   defines = Declarations given on the command line (`-D`).
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 1\n") == 0);
/// Build build;
/// scope(exit) free(build);
/// assert(openCommitted(build, engine, strings, Prelude.init, file));
/// assert(evaluate(build) == Outcome.built);
/// ---
bool openCommitted(ref Build build, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const Prelude prelude, ecrs.registry.EntityId subjectFile, Role role = Role.program, const(char[])[] defines = null) {
	assert(build.semantics.engine is null, "opening a build twice");
	assert(subjectFile != ecrs.registry.invalidEntity, "opening a build for no file");

	build.owned = false;
	build.activeEngine = &engine;
	build.activeStrings = &strings;
	const source = ecrs.context.getComponent!(doir.components.source.SourceFile)(*engine.store, subjectFile);
	const path = doir.core.strings.text(strings, source.path);
	const rope = doir.source.textOf(engine, subjectFile);
	auto flat = fp.rope.text(rope, 0, fp.rope.size(rope));
	if (flat.isNull && fp.rope.size(rope) != 0) return false;
	scope(exit) if (!flat.isNull) fp.string.free(flat.get);
	return setupBuild(build, prelude, path, flat.isNull ? null : fp.string.slice(flat.get), subjectFile, role, defines, false);
}

/// Loads the shared base levels (`compiler.doir`, `reference/backends.doir`, `std/standard.doir`) once into `engine` and `strings`, reserving level 0 for open documents evaluated incrementally with `evaluateDocument` (`roadmap.md` Phase 7b, 7e).
/// Returns false on allocation refusal, leaving `build` for `free`.
///
/// Params:
///   build = The build, empty; it must not move afterwards.
///   engine = Borrowed query engine.
///   strings = Borrowed interned string table.
///   prelude = Where `standard.doir` and `reference/` are.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// Build base;
/// scope(exit) free(base);
/// assert(openSharedBase(base, engine, strings, Prelude.init));
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// assert(evaluateDocument(base, doir.source.rootOf(engine, file)));
/// ---
bool openSharedBase(ref Build build, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const Prelude prelude) {
	assert(build.semantics.engine is null, "opening a build twice");

	build.owned = false;
	build.activeEngine = &engine;
	build.activeStrings = &strings;
	if (!setupBuild(build, prelude, null, null, ecrs.registry.invalidEntity, Role.library, null, true)) return false;
	if (build.unreadable || build.tower.failed || hasSyntaxErrors(build)) return true;
	auto evaluation = &build.semantics.evaluation;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	auto levels = fp.dynarray.slice(evaluation.levels);
	foreach_reverse (i, root; levels) {
		if (i == 0) continue;
		if (build.standardFromCache && root == standardRoot(build)) {
			if (!loadCachedStandard(build, i)) evaluation.refused = true;
			continue;
		}
		if (doir.core.evaluation.fileOf(*evaluation, root) is null) continue;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(*evaluation, root);
	}
	levels = fp.dynarray.slice(evaluation.levels);
	foreach_reverse (i, root; levels) {
		if (i == 0 || doir.semantics.isFrozen(build.semantics, i)) continue;
		if (!doir.semantics.freezeLevel(build.semantics, i)) evaluation.refused = true;
		if (!build.standardFromCache && root == standardRoot(build) && doir.module_cache.isEnabled(build.moduleCache) && !reportedError(build))
			cast(void) doir.module_cache.saveStandardCache(build.moduleCache, *evaluation, root, fp.string.slice(build.standardPath), fp.string.slice(build.standardText));
	}
	return !evaluation.refused && !engine.refused;
}

/// Evaluates an open document rooted at `root` on top of a build opened with `openSharedBase`, reusing memoized `Evaluate` queries across edits (`roadmap.md` Phase 7b, 7e).
/// Returns false on allocation refusal.
///
/// Params:
///   build = A build opened with `openSharedBase`.
///   root = The open document's root block in `build.activeEngine`.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// Build base;
/// scope(exit) free(base);
/// assert(openSharedBase(base, engine, strings, Prelude.init));
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// assert(evaluateDocument(base, doir.source.rootOf(engine, file)));
/// ---
bool evaluateDocument(ref Build build, ecrs.registry.EntityId root) {
	assert(build.activeEngine !is null, "evaluating a document on an unopened build");
	assert(build.topSlot != ecrs.registry.invalidEntity, "evaluating a document on a build without a shared base");
	assert(root != ecrs.registry.invalidEntity, "evaluating no document");

	auto evaluation = &build.semantics.evaluation;
	if (build.unreadable || build.tower.failed) return true;
	auto engine = build.activeEngine;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	evaluation.levels[0] = root;
	evaluation.program = root;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(*evaluation, root);
	return !evaluation.refused && !engine.refused;
}

/// Frees what `build` owns.
///
/// Params:
///   build = The build.
/// Examples:
/// ---
/// Build build;
/// free(build);
/// assert(build.semantics.evaluation.files.isNull);
/// ---
void free(ref Build build) {
	doir.tower.free(build.tower);
	doir.emit.free(build.emit);
	doir.lowering.free(build.lowering);
	doir.emission.free(build.emission);
	doir.semantics.free(build.semantics);
	doir.module_cache.free(build.moduleCache);
	fp.string.free(build.standardPath);
	fp.string.free(build.standardText);
	fp.dynarray.free(build.cachedStdBytes);
	fp.dynarray.free(build.committedFiles);
	if (build.owned) {
		if (build.engine.store !is null) doir.query.free(build.engine);
		doir.core.strings.free(build.strings);
		ecrs.context.free(build.store);
	}
	build.activeEngine = null;
	build.activeStrings = null;
	build.owned = false;
}

// --- building ----------------------------------------------------------------

/// Evaluates each file's level once, the lowest first (`L-Stage`), each in lexical order (`C-Order`), the file the build is for last, and checks that every section ends at a byte boundary (`O-Fixup`).
/// The other files go first, and what they leave pending is not the build's: the file it is for reads only what it reaches of them, as a program reaches only part of `std`.
///
/// Params:
///   build = An opened build.
///
/// Returns: How it went; its diagnostics are in `build.semantics.evaluation.diagnostics`.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : std.u8 = 1\n"));
/// assert(evaluate(build) == Outcome.built);
/// ---
Outcome evaluate(ref Build build) {
	assert(build.subject != ecrs.registry.invalidEntity, "evaluating a build that is not open");

	auto engine = build.activeEngine;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	auto evaluation = &build.semantics.evaluation;
	if (evaluation.refused) return Outcome.refused;
	if (build.unreadable || build.tower.failed || hasSyntaxErrors(build)) return Outcome.failed;
	auto levels = fp.dynarray.slice(evaluation.levels);
	immutable subject = doir.core.evaluation.levelOf(*evaluation, build.subject);
	assert(subject != fp.pointer.notFound, "the file the build is for is a level");
	// The other levels first, the lowest first; what they leave pending is not this build's, which demands what it reads of them as it goes.
	foreach_reverse (i, root; levels) {
		if (i == subject) continue;
		if (build.standardFromCache && root == standardRoot(build)) {
			if (!loadCachedStandard(build, i)) evaluation.refused = true;
			continue;
		}
		if (doir.core.evaluation.fileOf(*evaluation, root) is null) continue; // a namespace level is evaluated with its file
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(*evaluation, root); // `refused` says if it failed
	}
	levels = fp.dynarray.slice(evaluation.levels);
	foreach_reverse (i, root; levels) {
		if (i == subject || doir.semantics.isFrozen(build.semantics, i)) continue;
		if (!doir.semantics.freezeLevel(build.semantics, i)) evaluation.refused = true;
		if (!build.standardFromCache && root == standardRoot(build) && doir.module_cache.isEnabled(build.moduleCache) && !reportedError(build))
			cast(void) doir.module_cache.saveStandardCache(build.moduleCache, *evaluation, root, fp.string.slice(build.standardPath), fp.string.slice(build.standardText));
	}
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	evaluation.sensitivitySite = ecrs.registry.invalidEntity;
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, true))(*evaluation, build.subject); // `refused` says if it failed
	checkFormatImports(build);
	immutable lowers = evaluation.program != ecrs.registry.invalidEntity && fp.dynarray.size(build.tower.levels) > build.tower.host;
	if (lowers && !evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build))
		if (doir.query.query!LowerProgram(*engine, LowerProgram.Key([build.subject, build.tower.levels[build.tower.host].root])) is null) evaluation.refused = true;
	if (!gatherDiagnostics(build)) evaluation.refused = true;
	cast(void) doir.emission.finishContributions(*evaluation, build.emission); // what it finds is reported
	if (evaluation.refused || engine.refused) return Outcome.refused;
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return Outcome.failed;
	return evaluation.pendingAt == ecrs.registry.invalidEntity ? Outcome.built : Outcome.pending;
}

/// The program's lowering onto the host target, as the query that owns what it retires (`L-Lower`, `L-Erase`): it runs the passes of the host's edge onto builtin (`doir.lowering.lower`), then retires each of the program's declarations for the target.
/// Afterwards no query of a level beneath the program may have read one, which it checks on the engine's dependency graph.
/// A build runs it once, after every level is evaluated; what lowering emits is not yet owned by queries (`roadmap.md` Phase 9), so it must not run twice.
struct LowerProgram {
	alias Key = ecrs.relation.Relation!2; /// The program's root, and the host target backend's root, which names the target.
	alias Value = doir.lowering.Lowered; /// How it went.

	/// Lowers and retires.
	///
	/// Params:
	///   engine = The build's engine.
	///   key = The program and the target.
	///
	/// Returns: How lowering went.
	/// Examples:
	/// ---
	/// Build build;
	/// scope(exit) free(build);
	/// assert(open(build, Prelude.init, "a.doir", "x : std.u8 = 1\n"));
	/// assert(evaluate(build) == Outcome.built);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
		auto build = cast(Build*) evaluation.builtinContext;
		// An implicit edge, as the default backend's, has no list, so it runs every pass lowering provides, in order.
		const edge = hostEdge(*build);
		const passes = edge is null ? "sequential(inline_functions, assign_registers, materialize_immediates, materialize_labels, lower_functions)" : passesOf(*build, *edge);
		immutable site = edge is null ? key.related[1] : edge.site;
		immutable lowered = doir.emit.emitProgram(engine, build.emit, build.emission, key.related[0], key.related[1], 0, passes, site);
		if (lowered != doir.lowering.Lowered.done || build.emit.runtimeLines == 0) return lowered;
		if (!retireAll(engine, key.related[0], key.related[1])) return doir.lowering.Lowered.failed;
		return readBarrier(*build, key.related[0]) ? lowered : doir.lowering.Lowered.failed;
	}
}

/// `type_of`: the type `declaration` is declared with, through its aliases, evaluating it first if it has not been (`R-Order`), as the build's `doir.semantics.Evaluate` query.
/// Returns `ecrs.registry.invalidEntity` if it has none, or cannot be evaluated, which is reported.
///
/// Params:
///   build = An opened build.
///   declaration = A declaration of the build.
///
/// Returns: Its type's entity, or `ecrs.registry.invalidEntity`.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.components.ast;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : compiler.byte = 1\n"));
/// immutable declaration = ecrs.context.getComponent!(doir.core.components.ast.Block)(build.store, build.subject).related[0];
/// assert(typeOf(build, declaration) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId typeOf(ref Build build, ecrs.registry.EntityId declaration) {
	return doir.semantics.typeOf(*build.activeEngine, declaration);
}

/// `emit_object` of the default target, which lowers nothing in this phase: the files the build's comptime asked for, each a section and a path (`O-Artifact`).
///
/// Params:
///   build = A build.
///
/// Returns: Its artifacts, in the order they were asked for.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(artifactsOf(build).length == 0);
/// ---
const(doir.emission.Artifact)[] artifactsOf(ref const Build build) {
	return fp.dynarray.slice(build.emission.artifacts);
}

/// Writes each artifact of a built build to its path under `directory`, a zero-filled section as its size in zeros.
/// If one cannot be written, the files already written are removed, so a failed build leaves none behind (`O-Artifact`).
///
/// Params:
///   build = A build `evaluate` found `Outcome.built`.
///   directory = The output directory, which must exist.
///
/// Returns: How many files it wrote, and which artifact failed, if one did.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "n : compiler.byte_pointer = \"a\"\n"));
/// assert(evaluate(build) == Outcome.built);
/// assert(writeArtifacts(build, "bin").files == 0);
/// ---
Written writeArtifacts(ref const Build build, const(char)[] directory) {
	assert(doir.emission.validateInvariants(build.emission), "writing an inconsistent emission");

	Written written;
	auto artifacts = artifactsOf(build);
	foreach (i, ref artifact; artifacts) {
		if (writeArtifact(build, directory, artifact)) {
			++written.files;
			continue;
		}
		foreach (ref earlier; artifacts[0 .. i]) cast(void) removeArtifact(directory, earlier); // best effort; the write already failed
		written.files = 0;
		written.failed = i;
		break;
	}

	assert(written.failed == fp.pointer.notFound || written.files == 0, "a failed write leaves no file");
	return written;
}

/// Removes each file `writeArtifacts` wrote for `build` under `directory`, as when a later build of the same run fails to write.
/// Returns false if one could not be removed; the others are still removed.
///
/// Params:
///   build = A build whose artifacts were written.
///   directory = The output directory they were written under.
///
/// Returns: True if every file was removed.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(removeArtifacts(build, "bin"));
/// ---
bool removeArtifacts(ref const Build build, const(char)[] directory) {
	bool removed = true;
	foreach (ref artifact; artifactsOf(build)) removed &= removeArtifact(directory, artifact);
	return removed;
}

/// Reports every path two builds of one run both write (`O-Artifact`), at the second build's call, annotating the first's, since one run writes each file once.
/// Returns true if no two builds share a path; false if two do, reported, or if a report was refused.
///
/// Params:
///   builds = The run's builds, each evaluated.
///   manager = Where the reports go.
///
/// Returns: True if every path is written once.
/// Examples:
/// ---
/// static import diagnose;
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(reportSharedPaths(null, manager));
/// ---
bool reportSharedPaths(const(Build*)[] builds, ref diagnose.Manager manager) {
	bool unique = true;
	foreach (later, build; builds)
		foreach (ref artifact; artifactsOf(*build))
			foreach (earlier; builds[0 .. later])
				foreach (ref first; artifactsOf(*earlier)) {
					if (fp.string.slice(first.path) != fp.string.slice(artifact.path)) continue;
					unique = false;
					if (!reportShared(*build, artifact, *earlier, first, manager)) return false;
				}
	return unique;
}

/// Adds every diagnostic of `build`'s evaluation to `manager`, each located in its file with its hint as an annotation, and registers the build's files as sources.
/// A build left pending gets a warning at what it waits for, since nothing is written for it.
/// Returns false if an allocation was refused; the diagnostics added before it stay.
///
/// Params:
///   build = A build.
///   manager = The libdiagnose manager; it borrows the build's texts, so it must be printed before `build` is freed.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import diagnose;
/// static import fp.dynarray;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : compiler.byte = 1\n"));
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(report(build, manager));
/// assert(fp.dynarray.size(manager.diagnostics) == 0);
/// ---
bool report(ref const Build build, ref diagnose.Manager manager) {
	foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files))
		if (!diagnose.addSource(manager, fp.string.slice(file.path), fp.string.slice(file.text))) return false;
	foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files))
		if (fp.string.slice(file.path) == definesFile && !reportSyntaxErrors(build, file, manager)) return false;
	foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics))
		if (!reportOne(build, manager, diagnostic)) return false;
	if (build.semantics.evaluation.pendingAt == ecrs.registry.invalidEntity) return true;
	auto message = fp.string.joined("this build is not run, so it writes nothing: ", build.semantics.evaluation.pendingReason);
	if (message.isNull) return false;
	scope(exit) fp.string.free(message.get);
	auto waiting = doir.core.diagnostics.create(build.semantics.evaluation.pendingAt, diagnose.Kind.warning, fp.string.slice(message.get), pendingHint);
	if (waiting.isNull) return false;
	scope(exit) doir.core.diagnostics.free(waiting.get);
	return reportOne(build, manager, waiting.get);
}

/// Where `entity` is: its file's path and text, and its location in them; null if it has no text.
///
/// Params:
///   build = A build.
///   entity = An entity of its store.
///
/// Returns: Its location, or an empty `Nullable`.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : compiler.byte = 1\n"));
/// assert(locate(build, build.subject).get.lineColumn.start.line == 1);
/// ---
std.typecons.Nullable!(diagnose.Location) locate(ref const Build build, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity || build.activeEngine is null) return typeof(return).init;
	auto store = build.activeEngine.store;
	auto found = doir.core.locations.rootRange(*store, entity);
	if (found.isNull) return typeof(return).init;
	auto file = doir.core.evaluation.fileOf(build.semantics.evaluation, found.get.root);
	if (file is null) return typeof(return).init;
	return doir.core.locations.locationOf(*store, entity, fp.string.slice(file.path), fp.string.slice(file.text));
}


// --- helpers -----------------------------------------------------------------

// One file queued for a build's batch commit through `doir.source.commitFiles`.
private struct PendingFile {
	fp.string.String ownedPath;
	fp.string.String ownedText;
	const(char)[] path;
	const(char)[] text;
	bool ownPath;
	bool ownText;
}

private void freePending(PendingFile[] pending) {
	foreach (ref item; pending) {
		if (item.ownPath) fp.string.free(item.ownedPath);
		if (item.ownText) fp.string.free(item.ownedText);
	}
}

// Reads `path` (which it takes over) and appends it to `pending`; returns its slot, `notFound` if unreadable (reported), or null on refusal.
private std.typecons.Nullable!size_t queueReadFile(ref Build build, ref PendingFile[4] pending, ref size_t count, ref fp.string.String path) {
	auto read = build.semantics.evaluation.readFile(fp.string.slice(path));
	if (read.isNull) {
		build.unreadable = true;
		auto message = fp.string.joined("cannot read `", fp.string.slice(path), "`, which every build reads beside the file it is for");
		fp.string.free(path);
		if (message.isNull) return typeof(return).init;
		scope(exit) fp.string.free(message.get);
		return doir.core.evaluation.report(build.semantics.evaluation, ecrs.registry.invalidEntity, diagnose.Kind.error, fp.string.slice(message.get), "run doir from its checkout, or check that standard.doir and reference/ are beside the directory holding bin/doir")
			? typeof(return)(fp.pointer.notFound) : typeof(return).init;
	}
	immutable slot = count++;
	pending[slot].ownedPath = path;
	pending[slot].ownedText = read.get;
	read.nullify();
	pending[slot].path = fp.string.slice(pending[slot].ownedPath);
	pending[slot].text = fp.string.slice(pending[slot].ownedText);
	pending[slot].ownPath = true;
	pending[slot].ownText = true;
	path = fp.string.String.init;
	return typeof(return)(slot);
}

// Commits `pending` through `doir.source.commitFiles`, registers each file with `evaluation`, and pastes its `paste_file` calls; false on refusal.
private bool commitPending(ref Build build, PendingFile[] pending, ecrs.registry.EntityId[] roots) {
	auto engine = build.activeEngine;
	auto strings = build.activeStrings;
	doir.source.FileCommit[4] commits;
	foreach (i, ref item; pending) {
		immutable file = doir.source.addFile(*engine, *strings, item.path);
		if (file == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(build.committedFiles, file)) return false;
		commits[i] = doir.source.FileCommit(file, item.text);
	}
	if (doir.source.commitFiles(*engine, *strings, commits[0 .. pending.length]) == fp.pointer.allocationRefused) return false;
	foreach (i, ref item; pending) {
		roots[i] = doir.source.rootOf(*engine, commits[i].file);
		fp.string.String owned;
		if (item.ownText) {
			owned = item.ownedText;
			item.ownedText = fp.string.String.init;
			item.ownText = false;
		} else {
			auto cloned = fp.string.clone(item.text);
			if (cloned.isNull && item.text.length != 0) return false;
			owned = cloned.isNull ? fp.string.String.init : cloned.get;
			cloned.nullify();
		}
		if (!doir.core.evaluation.addFile(build.semantics.evaluation, roots[i], item.path, owned)) {
			fp.string.free(owned);
			return false;
		}
	}
	foreach (root; roots[0 .. pending.length])
		if (!doir.core.paste.pasteFiles(build.semantics.evaluation, root)) return false;
	return true;
}

// Attaches semantic/emission/comptime hooks and optional module cache to `build`; false on refusal.
private bool configureBuildHooks(ref Build build, const Prelude prelude, size_t programBytes) {
	auto engine = build.activeEngine;
	if (!doir.semantics.attach(build.semantics, *engine, null)) return false;
	build.semantics.emitContext = &build.emit;
	build.emit.emission = &build.emission;
	build.emit.comptime = &build.comptime;
	build.semantics.evaluation.builtinHook = &foldBuiltin;
	build.semantics.evaluation.builtinContext = &build;
	build.semantics.evaluation.comptimeHook = &runComptime;
	build.comptime.programBytes = programBytes;
	if (prelude.moduleRoot.length > 0) {
		if (!doir.module_cache.configure(build.moduleCache, prelude.moduleRoot, prelude.projectRoot)) return false;
		build.cacheBridge = doir.module_cache.CacheBridge(&build.moduleCache, &build.semantics.evaluation);
		doir.module_cache.attachBridge(build.cacheBridge);
	}
	return true;
}

private enum standardStubText = "std : namespace = {\n\texport level : compiler.level = compiler.levels.this_file()\n}\n";

private enum StandardLoad : ubyte { failed, queued, deferred }

// Resolves `standard.doir` either from warm `_std/standard.bin.doir` cache (seeding a 3-line `std.level` stub for tower scanning) or by committing `stdOwnedText`; false on refusal.
private bool resolveDeferredStandard(ref Build build, ref fp.string.String stdOwnedText, ref ecrs.registry.EntityId standardRoot) {
	if (doir.module_cache.checkStandardCache(build.moduleCache, fp.string.slice(build.standardPath), fp.string.slice(stdOwnedText), build.semantics.evaluation.readFile, build.cachedStdBytes)) {
		PendingFile[1] stdStub = [PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(build.standardPath), standardStubText)];
		ecrs.registry.EntityId[1] stubRoots;
		if (!commitPending(build, stdStub[], stubRoots[])) return false;
		standardRoot = stubRoots[0];
		build.standardFromCache = true;
		return true;
	}
	build.standardText = stdOwnedText;
	stdOwnedText = fp.string.String.init;
	PendingFile[1] stdPending = [PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(build.standardPath), fp.string.slice(build.standardText))];
	ecrs.registry.EntityId[1] stdRoots;
	if (!commitPending(build, stdPending[], stdRoots[])) return false;
	standardRoot = stdRoots[0];
	return true;
}

// Queues `std/standard.doir`, deferring parse when the module cache can probe `_std/standard.bin.doir`.
private StandardLoad queueOrDeferStandard(ref Build build, const Prelude prelude, ref PendingFile[4] pending, ref size_t pendingCount, ref size_t standardSlot, ref fp.string.String stdOwnedText) {
	auto standard = fp.string.joined(prelude.directory, "std/standard.doir").get(fp.string.String.init);
	if (standard.isNull) return StandardLoad.failed;
	if (doir.module_cache.isEnabled(build.moduleCache)) {
		const readStd = build.semantics.evaluation.readFile(fp.string.slice(standard));
		if (!readStd.isNull) {
			stdOwnedText = cast(fp.string.String) readStd.get;
			build.standardPath = standard;
			return StandardLoad.deferred;
		}
	}
	immutable queuedStandard = queueReadFile(build, pending, pendingCount, standard);
	if (queuedStandard.isNull) return StandardLoad.failed;
	standardSlot = queuedStandard.get;
	return StandardLoad.queued;
}

// Attaches an already-committed subject file to `build.semantics.evaluation` and runs its pastes; false on refusal.
private bool attachCommittedSubject(ref Build build, ecrs.registry.EntityId subjectFile, const(char)[] path, const(char)[] text) {
	build.subject = doir.source.rootOf(*build.activeEngine, subjectFile);
	auto ownedSubject = fp.string.clone(text);
	if ((ownedSubject.isNull && text.length != 0) || !fp.dynarray.pushBack(build.committedFiles, subjectFile)
		|| !doir.core.evaluation.addFile(build.semantics.evaluation, build.subject, path, ownedSubject.isNull ? fp.string.String.init : ownedSubject.get)) {
		if (!ownedSubject.isNull) fp.string.free(ownedSubject.get);
		return false;
	}
	return doir.core.paste.pasteFiles(build.semantics.evaluation, build.subject);
}

// Shared setup for `open`, `openCommitted`, and `openSharedBase`; false on refusal.
private bool setupBuild(ref Build build, const Prelude prelude, const(char)[] path, const(char)[] text, ecrs.registry.EntityId subjectFile, Role role, const(char[])[] defines, bool sharedBase) {
	if (!configureBuildHooks(build, prelude, text.length)) return false;

	PendingFile[4] pending;
	size_t pendingCount = 0;
	scope(exit) freePending(pending[0 .. pendingCount]);
	pending[pendingCount++] = PendingFile(fp.string.String.init, fp.string.String.init, builtinFile, builtinText);
	size_t subjectSlot = fp.pointer.notFound, backendsSlot = fp.pointer.notFound, standardSlot = fp.pointer.notFound;
	if (!sharedBase && subjectFile == ecrs.registry.invalidEntity) {
		subjectSlot = pendingCount++;
		pending[subjectSlot] = PendingFile(fp.string.String.init, fp.string.String.init, path, text);
	}
	if (sharedBase || role != Role.backends) {
		auto backends = sharedBase ? fp.string.joined(prelude.directory, "reference/backends.doir").get(fp.string.String.init) : backendsPath(prelude, path, text);
		if (backends.isNull) return false;
		immutable queued = queueReadFile(build, pending, pendingCount, backends);
		if (queued.isNull) return false;
		backendsSlot = queued.get;
	}
	fp.string.String stdOwnedText;
	scope(exit) fp.string.free(stdOwnedText);
	immutable standardLoad = queueOrDeferStandard(build, prelude, pending, pendingCount, standardSlot, stdOwnedText);
	if (standardLoad == StandardLoad.failed) return false;

	ecrs.registry.EntityId[4] roots;
	if (!commitPending(build, pending[0 .. pendingCount], roots[0 .. pendingCount])) return false;
	immutable builtin = roots[0];
	if (subjectSlot != fp.pointer.notFound) build.subject = roots[subjectSlot];
	else if (subjectFile != ecrs.registry.invalidEntity && !attachCommittedSubject(build, subjectFile, path, text)) return false;
	if (!sharedBase && role == Role.program) build.semantics.evaluation.program = build.subject; // only a program's root runs (L-Entry)
	if (defines.length && !addDefines(build, builtin, defines)) return false;
	if (build.unreadable || hasSyntaxErrors(build)) return true;

	immutable backendsRoot = backendsSlot == fp.pointer.notFound ? ecrs.registry.invalidEntity : roots[backendsSlot];
	immutable fingerprint = computeTargetFingerprint(build, backendsRoot, defines);
	build.moduleCache.targetFingerprint = fingerprint;
	build.semantics.evaluation.targetFingerprint = fingerprint;

	ecrs.registry.EntityId standardRoot = standardSlot == fp.pointer.notFound ? ecrs.registry.invalidEntity : roots[standardSlot];
	if (standardLoad == StandardLoad.deferred && !resolveDeferredStandard(build, stdOwnedText, standardRoot)) return false;
	if (hasSyntaxErrors(build)) return true;

	ecrs.registry.EntityId[3] files;
	size_t fileCount = 0;
	if (!sharedBase) files[fileCount++] = build.subject;
	if (backendsRoot != ecrs.registry.invalidEntity) files[fileCount++] = backendsRoot;
	if (standardRoot != ecrs.registry.invalidEntity) files[fileCount++] = standardRoot;
	return finishSetupTower(build, prelude, builtin, files[0 .. fileCount], standardRoot, sharedBase);
}

// Computes a deterministic target fingerprint from the builtin block, backends files (with pasted machine/OS/format sources), and `-D` defines.
private ulong computeTargetFingerprint(ref const Build build, ecrs.registry.EntityId backendsRoot, const(char[])[] defines) {
	ulong hash = doir.core.modules.hashText(builtinText);
	if (backendsRoot != ecrs.registry.invalidEntity) {
		foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files)) {
			if (file.root == build.subject) continue;
			hash = hashCombine(hash, doir.core.modules.hashText(fp.string.slice(file.path)));
			hash = hashCombine(hash, doir.core.modules.hashText(fp.string.slice(file.text)));
		}
	} else {
		hash = hashCombine(hash, doir.core.modules.hashText(defaultBackendText));
	}
	foreach (defineLine; defines)
		hash = hashCombine(hash, doir.core.modules.hashText(defineLine));
	return hash == 0 ? 1UL : hash;
}

private ulong hashCombine(ulong seed, ulong value) {
	return (seed ^ (value + 0x9e3779b97f4a7c15UL + (seed << 6) + (seed >> 2)));
}

// Splices warm cached `_std/standard.bin.doir` Tier 1 onto `evalLevelIndex` without parsing or evaluating `standard.doir`.
private bool loadCachedStandard(ref Build build, size_t evalLevelIndex) {
	auto evaluation = &build.semantics.evaluation;
	immutable loaded = doir.core.modules.loadModuleInterface(*evaluation, ecrs.registry.invalidEntity, fp.dynarray.slice(build.cachedStdBytes), fp.string.slice(build.standardPath), evalLevelIndex);
	if (loaded == ecrs.registry.invalidEntity) return false;
	evaluation.levels[evalLevelIndex] = loaded;
	if (build.tower.standard < fp.dynarray.size(build.tower.levels))
		build.tower.levels[build.tower.standard].root = loaded;
	if (!doir.semantics.freezeLevel(build.semantics, evalLevelIndex)) return false;
	++build.moduleCache.stdCacheHits;
	return true;
}

// Scans and finishes the tower, adding the default backend if needed, binds its sites, and adds evaluation levels; false on refusal.
private bool finishSetupTower(ref Build build, const Prelude prelude, ecrs.registry.EntityId builtin, const(ecrs.registry.EntityId)[] files, ecrs.registry.EntityId standardRoot, bool sharedBase) {
	if (!doir.tower.readTower(build.tower, build.semantics.evaluation, builtin, files)) return false;
	if (!build.tower.failed && fp.dynarray.size(build.tower.targets) == 0) {
		auto defaultPath = fp.string.joined(prelude.directory, "reference/default_backend.doir");
		if (defaultPath.isNull) return false;
		scope(exit) fp.string.free(defaultPath.get);
		PendingFile[1] fallback = [PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(defaultPath.get), defaultBackendText)];
		ecrs.registry.EntityId[1] root;
		if (!commitPending(build, fallback[], root[]) || !doir.tower.addDefaultBackend(build.tower, root[0])) return false;
	}
	build.tower.standard = standardRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.tower.levelOfRoot(build.tower, standardRoot);
	if (!build.tower.failed && !doir.tower.finishTower(build.tower, build.semantics.evaluation)) return false;
	return build.tower.failed || (doir.tower.bindSites(build.tower, *build.activeEngine.store) && addLevels(build, sharedBase));
}

/// The path a build's `-D` declarations are reported at.
enum definesFile = "command line (-D)";

// Pastes the `-D` declarations, a line each, at the end of the builtin block (I-Paste); false on refusal.
private bool addDefines(ref Build build, ecrs.registry.EntityId builtin, const(char[])[] defines) {
	fp.string.String text;
	scope(exit) fp.string.free(text);
	foreach (line; defines)
		if (!fp.string.concatenate(text, line) || !fp.string.concatenate(text, "\n")) return false;
	return doir.core.paste.appendText(build.semantics.evaluation, builtin, definesFile, fp.string.slice(text)) != ecrs.registry.invalidEntity;
}

// The backends file for the file at `path`: the one its first line names after `backends:`, or `reference/backends.doir`; owned, null on refusal.
private fp.string.String backendsPath(const Prelude prelude, const(char)[] path, const(char)[] text) {
	size_t end = 0;
	while (end < text.length && text[end] != '\n') ++end;
	const first = text[0 .. end];
	immutable at = fp.string.find(first, "backends:");
	fp.string.String joined;
	if (fp.string.startsWith(first, "//") && at != fp.pointer.notFound) {
		const(char)[] named = first[at + "backends:".length .. $];
		while (named.length && (named[0] == ' ' || named[0] == '\t')) named = named[1 .. $];
		while (named.length && (named[$ - 1] == ' ' || named[$ - 1] == '\t' || named[$ - 1] == '\r')) named = named[0 .. $ - 1];
		size_t directory = path.length;
		while (directory > 0 && path[directory - 1] != '/' && path[directory - 1] != '\\') --directory;
		if (fp.string.concatenate(joined, path[0 .. directory]) && fp.string.concatenate(joined, named)) return joined;
	} else if (fp.string.concatenate(joined, prelude.directory) && fp.string.concatenate(joined, "reference/backends.doir")) return joined;
	fp.string.free(joined);
	return fp.string.String.init;
}

// Demands `declaration`'s evaluation; one the build is for that is left pending makes the build pending, at the call that is (C-Order).
private bool demand(ref Build build, ecrs.registry.EntityId declaration, bool counts) {
	const evaluated = doir.query.query!(doir.semantics.Evaluate)(*build.activeEngine, doir.semantics.Evaluate.Key([declaration]));
	if (evaluated is null) return false;
	auto evaluation = &build.semantics.evaluation;
	if (counts && evaluated.outcome == doir.semantics.Outcome.pending && evaluation.pendingAt == ecrs.registry.invalidEntity) {
		evaluation.pendingAt = evaluated.at == ecrs.registry.invalidEntity ? declaration : evaluated.at;
		evaluation.pendingReason = evaluated.reason;
	}
	return evaluated.outcome != doir.semantics.Outcome.failed;
}

// The root of `std`'s level, or invalid if the build has none.
private ecrs.registry.EntityId standardRoot(ref const Build build) {
	if (build.tower.standard >= fp.dynarray.size(build.tower.levels)) return ecrs.registry.invalidEntity;
	return build.tower.levels[build.tower.standard].root;
}

// The host target's edge onto builtin, whose pass list lowering runs; null if it has none written.
private const(doir.tower.Edge)* hostEdge(ref const Build build) {
	foreach (ref edge; fp.dynarray.slice(build.tower.edges))
		if (edge.explicit && edge.from == build.tower.host && edge.to == 0) return &edge;
	return null;
}

// The text of an edge's pass list, a string literal its `passes` declaration is bound to; empty if it is none.
private const(char)[] passesOf(ref Build build, ref const doir.tower.Edge edge) {
	if (edge.passes == ecrs.registry.invalidEntity) return null;
	const value = doir.core.folding.valueOf(build.semantics.evaluation, edge.passes);
	if (value.isNull || value.get.kind != doir.core.components.semantics.ComptimeKind.bytes) return null;
	return doir.core.strings.text(*build.activeStrings, doir.core.strings.StringId(cast(uint) value.get.bits));
}

// Retires every declaration in the program, through its blocks and bodies, for `target` (L-Erase); false on refusal.
private bool retireAll(ref doir.query.QueryEngine engine, ecrs.registry.EntityId program, ecrs.registry.EntityId target) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) pending;
	scope(exit) fp.dynarray.free(pending);
	if (!fp.dynarray.pushBack(pending, program)) return false;
	while (fp.dynarray.size(pending) != 0) {
		immutable block = pending[fp.dynarray.size(pending) - 1];
		cast(void) fp.dynarray.removeLast(pending, 1); // just checked non-empty
		const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, block);
		if (entries is null) continue;
		foreach (entry; fp.dynarray.slice(entries.related))
			if (!doir.components.lowering.retire(engine, entry, target) || !fp.dynarray.pushBack(pending, entry)) return false;
	}
	return true;
}

// The L-Erase read barrier: no query but the program's own read a declaration lowering retired; false if one did, reported.
private bool readBarrier(ref Build build, ecrs.registry.EntityId program) {
	auto store = build.activeEngine.store;
	immutable id = ecrs.registry.componentId!(doir.components.query.Reads)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, id);
	if (storage is null) return true;
	immutable evaluates = ecrs.registry.componentId!(doir.components.query.QueryKey!(doir.semantics.Evaluate))();
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		// Only a declaration's evaluation belongs to a level; the program's own may read it.
		const key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.semantics.Evaluate))(*store, owner);
		if (evaluates == fp.pointer.notFound || key is null || within(build, key.key.related[0], program)) continue;
		foreach (read; fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.Reads)(*store, owner).related)) {
			if (!within(build, read, program) || read == program) continue;
			cast(void) doir.core.evaluation.report(build.semantics.evaluation, key.key.related[0], diagnose.Kind.error, "L-Erase: this declaration, beneath the program, reads one of the program's, which lowering retired", "name only what this level and those beneath it declare (L-Mono)"); // a refusal sets `refused`
			return false;
		}
	}
	return true;
}

// Whether `entity` is `root` or declared inside it.
private bool within(ref const Build build, ecrs.registry.EntityId entity, ecrs.registry.EntityId root) {
	auto store = build.activeEngine.store;
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (at == root) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

// Whether query entity `owner` belongs to this build's semantic evaluation or lowering.
private bool ownsQuery(ref const Build build, ecrs.registry.EntityId owner) {
	auto store = build.activeEngine.store;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.semantics.Evaluate))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.related[0])) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!LowerProgram)(*store, owner))
		return key.key.related[0] == build.subject;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.emit.LowerFunction))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, key.key.target) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.emit.AllocateRegisters))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, key.key.target) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.emit.EmitFunction))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, key.key.target) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.emit.PlaceSections))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, key.key.target) != fp.pointer.notFound;
	return false;
}

// Whether some query reported an error, before `gatherDiagnostics` copies them.
private bool reportedError(ref Build build) {
	foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return true;
	auto store = build.activeEngine.store;
	immutable id = ecrs.registry.componentId!(doir.components.query.QueryDiagnostics)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, id);
	if (storage is null) return false;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity || !ownsQuery(build, owner)) continue;
		foreach (ref diagnostic; fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(*store, owner).items))
			if (diagnostic.kind == diagnose.Kind.error) return true;
	}
	return false;
}

// Copies what every query reported into the build's diagnostics, in the order the queries were first demanded; false on refusal.
private bool gatherDiagnostics(ref Build build) {
	auto store = build.activeEngine.store;
	immutable id = ecrs.registry.componentId!(doir.components.query.QueryDiagnostics)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, id);
	if (storage is null) return true;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity || !ownsQuery(build, owner)) continue;
		foreach (ref diagnostic; fp.dynarray.slice(ecrs.context.getComponent!(doir.components.query.QueryDiagnostics)(*store, owner).items)) {
			doir.core.diagnostics.Related[8] related;
			size_t count = 0;
			foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations))
				if (count < related.length) related[count++] = doir.core.diagnostics.Related([annotation.target], fp.string.slice(annotation.message));
			auto copy = doir.core.diagnostics.create(diagnostic.subject, diagnostic.kind, fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint), related[0 .. count]);
			if (copy.isNull) return false;
			if (fp.dynarray.pushBack(build.semantics.evaluation.diagnostics, copy.get)) continue;
			doir.core.diagnostics.free(copy.get);
			return false;
		}
	}
	return true;
}

private bool hasSyntaxErrors(ref Build build) {
	auto engine = build.activeEngine;
	foreach (file; fp.dynarray.slice(build.committedFiles))
		if (doir.source.syntaxErrorCount(*engine, file) > 0) return true;
	foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files))
		if (ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(*engine.store, file.root)) return true;
	return false;
}

// Adds the tower's levels, highest-ranked first, each seeing those beneath it (R-Unqual, L-Tower).
// A file's root sees what its namespace levels see.
private bool addLevels(ref Build build, bool withTopSlot) {
	auto levels = fp.dynarray.slice(build.tower.levels);
	size_t[doir.core.evaluation.maxTowerLevels] order;
	foreach (i; 0 .. levels.length) order[i] = i;
	foreach (i; 1 .. levels.length)
		for (size_t j = i; j > 0 && levels[order[j - 1]].rank < levels[order[j]].rank; --j) {
			immutable swap = order[j];
			order[j] = order[j - 1];
			order[j - 1] = swap;
		}
	immutable shift = withTopSlot ? 1 : 0;
	if (withTopSlot) {
		build.topSlot = ecrs.context.addEntity(*build.activeEngine.store);
		if (build.topSlot == ecrs.registry.invalidEntity || !doir.core.evaluation.addLevel(build.semantics.evaluation, build.topSlot)) return false;
	}
	size_t[doir.core.evaluation.maxTowerLevels] position;
	foreach (at, index; order[0 .. levels.length]) {
		position[index] = at + shift;
		if (!doir.core.evaluation.addLevel(build.semantics.evaluation, levels[index].root)) return false;
	}
	if (withTopSlot) {
		immutable ulong allBase = levels.length ? (((1UL << (levels.length + 1)) - 1) & ~1UL) : 0;
		if (!doir.core.evaluation.setBelow(build.semantics.evaluation, 0, allBase)) return false;
	}
	foreach (at, index; order[0 .. levels.length]) {
		ulong below = levels[index].below;
		if (levels[index].kind == doir.tower.LevelKind.file)
			foreach (inner, ref level; levels)
				if (level.kind == doir.tower.LevelKind.namespace && fileRootOf(build, level.root) == levels[index].root) below |= level.below;
		ulong mask = 0;
		foreach (j; 0 .. levels.length)
			if ((below & (1UL << j)) && position[j] > at + shift) mask |= 1UL << position[j];
		if (!doir.core.evaluation.setBelow(build.semantics.evaluation, at + shift, mask)) return false;
	}
	return true;
}

private ecrs.registry.EntityId fileRootOf(ref const Build build, ecrs.registry.EntityId entity) {
	auto store = build.activeEngine.store;
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
	}
	return at;
}

private ecrs.registry.EntityId directChildNamed(ref const Build build, ecrs.registry.EntityId parent, const(char)[] wanted) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*build.activeEngine.store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*build.activeEngine.store, entry);
		if (spelled !is null && doir.core.strings.text(*build.activeStrings, spelled.value) == wanted)
			return doir.core.types.through(*build.activeEngine.store, entry);
	}
	return ecrs.registry.invalidEntity;
}

private size_t towerLevelOf(ref const Build build, ecrs.registry.EntityId entity) {
	auto store = build.activeEngine.store;
	const levels = fp.dynarray.slice(build.tower.levels);
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		foreach (i, ref level; levels)
			if (level.root == cursor) return i;
		if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor)) cursor = parent.parent;
		else if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, cursor)) cursor = made.declaration;
		else break;
	}
	return fp.pointer.notFound;
}

// Rejects any target whose format sets `object.dynamic_imports = 0` when a `load_from_library` binding belongs to or lowers onto it (`O-Format`).
private void checkFormatImports(ref Build build) {
	auto store = build.activeEngine.store;
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.ImportedFrom)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, compId);
	if (storage is null) return;
	const levels = fp.dynarray.slice(build.tower.levels);
	foreach (targetIndex, ref level; levels) {
		immutable objectNs = directChildNamed(build, level.root, "object");
		if (objectNs == ecrs.registry.invalidEntity) continue;
		immutable dynamicImports = directChildNamed(build, objectNs, "dynamic_imports");
		if (dynamicImports == ecrs.registry.invalidEntity) continue;
		const flagValue = doir.core.folding.valueOf(build.semantics.evaluation, dynamicImports);
		if (flagValue.isNull || flagValue.get.kind != doir.core.components.semantics.ComptimeKind.integer || flagValue.get.bits != 0) continue;
		foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
			if (owner == ecrs.registry.invalidEntity) continue;
			const imported = ecrs.context.getComponent!(doir.core.components.types.ImportedFrom)(*store, owner);
			immutable ownerLevel = towerLevelOf(build, imported.site);
			if (ownerLevel == fp.pointer.notFound) continue;
			immutable belongs = ownerLevel == targetIndex || (targetIndex < 64 && (levels[ownerLevel].below & (1UL << targetIndex)) != 0);
			if (!belongs) continue;
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([dynamicImports], "format declares `object.dynamic_imports = 0` here")];
			cast(void) doir.core.evaluation.report(build.semantics.evaluation, imported.site, diagnose.Kind.error, "O-Format: this format does not support dynamic library imports (`object.dynamic_imports = 0`)", "pair this target with a format that supports dynamic imports, such as `format.elf.doir`", related[]);
			break;
		}
	}
}

// Folds the bodyless `compiler` builtins the core does not: the tower's (doir.tower) and the floor's assembler names, and passes the output builtins to doir.emission.
private extern(C) doir.core.host.HookResult foldBuiltin(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	assert(evaluation !is null, "folding with no evaluation");
	assert(evaluation.builtinContext !is null, "folding with no build");
	assert(site != ecrs.registry.invalidEntity, "folding for no declaration");
	assert(result !is null, "folding with nowhere for the value");

	auto build = cast(Build*) evaluation.builtinContext;
	char[128] buffer;
	const path = doir.core.profile.builtinPath(*evaluation, prototype, buffer);
	auto given = arguments[0 .. count];
	if (fp.string.startsWith(path, "levels.")) return doir.tower.fold(build.tower, *evaluation, call, path["levels.".length .. $], given, result);
	if (path == "load_library") return doir.core.host.loadLibrary(*evaluation, site, given, *result);
	if (path == "load_from_library") return doir.core.host.loadFromLibrary(*evaluation, site, given, *result);
	if (path == "set_symbol_name") return doir.core.host.setSymbolName(*evaluation, site, given, *result);
	if (path == "paste_file") {
		// The paste ran before evaluation (I-Paste); the call's value says nothing more.
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Pasted)(*evaluation.store, call)) {
			doir.core.evaluation.pending(*evaluation, call, "this paste's path is not a name bound to a string literal, which only a comptime host could fold");
			return doir.core.host.HookResult.pending;
		}
		auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
		*result = doir.core.components.semantics.Comptime([declared is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, declared.type)], 0, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if ((path == "shift_right" && count == 2) || (path == "truncate_to_byte" && count == 1)) {
		// The encoders' two layout operations, on host words (H-Boot).
		ulong value = given[0].bits & 0xFF;
		if (count == 2) value = given[1].bits >= 64 ? 0 : given[0].bits >> given[1].bits;
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (isAssemblerRuntimeBuiltin(path)) {
		if (build.emit.active !is null)
			return doir.emit.foldAssembler(build.emit, *evaluation, call, path, given, *result);
		return doir.lowering.fold(*activeLowering(*build), *evaluation, call, path, given, *result);
	}
	if (fp.string.startsWith(path, "assembler.") && path != "assembler.bit_order")
		return foldRegisterRange(*build, *evaluation, site, path, given, result);
	return doir.emission.foldWith(*evaluation, build.emission, call, prototype, given, result);
}

private bool isAssemblerRuntimeBuiltin(const(char)[] path) {
	return path == "indicate_return" || path == "argument_count" || path == "argument"
		|| path == "assembler.register_for" || path == "assembler.return_register"
		|| path == "assembler.placed_label" || path == "assembler.label_number"
		|| path == "assembler.frame_size" || path == "assembler.callee_saved_count"
		|| path == "assembler.callee_saved_at" || path == "assembler.stack_offset"
		|| path == "assembler.pin_register" || path == "assembler.share_register";
}

private doir.core.host.HookResult foldRegisterRange(ref Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.semantics.Comptime* result) {
	if (fp.string.endsWith(path, "_registers") && given.length == 2) {
		doir.core.regalloc.RegisterRangeKind rangeKind;
		if (parseRegisterRangeKind(path, rangeKind)) {
			immutable levelIdx = towerLevelOf(build, site);
			immutable targetRoot = levelIdx < fp.dynarray.size(build.tower.levels) ? build.tower.levels[levelIdx].root : ecrs.registry.invalidEntity;
			if (!doir.emit.addRegisterRange(build.emit, targetRoot, rangeKind, cast(uint) given[0].bits, cast(uint) given[1].bits)) {
				evaluation.refused = true;
				return doir.core.host.HookResult.failed;
			}
			if (rangeKind == doir.core.regalloc.RegisterRangeKind.callerSaved || rangeKind == doir.core.regalloc.RegisterRangeKind.calleeSaved || rangeKind == doir.core.regalloc.RegisterRangeKind.argument) {
				immutable legacyKind = rangeKind == doir.core.regalloc.RegisterRangeKind.argument ? doir.lowering.ClassKind.argument : rangeKind == doir.core.regalloc.RegisterRangeKind.calleeSaved ? doir.lowering.ClassKind.calleeSaved : doir.lowering.ClassKind.callerSaved;
				if (!fp.dynarray.pushBack(activeLowering(build).classes, doir.lowering.Class([site], given[0].bits, given[1].bits, legacyKind))) {
					evaluation.refused = true;
					return doir.core.host.HookResult.failed;
				}
			}
		}
	}
	*result = given.length ? given[0] : doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private bool parseRegisterRangeKind(const(char)[] path, ref doir.core.regalloc.RegisterRangeKind kind) {
	if (path == "assembler.caller_saved_registers") { kind = doir.core.regalloc.RegisterRangeKind.callerSaved; return true; }
	if (path == "assembler.callee_saved_registers") { kind = doir.core.regalloc.RegisterRangeKind.calleeSaved; return true; }
	if (path == "assembler.argument_registers") { kind = doir.core.regalloc.RegisterRangeKind.argument; return true; }
	if (path == "assembler.scratch_registers") { kind = doir.core.regalloc.RegisterRangeKind.scratch; return true; }
	if (path == "assembler.float_caller_saved_registers") { kind = doir.core.regalloc.RegisterRangeKind.floatCallerSaved; return true; }
	if (path == "assembler.float_callee_saved_registers") { kind = doir.core.regalloc.RegisterRangeKind.floatCalleeSaved; return true; }
	if (path == "assembler.float_argument_registers") { kind = doir.core.regalloc.RegisterRangeKind.floatArgument; return true; }
	if (path == "assembler.float_scratch_registers") { kind = doir.core.regalloc.RegisterRangeKind.floatScratch; return true; }
	return false;
}

// The lowering the builtins work on now.
private doir.lowering.Lowering* activeLowering(ref Build build) {
	return build.active is null ? &build.lowering : build.active;
}

// The evaluation's `comptimeHook`: runs a call the core cannot fold on the target-independent Mizu comptime bridge (`C-Interpret`).
private extern(C) doir.core.host.HookResult runComptime(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	assert(evaluation !is null, "running with no evaluation");
	assert(evaluation.builtinContext !is null, "running with no build");
	assert(result !is null, "running with nowhere for the value");

	auto build = cast(Build*) evaluation.builtinContext;
	return doir.comptime.evaluate(build.comptime, *evaluation, call, prototype, arguments[0 .. count], *result);
}

private bool writeArtifact(ref const Build build, const(char)[] directory, ref const doir.emission.Artifact artifact) {
	auto path = fp.io.joinPath(directory, fp.string.slice(artifact.path));
	if (path.isNull) return false;
	scope(exit) fp.string.free(path.get);
	const section = &build.emission.sections[artifact.section];
	if ((section.flags & doir.emission.SectionFlags.zeroFilled) == 0) return fp.io.writeFile(fp.string.slice(path.get), cast(const(char)[]) doir.emission.contents(*section));
	fp.dynarray.DynamicArray!ubyte zeros; // `ubyte.init` is 0, where `char.init` is 0xFF
	scope(exit) fp.dynarray.free(zeros);
	if (fp.dynarray.resize(zeros, cast(size_t) doir.emission.size(*section)) is null) return false;
	return fp.io.writeFile(fp.string.slice(path.get), cast(const(char)[]) fp.dynarray.slice(zeros));
}

private bool removeArtifact(const(char)[] directory, ref const doir.emission.Artifact artifact) {
	auto path = fp.io.joinPath(directory, fp.string.slice(artifact.path));
	if (path.isNull) return false;
	scope(exit) fp.string.free(path.get);
	return fp.io.removeFile(fp.string.slice(path.get));
}

// Reports the syntax errors of `file`, the -D text, whose parse no commit reports; false on refusal.
private bool reportSyntaxErrors(ref const Build build, ref const doir.core.evaluation.File file, ref diagnose.Manager manager) {
	const errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(*build.activeEngine.store, file.root);
	if (errors is null) return true;
	const text = fp.string.slice(file.text);
	foreach (ref error; fp.dynarray.slice(errors.errors)) {
		diagnose.Diagnostic out_;
		out_.kind = diagnose.Kind.error;
		immutable at = diagnose.lineColumn(text, error.at);
		out_.location = diagnose.Location(diagnose.LineColumnRange(fp.string.slice(file.path), at, at));
		auto message = fp.string.joined("in a -D declaration, ", fp.string.slice(error.message));
		auto hint = fp.string.clone(fp.string.slice(error.hint).length ? fp.string.slice(error.hint) : "give -D one whole declaration, as in -D\"platform_windows : compiler.pointer_sized = 1\"");
		if (!message.isNull) out_.message = message.get;
		if (!hint.isNull) out_.note = hint.get;
		if (!message.isNull && !hint.isNull && diagnose.push(manager, out_) !is null) continue;
		diagnose.free(out_);
		return false;
	}
	return true;
}

// Reports that `artifact` of `build` writes the path `first` of `earlier` already does.
private bool reportShared(ref const Build build, ref const doir.emission.Artifact artifact, ref const Build earlier, ref const doir.emission.Artifact first, ref diagnose.Manager manager) {
	auto message = fp.string.joined("O-Artifact: this run writes `", artifact.path, "` from two builds, and each file is written once");
	if (message.isNull) return false;
	diagnose.Diagnostic out_;
	out_.kind = diagnose.Kind.error;
	out_.code = "O-Artifact";
	out_.message = message.get;
	auto location = locate(build, artifact.site);
	if (!location.isNull) out_.location = location.get;
	bool ok = attach(out_, location, "give one of the files another name", true);
	ok = ok && attach(out_, locate(earlier, first.site), "the path is first written here", false);
	if (ok && diagnose.push(manager, out_) !is null) return true;
	diagnose.free(out_);
	return false;
}

// Adds one core diagnostic to `manager`, its hint annotating its subject, or as the closing note if the subject has no text.
private bool reportOne(ref const Build build, ref diagnose.Manager manager, ref const doir.core.diagnostics.Diagnostic diagnostic) {
	diagnose.Diagnostic out_;
	out_.kind = diagnostic.kind;
	out_.code = doir.core.diagnostics.ruleCode(fp.string.slice(diagnostic.message));
	auto location = locate(build, diagnostic.subject);
	if (!location.isNull) out_.location = location.get;
	auto message = fp.string.clone(fp.string.slice(diagnostic.message));
	bool ok = !message.isNull;
	if (ok) out_.message = message.get;
	if (ok && !diagnostic.hint.isNull) ok = attach(out_, location, fp.string.slice(diagnostic.hint), true);
	foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations)) {
		if (!ok) break;
		auto where = locate(build, annotation.target);
		if (!where.isNull) ok = attach(out_, where, fp.string.slice(annotation.message), false);
	}
	if (ok && diagnose.push(manager, out_) !is null) return true;
	diagnose.free(out_);
	return false;
}

// Adds `text` to `diagnostic` as an annotation at `where`, first if `primary`, or as its note when `where` is null.
private bool attach(ref diagnose.Diagnostic diagnostic, std.typecons.Nullable!(diagnose.Location) where, const(char)[] text, bool primary) {
	auto copied = fp.string.clone(text);
	if (copied.isNull) return text.length == 0;
	if (where.isNull) {
		if (primary) {
			diagnostic.note = copied.get;
			return true;
		}
		fp.string.free(copied.get);
		return true;
	}
	auto annotation = diagnose.Diagnostic.Annotation(where.get, diagnose.Ansi.magenta, copied.get);
	if (primary ? diagnose.pushAnnotationAtStart(diagnostic, annotation) : fp.dynarray.pushBack(diagnostic.annotations, annotation)) return true;
	fp.string.free(copied.get);
	return false;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.components.semantics;
	static import doir.core.lowering;

	private ecrs.registry.EntityId entry(ref Build build, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(build.store, build.subject).related[i];
	}
}

@system unittest { // test_string.doir's shape builds "Hello" into a section and asks for one file, which is written whole; type_of gives each declaration's type (O-Section, O-Artifact)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "hello.doir", "text_name : compiler.byte_pointer = \"text\"\ntext_flags : compiler.pointer_sized = 0\ntext_alignment : compiler.pointer_sized = 1\n"
		~ "text : compiler.section = compiler.sections.make(text_name, text_flags, text_alignment)\nh : compiler.byte_pointer = \"Hello\"\n_ : compiler.byte = compiler.emit_bytes(text, h)\n"
		~ "path : compiler.byte_pointer = \"bin/doir-build-test.bin\"\n_ : compiler.section = compiler.emit_artifact(text, path)\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the build succeeds");
	assert(fp.dynarray.size(build.semantics.evaluation.diagnostics) == 0, "and reports nothing");
	assert(artifactsOf(build).length == 1, "it asks for one file");

	immutable section = typeOf(build, entry(build, 3));
	auto named = ecrs.context.findComponent!(doir.core.components.ast.Name)(build.store, section);
	assert(named !is null, "type_of gives the declared type");
	assert(doir.core.strings.text(build.strings, named.value) == "section", "the section's type is compiler.section");
	immutable written = writeArtifacts(build, ".");
	assert(written.files == 1, "the file is written");
	assert(written.failed == fp.pointer.notFound, "nothing fails");
	auto read = fp.io.readFile("bin/doir-build-test.bin").get;
	scope(exit) fp.string.free(read);
	assert(fp.string.slice(read) == "Hello", "the file holds the section's bytes");
	assert(fp.io.removeFile("bin/doir-build-test.bin"), "the test removes its file");
}

@system unittest { // a file that cannot be written removes those written before it, so a failed write leaves none (O-Artifact)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "two.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 4\na : compiler.pointer_sized = 1\ns : compiler.section = compiler.sections.make(n, f, a)\nk : compiler.pointer_sized = 3\n"
		~ "_ : compiler.pointer_sized = compiler.reserve(s, k)\nfirst : compiler.byte_pointer = \"bin/doir-build-first.bin\"\n_ : compiler.section = compiler.emit_artifact(s, first)\n"
		~ "second : compiler.byte_pointer = \"no-such-directory/second.bin\"\n_ : compiler.section = compiler.emit_artifact(s, second)\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the build succeeds");
	immutable written = writeArtifacts(build, ".");
	assert(written.failed == 1, "the second file cannot be written");
	assert(written.files == 0, "and no file is left");
	assert(fp.io.readFile("bin/doir-build-first.bin").isNull, "the first file is removed");
}

@system unittest { // an error is reported with its hint annotating the call, and its annotations located; a refused allocation is a refusal, never a wrong outcome
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "bad.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 0\na : compiler.pointer_sized = 3\ns : compiler.section = compiler.sections.make(n, f, a)\n"), "the build opens");
	assert(evaluate(build) == Outcome.failed, "an alignment of 3 fails the build");
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	assert(report(build, manager), "the diagnostics are reported");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "one diagnostic");
	auto reported = &manager.diagnostics[0];
	assert(reported.code == "O-Section", "it carries its rule's code");
	assert(reported.location.lineColumn.start.line == 4, "it is at the make");
	assert(fp.dynarray.size(reported.annotations) == 1, "its hint annotates the call");
	assert(fp.string.contains(fp.string.slice(reported.annotations[0].message), "power of two"), "the hint says what to give");

	foreach (limit; 0 .. 64) {
		Build limited;
		scope(exit) free(limited);
		Outcome outcome = Outcome.refused;
		auto previous = fp.testing.limitAllocations(limit);
		if (open(limited, Prelude.init, "a.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 0\na : compiler.pointer_sized = 1\ns : compiler.section = compiler.sections.make(n, f, a)\n")) outcome = evaluate(limited);
		fp.testing.restoreAllocator(previous);
		assert(outcome == Outcome.built || outcome == Outcome.refused, "a refusal is never another outcome");
	}
}

@system unittest { // a program naming std builds over builtin, the Mizu backend and std, and sees the backend beneath std (L-Tower, L-Stage, R-Unqual)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", "x : std.u8 = 1\ny : machine.u8 = 2\n"), "the build opens");
	assert(!build.tower.failed, "the conventional tower is well formed");
	assert(fp.dynarray.size(build.tower.targets) == 1, "the backends file makes one target");
	assert(build.tower.levels[build.tower.host].kind == doir.tower.LevelKind.namespace, "the Mizu backend is the host");
	assert(evaluate(build) == Outcome.built, "the program builds");
	auto levels = fp.dynarray.slice(build.semantics.evaluation.levels);
	assert(levels[0] == build.subject, "the program ranks highest");
	assert(levels[$ - 1] == build.tower.levels[0].root, "the builtin block ranks lowest");
}

@system unittest { // a backends file that makes no target gets the default backend, which std lowers onto through its implicit edge (T-Value, L-Lower)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "backends.doir", "spare : namespace = {\n\tk : compiler.pointer_sized = 0\n}\n", Role.backends), "the build opens");
	assert(!build.tower.failed, "a tower with no target is well formed");
	assert(fp.dynarray.size(build.tower.targets) == 1, "the default backend is the one target");
	immutable host = build.tower.host;
	assert(build.tower.levels[host].kind == doir.tower.LevelKind.defaultBackend, "and the host");
	immutable standard = build.tower.standard;
	assert(standard != fp.pointer.notFound, "std is a level of the build");
	assert(build.tower.levels[standard].below & (1UL << host), "std lowers onto the default backend");
	assert(evaluate(build) == Outcome.built, "the build succeeds");
}

@system unittest { // a tower the scan rejects fails the build before anything is evaluated, its diagnostic at the edge (L-Lower)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "backends.doir", "b : namespace = {\n\tk : compiler.pointer_sized = 0\n}\nt : compiler.level = compiler.levels.make(b)\n_ : compiler.level = compiler.levels.lower_to(t, compiler.levels.builtin, b.k)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(compiler.levels.builtin, t, b.k)\n", Role.backends), "the build opens");
	assert(build.tower.failed, "the edge out of builtin fails the tower");
	assert(evaluate(build) == Outcome.failed, "and the build");
	assert(fp.dynarray.size(build.semantics.evaluation.diagnostics) == 1, "with one diagnostic");
	assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "L-Lower: builtin is the bottom"), "the scan's");
	assert(doir.core.evaluation.levelOf(build.semantics.evaluation, build.subject) == fp.pointer.notFound, "and no level was added for evaluation");
}

@system unittest { // -D declarations join the builtin block, so the backends file, std and the program all see them, and their diagnostics name the command line
	static immutable string[1] defines = ["platform_windows : compiler.pointer_sized = 1"];
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "windows : compiler.pointer_sized = platform_windows\nx : std.u8 = 1\n", Role.program, defines[]), "the program's build opens");
		assert(!build.tower.failed, "the tower is well formed");
		assert(evaluate(build) != Outcome.failed, "the program reads the flag");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "backends.doir", "named : compiler.pointer_sized = platform_windows\n", Role.backends, defines[]), "the backends file's build opens");
		assert(!build.tower.failed, "the tower is well formed");
		foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics)) assert(diagnostic.kind != diagnose.Kind.error, "the backends file reads the flag");
	}
	{
		static immutable string[1] broken = ["platform_windows : compiler.pointer_sized ="];
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "x : compiler.pointer_sized = 1\n", Role.program, broken[]), "the build opens");
		assert(evaluate(build) == Outcome.failed, "a malformed -D fails the build");
		bool named = false;
		foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files)) named |= fp.string.slice(file.path) == definesFile;
		assert(named, "with its text under the command line's name");
	}
}

@system unittest { // a program's runtime lines lower in order to Mizu's opcodes, each value in its own register, and the format writes it (L-Entry, L-Lower, REG-Phys)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", "x : std.numbers.u64 = 5\ny : std.numbers.u64 = std.comptime_to_runtime(x)\nz : std.numbers.u64 = std.integer.add(y, y)\n_ : _ = std.halt()\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the program builds");
	assert(build.emit.runtimeLines == 3, "its three runtime lines are lowered");
	auto artifacts = artifactsOf(build);
	assert(artifacts.length == 1, "write_object asks for one file");
	assert(fp.string.slice(artifacts[0].path) == "program.mizu", "at the backends file's path");
	const bytes = doir.emission.contents(build.emission.sections[artifacts[0].section]);
	assert(bytes.length == 16 + 4 * 16 + 16, "the header, two loads, the add, the halt and the terminator");
	assert(bytes[16] == 0x06, "the constant loads its low half");
	assert(bytes[32] == 0x07, "then its high half");
	assert(bytes[48] == 0x25, "then adds");
	assert(bytes[56] == 2, "into t1");
	assert(bytes[58] == 1, "t0");
	assert(bytes[60] == 1, "plus t0");
	assert(bytes[64] == 0x03, "then halts");
	immutable target = build.tower.levels[build.tower.host].root;
	assert(doir.components.lowering.retiredFor(build.engine, entry(build, 2), target).get, "lowering retired the program's declarations for the host (L-Erase)");
	assert(!doir.components.lowering.retiredFor(build.engine, target, target).get, "and nothing of the levels beneath");
}

@system unittest { // a std primitive the host gives no body leaves the build pending at its line; a program with no runtime line writes nothing (L-Lower)
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "x : std.numbers.u64 = 5\ny : std.numbers.u64 = std.comptime_to_runtime(x)\nz : std.numbers.u64 = std.integer.max(y, y)\n"), "the build opens");
		assert(evaluate(build) == Outcome.pending, "max is emulated, which lowering does not reach yet");
		assert(build.semantics.evaluation.pendingAt == entry(build, 2), "pending at its line");
		assert(artifactsOf(build).length == 0, "nothing is written");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "x : std.numbers.u64 = 5\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "a comptime program builds");
		assert(build.emit.runtimeLines == 0, "and lowers nothing");
		assert(artifactsOf(build).length == 0, "and writes nothing");
	}
}

@system unittest { // a runtime std.if lowers to the host's branch over two labels it numbers, and a comptime one splices its block alone (B-If, B-Label, C-Splice)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", "c : std.u1 = 1\nr : std.u1 = std.comptime_to_runtime(c)\nb : block = {\n\t_ : _ = std.block_result(std.nothing)\n}\n"
		~ "_ : void = std.if(r, b, b)\n_ : void = std.if(c, b, b)\n_ : _ = std.halt()\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the program builds");
	assert(build.emit.emittedLabels == 2, "only the runtime if places labels");
	const bytes = doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	size_t labels = 0, branches = 0;
	for (size_t at = 16; at + 16 <= bytes.length; at += 16) {
		labels += bytes[at] == 0x01;
		branches += bytes[at] == 0x1e;
	}
	assert(labels == 2, "two labels are marked in the code");
	assert(branches == 1, "and one conditional branch reaches one of them");
}

@system unittest { // functions surviving inlining emit once per specialization, support recursion, and run on Mizu (C-Inline, C-Specialize, T-Sig)
	static import mizu.opcode;
	static import mizu.portable_format;
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "f_t : type = (a: std.numbers.u64) -> std.numbers.u64\nf : f_t = {\n\t_ : _ = std.return(a)\n}\n"
			~ "c : std.numbers.u64 = 5\nr : std.numbers.u64 = std.comptime_to_runtime(c)\nx : std.numbers.u64 = f(r)\ny : std.numbers.u64 = f(x)\n_ : _ = std.halt()\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "the program builds");
		assert(build.emit.emittedFunctions == 1, "f is emitted once");
		assert(build.emit.emittedCalls == 2, "and called twice");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "fact : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tone_c : std.numbers.u64 = 1\n\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n"
			~ "\tdone : std.u1 = std.integer.is_less_equal(n, one)\n"
			~ "\tbase : block = {\n\t\t_ : _ = std.return(one)\n\t}\n"
			~ "\tkeep : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.if(done, base, keep)\n"
			~ "\tprev : std.numbers.u64 = std.integer.subtract(n, one)\n"
			~ "\tsub : std.numbers.u64 = fact(prev)\n"
			~ "\tprod : std.numbers.u64 = std.integer.multiply(n, sub)\n"
			~ "\t_ : _ = std.return(prod)\n}\n"
			~ "five_c : std.numbers.u64 = 5\nfive : std.numbers.u64 = std.comptime_to_runtime(five_c)\n"
			~ "res : std.numbers.u64 = fact(five)\n"
			~ "pinned : compiler.assembler.register = 1\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, res, pinned)\n"
			~ "_ : _ = std.halt()\n"), "recursive factorial opens");
		assert(evaluate(build) == Outcome.built, "recursive factorial builds with saved registers");
		auto loaded = mizu.portable_format.fromPortable(doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
		assert(!loaded.isNull, "Mizu loads recursive binary");
		scope(exit) fp.dynarray.free(loaded.get.program);
		auto program = fp.dynarray.slice(loaded.get.program);
		mizu.opcode.setupEnvironment(loaded.get.environment, program);
		cast(void) mizu.opcode.startFromEnvironment(program, loaded.get.environment);
		assert(loaded.get.environment.memory[1] == 120, "fact(5) == 120 in pinned register t0");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "lane_count : type = std.types.distinct_copy(std.u8)\n_ : type = std.types.always_comptime(lane_count)\n"
			~ "scale : (T: type, lanes: lane_count, v: T) -> T = {\n\tbits : T = std.numbers.widen(lanes)\n\tfactor : T = std.comptime_to_runtime(bits)\n\tproduct : T = std.integer.multiply(v, factor)\n\t_ : _ = std.return(product)\n}\n"
			~ "four : lane_count = 4\nthree : lane_count = 3\nfive_c : std.numbers.u64 = 5\nten_c : std.numbers.u64 = 10\nseven_c : std.numbers.u64 = 7\n"
			~ "five : std.numbers.u64 = std.comptime_to_runtime(five_c)\nten : std.numbers.u64 = std.comptime_to_runtime(ten_c)\nseven : std.numbers.u64 = std.comptime_to_runtime(seven_c)\n"
			~ "twenty : std.numbers.u64 = scale(std.numbers.u64, four, five)\nthirty : std.numbers.u64 = scale(std.numbers.u64, three, ten)\ntwenty_one : std.numbers.u64 = scale(std.numbers.u64, three, seven)\n"
			~ "r1 : compiler.assembler.register = 30\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, twenty, r1)\n"
			~ "r2 : compiler.assembler.register = 31\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, thirty, r2)\n"
			~ "r3 : compiler.assembler.register = 32\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, twenty_one, r3)\n"
			~ "keep : std.numbers.u64 = std.integer.add(twenty, thirty)\ntotal : std.numbers.u64 = std.integer.add(keep, twenty_one)\n_ : _ = std.halt()\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "specialized calls build (C-Specialize, C-RuntimeParam)");
		assert(build.emit.emittedFunctions == 2, "two specializations: four and three lanes");
		assert(build.emit.emittedCalls == 3, "across three calls");
		auto loaded = mizu.portable_format.fromPortable(doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
		assert(!loaded.isNull, "Mizu loads the binary");
		scope(exit) fp.dynarray.free(loaded.get.program);
		auto program = fp.dynarray.slice(loaded.get.program);
		mizu.opcode.setupEnvironment(loaded.get.environment, program);
		cast(void) mizu.opcode.startFromEnvironment(program, loaded.get.environment);
		assert(loaded.get.environment.memory[30] == 20, "four lanes times five is 20");
		assert(loaded.get.environment.memory[31] == 30, "three lanes times ten is 30");
		assert(loaded.get.environment.memory[32] == 21, "three lanes reused times seven is 21");
	}
}

@system unittest { // a looping comptime call runs on Mizu, its code cut back out, and an endless one stops at its time limit (C-Interpret, IL-Steps)
	enum loop(string limit) = "u64_pointer : type = std.types.pointer(std.numbers.u64)\nspin : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.numbers.u64)\n\t_ : std.numbers.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tlimit : std.numbers.u64 = " ~ limit ~ "\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tone : std.numbers.u64 = 1\n\t\tnext : std.numbers.u64 = std.integer.add(current, one)\n\t\t_ : std.numbers.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tresult : std.numbers.u64 = std.pointers.load(cell)\n\t_ : _ = std.return(result)\n}\n"
		~ "zero : std.numbers.u64 = 0\nr : std.numbers.u64 = spin(zero)\n";
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", loop!"40"), "the build opens");
		assert(evaluate(build) == Outcome.built, "the loop runs at comptime");
		const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
		assert(!value.isNull, "the call has a value");
		assert(value.get.bits == 40, "and counts to 40 on Mizu");
		assert(build.comptime.runs == 1, "in one run");
		foreach (ref section; fp.dynarray.slice(build.emission.sections)) assert(doir.emission.size(section) == 0 || fp.string.slice(section.name) == "stack", "its code is cut back out of the host's sections");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", loop!"18446744073709551615"), "the build opens");
		build.comptime.timeout = 0.05;
		assert(evaluate(build) == Outcome.failed, "a loop past the time limit fails");
		assert(fp.string.contains(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "IL-Steps"), "with IL-Steps");
		assert(fp.string.contains(fp.string.slice(build.semantics.evaluation.diagnostics[0].hint), "--comptime-timeout"), "and the hint names the flag");
	}
}

@system unittest { // Mizu comptime runs dispatch dynamic HostServices hooks: diagnostics.assert, untaken runtime branches, numeric hooks, and meta.types (H-Hook)
	enum checkedLoop(string limit) = "u64_pointer : type = std.types.pointer(std.numbers.u64)\nrun : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.numbers.u64)\n\t_ : std.numbers.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tlimit : std.numbers.u64 = " ~ limit ~ "\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tone : std.numbers.u64 = 1\n\t\tnext : std.numbers.u64 = std.integer.add(current, one)\n"
		~ "\t\tcap : std.numbers.u64 = 10\n\t\tok : std.u1 = std.integer.is_less_equal(next, cap)\n\t\tmsg : std.c_string = \"loop exceeded bound\"\n\t\t_ : void = std.diagnostics.assert(ok, msg)\n"
		~ "\t\t_ : std.numbers.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tcount : std.numbers.u64 = std.pointers.load(cell)\n"
		~ "\tfloor : std.numbers.u64 = 3\n\tbest : std.numbers.u64 = std.integer.max(count, floor)\n"
		~ "\tarr : type = std.types.array(std.u8, best)\n\tbits : std.numbers.u64 = std.types.size_bits(arr)\n"
		~ "\t_ : _ = std.return(bits)\n}\n"
		~ "zero : std.numbers.u64 = 0\nr : std.numbers.u64 = run(zero)\n";
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", checkedLoop!"5"), "the passing hook loop opens");
		assert(evaluate(build) == Outcome.built, "dynamic assert, integer.max, types.array, and size_bits all run through HostServices on Mizu");
		const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
		assert(!value.isNull, "the call folds to a comptime value");
		assert(value.get.bits == 40, "5 bytes is 40 bits");
		assert(build.comptime.runs == 1, "in one Mizu run");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", checkedLoop!"15"), "the failing hook loop opens");
		assert(evaluate(build) == Outcome.failed, "failing dynamic assert stops the Mizu run");
		assert(fp.dynarray.size(build.semantics.evaluation.diagnostics) >= 1, "diagnostic was preserved");
		assert(fp.string.contains(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "DG-Assert: loop exceeded bound"), "reports exact DG-Assert message");
	}
	{
		// An assertion inside an untaken runtime branch must not fire eagerly during lowering.
		enum branchAssert(string start) = "u64_pointer : type = std.types.pointer(std.numbers.u64)\ncheck_branch : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tcell : u64_pointer = std.stack.allocate(std.numbers.u64)\n\t_ : std.numbers.u64 = std.pointers.store(cell, n)\n"
			~ "\tv : std.numbers.u64 = std.pointers.load(cell)\n\tzero : std.numbers.u64 = 0\n\tnonzero : std.u1 = std.integer.is_not_equal(v, zero)\n"
			~ "\tbad : block = {\n\t\tno : std.u1 = 0\n\t\tmsg : std.c_string = \"branch taken\"\n\t\t_ : void = std.diagnostics.assert(no, msg)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\tgood : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.if(nonzero, bad, good)\n\t_ : _ = std.return(v)\n}\n"
			~ "input : std.numbers.u64 = " ~ start ~ "\nr : std.numbers.u64 = check_branch(input)\n";
		Build okBuild;
		scope(exit) free(okBuild);
		assert(open(okBuild, Prelude.init, "p.doir", branchAssert!"0"), "untaken branch build opens");
		assert(evaluate(okBuild) == Outcome.built, "untaken branch assert does not fail");
		Build badBuild;
		scope(exit) free(badBuild);
		assert(open(badBuild, Prelude.init, "p.doir", branchAssert!"1"), "taken branch build opens");
		assert(evaluate(badBuild) == Outcome.failed, "taken branch assert fails");
		assert(fp.string.contains(fp.string.slice(badBuild.semantics.evaluation.diagnostics[0].message), "DG-Assert: branch taken"), "taken branch reports DG-Assert");
	}
}

@system unittest { // A Mizu comptime function can return a constructed `type` handle directly to the caller (H-Hook)
	enum source = "u64_pointer : type = std.types.pointer(std.numbers.u64)\nmake_array : (n: std.numbers.u64) -> type = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.numbers.u64)\n\t_ : std.numbers.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tlimit : std.numbers.u64 = 6\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.numbers.u64 = std.pointers.load(cell)\n\t\tone : std.numbers.u64 = 1\n\t\tnext : std.numbers.u64 = std.integer.add(current, one)\n\t\t_ : std.numbers.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tcount : std.numbers.u64 = std.pointers.load(cell)\n"
		~ "\tarr : type = std.types.array(std.u8, count)\n\t_ : _ = std.return(arr)\n}\n"
		~ "zero : std.numbers.u64 = 0\nT : type = make_array(zero)\nbits : std.numbers.u64 = std.types.size_bits(T)\n";
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", source), "type-returning comptime build opens");
	assert(evaluate(build) == Outcome.built, "comptime run returns constructed type");
	const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 4));
	assert(!value.isNull, "size_bits folds on the returned type");
	assert(value.get.bits == 48, "6 bytes is 48 bits");
	assert(build.comptime.runs == 1, "one Mizu run constructed the type");
}

@system unittest { // std.types.array_size folds; comptime_to_runtime rejects functions (C-FnType) and runtime values (C-ToRuntime); emitted constant return is C-Term
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "count : std.pointer_sized = 6\narr : type = std.types.array(std.u8, count)\nlen : std.pointer_sized = std.types.array_size(arr)\n"), "array_size build opens");
		assert(evaluate(build) == Outcome.built, "std.types.array_size folds cleanly");
		const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 2));
		assert(!value.isNull, "array_size produced a comptime value");
		assert(value.get.bits == 6, "array_size returns element count");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "g : (v: std.u8) -> std.u8 = {\n\t_ : _ = std.return(v)\n}\nunary_t : type = (v: std.u8) -> std.u8\nf : (v: std.u8) -> std.u8 = {\n\th : unary_t = std.comptime_to_runtime(g)\n\t_ : _ = std.return(v)\n}\nseed : std.u8 = 7\nx : std.u8 = std.comptime_to_runtime(seed)\nr : std.u8 = f(x)\n_ : _ = std.halt()\n"), "C-FnType build opens");
		assert(evaluate(build) == Outcome.failed, "comptime_to_runtime on a function fails");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "C-FnType:"), "reports C-FnType rather than O-Bits");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "f : (v: std.u8) -> std.u8 = {\n\tagain : std.u8 = std.comptime_to_runtime(v)\n\t_ : _ = std.return(again)\n}\nseed : std.u8 = 7\nx : std.u8 = std.comptime_to_runtime(seed)\nr : std.u8 = f(x)\n_ : _ = std.halt()\n"), "C-ToRuntime build opens");
		assert(evaluate(build) == Outcome.failed, "comptime_to_runtime on a runtime value fails");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "C-ToRuntime:"), "reports C-ToRuntime rather than O-Bits");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "f : (v: std.u8) -> std.u8 = {\n\tone : std.u8 = 1\n\t_ : _ = std.return(one)\n}\nseed : std.u8 = 7\nx : std.u8 = std.comptime_to_runtime(seed)\nr : std.u8 = f(x)\n_ : _ = std.halt()\n"), "C-Term build opens");
		assert(evaluate(build) == Outcome.failed, "emitted return of constant fails");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "C-Term:"), "reports C-Term");
	}
}

@system unittest { // MEM-String rejects raw string literals in comptime_to_runtime, accepts static.allocate_read_only, and O-Format rejects imports on flat targets
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "msg : std.c_string = \"hello\"\nrt : std.c_string = std.comptime_to_runtime(msg)\n"), "raw string build opens");
		assert(evaluate(build) == Outcome.failed, "raw string literal rejected by comptime_to_runtime");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "MEM-String:"), "reports MEM-String");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "msg : std.c_string = \"hello\"\nslot : std.c_string = std.static.allocate_read_only(msg)\nrt : std.c_string = std.comptime_to_runtime(slot)\n_ : _ = std.halt()\n"), "static string build opens");
		assert(evaluate(build) == Outcome.built, "static.allocate_read_only pointer passes comptime_to_runtime");
	}
	{
		enum flatImportBackends = "linux_flat : namespace = {\n"
			~ "\tmachine_path : compiler.byte_pointer = \"reference/machine.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(machine_path)\n"
			~ "\tos_path : compiler.byte_pointer = \"os/os.linux.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
			~ "\tformat_path : compiler.byte_pointer = \"formats/format.flat.doir\"\n\toutput_path : compiler.byte_pointer = \"linux.bin\"\n"
			~ "\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n}\n"
			~ "export targets : namespace = {\n"
			~ "\texport linux : compiler.level = compiler.levels.make(linux_flat)\n"
			~ "\t_ : compiler.level = compiler.levels.lower_to(linux, compiler.levels.builtin, linux_flat.machine.schedule)\n"
			~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, linux, linux_flat.machine.schedule)\n}\n";
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "b.doir", flatImportBackends, Role.backends), "O-Format backends opens");
		assert(evaluate(build) == Outcome.failed, "O-Format rejects dynamic imports on flat format");
		assert(fp.dynarray.size(build.semantics.evaluation.diagnostics) >= 1, "reported diagnostic");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "O-Format:"), "reports O-Format");
		assert(fp.dynarray.size(build.semantics.evaluation.diagnostics[0].annotations) == 1, "annotates dynamic_imports declaration");
	}
}

@system unittest { // Slice 4: spilling under constrained registers, value-joining if/share_register/while/floats on Mizu, and incremental per-function emission
	static import mizu.opcode;
	static import mizu.portable_format;
	{
		// Constrained 2-register pool forces automatic spill reload/store on Mizu and computes the exact sum.
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "spill.doir", "sum6 : (a: std.numbers.u64, b: std.numbers.u64, c: std.numbers.u64, d: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\ts1 : std.numbers.u64 = std.integer.add(a, b)\n\ts2 : std.numbers.u64 = std.integer.add(c, d)\n"
			~ "\ts3 : std.numbers.u64 = std.integer.add(a, c)\n\ts4 : std.numbers.u64 = std.integer.add(b, d)\n"
			~ "\tp1 : std.numbers.u64 = std.integer.add(s1, s2)\n\tp2 : std.numbers.u64 = std.integer.add(s3, s4)\n"
			~ "\ttotal : std.numbers.u64 = std.integer.add(p1, p2)\n\t_ : _ = std.return(total)\n}\n"
			~ "c1 : std.numbers.u64 = 10\nc2 : std.numbers.u64 = 20\nc3 : std.numbers.u64 = 30\nc4 : std.numbers.u64 = 40\n"
			~ "v1 : std.numbers.u64 = std.comptime_to_runtime(c1)\nv2 : std.numbers.u64 = std.comptime_to_runtime(c2)\n"
			~ "v3 : std.numbers.u64 = std.comptime_to_runtime(c3)\nv4 : std.numbers.u64 = std.comptime_to_runtime(c4)\n"
			~ "out : std.numbers.u64 = sum6(v1, v2, v3, v4)\n"
			~ "r1 : compiler.assembler.register = 1\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, out, r1)\n"
			~ "_ : _ = std.halt()\n"), "spill program opens");
		immutable target = build.tower.levels[build.tower.host].root;
		// Evaluate levels first, then restrict target to 2 allocatable registers + 3 scratch registers before lowering.
		auto levels = fp.dynarray.slice(build.semantics.evaluation.levels);
		foreach_reverse (i, root; levels) {
			if (i == 0 || doir.core.evaluation.fileOf(build.semantics.evaluation, root) is null) continue;
			cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(build.semantics.evaluation, root);
		}
		auto profile = doir.emit.targetProfile(build.emit, target);
		assert(profile !is null, "target profile collected from mizu.doir");
		fp.dynarray.clear(profile.ranges);
		profile.built = false;
		assert(fp.dynarray.pushBack(profile.ranges, doir.core.regalloc.RegisterRange(doir.core.regalloc.RegisterRangeKind.callerSaved, 1, 2)), "two allocatable registers");
		assert(fp.dynarray.pushBack(profile.ranges, doir.core.regalloc.RegisterRange(doir.core.regalloc.RegisterRangeKind.scratch, 18, 20)), "three scratch registers");
		assert(fp.dynarray.pushBack(profile.ranges, doir.core.regalloc.RegisterRange(doir.core.regalloc.RegisterRangeKind.argument, 22, 29)), "eight argument registers");
		assert(evaluate(build) == Outcome.built, "spill program builds cleanly");
		doir.emit.FunctionKey fnKey;
		fnKey.routine = entry(build, 0);
		fnKey.target = target;
		const alloc = doir.query.query!(doir.emit.AllocateRegisters)(build.engine, fnKey);
		assert(alloc !is null, "allocation query returned a result");
		assert(alloc.ok, "allocation succeeded");
		assert(alloc.allocation.spillSlotCount > 0, "constrained pool spilled values to stack");
		auto loaded = mizu.portable_format.fromPortable(doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
		assert(!loaded.isNull, "Mizu loads spilled binary");
		scope(exit) fp.dynarray.free(loaded.get.program);
		auto program = fp.dynarray.slice(loaded.get.program);
		mizu.opcode.setupEnvironment(loaded.get.environment, program);
		cast(void) mizu.opcode.startFromEnvironment(program, loaded.get.environment);
		assert(loaded.get.environment.memory[1] == 200, "2*(10+20+30+40) == 200 across spills");
	}
	{
		// Value-yielding runtime std.if (copy + share_register), explicit share_register, fixed-frame while loop, and floats execute on Mizu.
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "features.doir", "u64_ptr : type = std.types.pointer(std.numbers.u64)\n"
			~ "pick : (cond: std.u1, a: std.numbers.u64, b: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tthen_b : block = {\n\t\t_ : _ = std.block_result(a)\n\t}\n"
			~ "\telse_b : block = {\n\t\t_ : _ = std.block_result(b)\n\t}\n"
			~ "\tjoined : std.numbers.u64 = std.if(cond, then_b, else_b)\n"
			~ "\t_ : _ = std.return(joined)\n}\n"
			~ "sum_to : (limit: std.numbers.u64) -> std.numbers.u64 = {\n"
			~ "\tacc : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
			~ "\tidx : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
			~ "\tz_c : std.numbers.u64 = 0\n\tz : std.numbers.u64 = std.comptime_to_runtime(z_c)\n"
			~ "\t_ : std.numbers.u64 = std.pointers.store(acc, z)\n\t_ : std.numbers.u64 = std.pointers.store(idx, z)\n"
			~ "\tmore : block = {\n\t\ti : std.numbers.u64 = std.pointers.load(idx)\n\t\tg : std.u1 = std.integer.is_less(i, limit)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
			~ "\tstep : block = {\n\t\ti : std.numbers.u64 = std.pointers.load(idx)\n\t\ts : std.numbers.u64 = std.pointers.load(acc)\n"
			~ "\t\tns : std.numbers.u64 = std.integer.add(s, i)\n\t\t_ : std.numbers.u64 = std.pointers.store(acc, ns)\n"
			~ "\t\to_c : std.numbers.u64 = 1\n\t\to : std.numbers.u64 = std.comptime_to_runtime(o_c)\n"
			~ "\t\tni : std.numbers.u64 = std.integer.add(i, o)\n\t\t_ : std.numbers.u64 = std.pointers.store(idx, ni)\n"
			~ "\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.while(more, step)\n\tout : std.numbers.u64 = std.pointers.load(acc)\n\t_ : _ = std.return(out)\n}\n"
			~ "yes_c : std.u1 = 1\nyes : std.u1 = std.comptime_to_runtime(yes_c)\n"
			~ "c7 : std.numbers.u64 = 7\nc9 : std.numbers.u64 = 9\nc6 : std.numbers.u64 = 6\n"
			~ "r7 : std.numbers.u64 = std.comptime_to_runtime(c7)\nr9 : std.numbers.u64 = std.comptime_to_runtime(c9)\nr6 : std.numbers.u64 = std.comptime_to_runtime(c6)\n"
			~ "picked : std.numbers.u64 = pick(yes, r7, r9)\nlooped : std.numbers.u64 = sum_to(r6)\n"
			~ "reg1 : compiler.assembler.register = 30\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, picked, reg1)\n"
			~ "reg2 : compiler.assembler.register = 31\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.numbers.u64, looped, reg2)\n"
			~ "keep : std.numbers.u64 = std.integer.add(picked, looped)\n_ : _ = std.halt()\n"), "features build opens");
		assert(evaluate(build) == Outcome.built, "features program builds cleanly");
		auto loaded = mizu.portable_format.fromPortable(doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
		assert(!loaded.isNull, "Mizu loads features binary");
		scope(exit) fp.dynarray.free(loaded.get.program);
		auto program = fp.dynarray.slice(loaded.get.program);
		mizu.opcode.setupEnvironment(loaded.get.environment, program);
		cast(void) mizu.opcode.startFromEnvironment(program, loaded.get.environment);
		assert(loaded.get.environment.memory[30] == 7, "value-yielding if returns 7");
		assert(loaded.get.environment.memory[31] == 15, "fixed-frame while sum(0..5) == 15");
	}
	{
		// Editing `foo` re-runs `EmitFunction` only for `foo`, never for untouched `bar`.
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "inc.doir");
		enum versionOne = "foo : (x: std.numbers.u64) -> std.numbers.u64 = {\n\tone_c : std.numbers.u64 = 1\n\tone : std.numbers.u64 = std.comptime_to_runtime(one_c)\n\tout : std.numbers.u64 = std.integer.add(x, one)\n\t_ : _ = std.return(out)\n}\n"
			~ "bar : (x: std.numbers.u64) -> std.numbers.u64 = {\n\ttwo_c : std.numbers.u64 = 2\n\ttwo : std.numbers.u64 = std.comptime_to_runtime(two_c)\n\tout : std.numbers.u64 = std.integer.add(x, two)\n\t_ : _ = std.return(out)\n}\n";
		enum versionTwo = "foo : (x: std.numbers.u64) -> std.numbers.u64 = {\n\tthree_c : std.numbers.u64 = 3\n\tthree : std.numbers.u64 = std.comptime_to_runtime(three_c)\n\tout : std.numbers.u64 = std.integer.add(x, three)\n\t_ : _ = std.return(out)\n}\n"
			~ "bar : (x: std.numbers.u64) -> std.numbers.u64 = {\n\ttwo_c : std.numbers.u64 = 2\n\ttwo : std.numbers.u64 = std.comptime_to_runtime(two_c)\n\tout : std.numbers.u64 = std.integer.add(x, two)\n\t_ : _ = std.return(out)\n}\n";
		assert(doir.source.commit(engine, strings, file, versionOne) == 0, "commits version one");
		Build build;
		scope(exit) free(build);
		assert(openCommitted(build, engine, strings, Prelude.init, file), "opens committed build");
		assert(evaluate(build) == Outcome.built, "initial evaluation succeeds");
		immutable target = build.tower.levels[build.tower.host].root;
		immutable root = doir.source.rootOf(engine, file);
		immutable fooEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
		immutable barEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[1];
		doir.emit.FunctionKey fooKey;
		fooKey.routine = fooEntity;
		fooKey.target = target;
		doir.emit.FunctionKey barKey;
		barKey.routine = barEntity;
		barKey.target = target;
		doir.emit.emitCount = 0;
		const fooFirst = doir.query.query!(doir.emit.EmitFunction)(engine, fooKey);
		const barFirst = doir.query.query!(doir.emit.EmitFunction)(engine, barKey);
		assert(fooFirst !is null, "foo query returned a result");
		assert(fooFirst.outcome == doir.core.lowering.Lowered.done, "foo emitted first time");
		assert(barFirst !is null, "bar query returned a result");
		assert(barFirst.outcome == doir.core.lowering.Lowered.done, "bar emitted first time");
		assert(doir.emit.emitCount == 2, "initial emission ran for both foo and bar");
		assert(doir.source.commit(engine, strings, file, versionTwo) == 0, "commits edited foo");
		const fooSecond = doir.query.query!(doir.emit.EmitFunction)(engine, fooKey);
		const barSecond = doir.query.query!(doir.emit.EmitFunction)(engine, barKey);
		assert(fooSecond !is null, "foo re-query returned a result");
		assert(fooSecond.outcome == doir.core.lowering.Lowered.done, "foo re-emitted cleanly");
		assert(barSecond !is null, "bar re-query returned a result");
		assert(barSecond.outcome == doir.core.lowering.Lowered.done, "bar reused cleanly");
		assert(doir.emit.emitCount == 3, "editing foo re-ran EmitFunction only for foo and not bar");
	}
}

@system unittest { // Slice 5: PlaceSections resolves fixed addresses, internal relocations, static slots, imports, and exposes writer floor accessors in write_object
	enum writerBackends = "mizu_inspect : namespace = {\n"
		~ "\tmachine_path : compiler.byte_pointer = \"../machines/mizu.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(machine_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\texport object : namespace = {\n"
		~ "\t\tcode_name : compiler.byte_pointer = \".text\"\n\t\tcode_flags : compiler.pointer_sized = 1\n\t\tcode_align : compiler.pointer_sized = 16\n"
		~ "\t\tcode : compiler.section = compiler.sections.make(code_name, code_flags, code_align)\n"
		~ "\t\tbase_addr : compiler.pointer_sized = 0x401000\n\t\t_ : compiler.section = compiler.sections.set_address(code, base_addr)\n"
		~ "\t\tro_name : compiler.byte_pointer = \".rodata\"\n\t\tro_flags : compiler.pointer_sized = 0\n\t\tro_align : compiler.pointer_sized = 4096\n"
		~ "\t\tread_only : compiler.section = compiler.sections.make(ro_name, ro_flags, ro_align)\n"
		~ "\t\tdata : alias = read_only\n\t\tzero : alias = read_only\n\t\tdynamic_imports : compiler.pointer_sized = 1\n\t}\n"
		~ "\texport compiler_impl : namespace = {\n"
		~ "\t\twrite_object : () -> compiler.pointer_sized = {\n"
		~ "\t\t\tout_name : compiler.byte_pointer = \"summary\"\n\t\t\tzero : compiler.pointer_sized = 0\n\t\t\tone : compiler.pointer_sized = 1\n"
		~ "\t\t\t%64 : compiler.pointer_sized = 64\n"
		~ "\t\t\tout : compiler.section = compiler.sections.make(out_name, zero, one)\n"
		~ "\t\t\tsc : compiler.pointer_sized = compiler.sections.count()\n"
		~ "\t\t\ts0 : compiler.section = compiler.sections.at(zero)\n"
		~ "\t\t\ts1 : compiler.section = compiler.sections.at(one)\n"
		~ "\t\t\ta0 : compiler.pointer_sized = compiler.sections.address(s0)\n"
		~ "\t\t\ta1 : compiler.pointer_sized = compiler.sections.address(s1)\n"
		~ "\t\t\tsz1 : compiler.pointer_sized = compiler.sections.size(s1)\n"
		~ "\t\t\tb0 : compiler.byte = compiler.sections.byte_at(s1, zero)\n"
		~ "\t\t\tfl0 : compiler.pointer_sized = compiler.sections.flags(s0)\n"
		~ "\t\t\tn0 : compiler.byte_pointer = compiler.sections.name(s0)\n"
		~ "\t\t\tsymc : compiler.pointer_sized = compiler.symbols.count()\n"
		~ "\t\t\tent : compiler.entity = compiler.symbols.entry()\n"
		~ "\t\t\tents : compiler.section = compiler.symbols.section(ent)\n"
		~ "\t\t\tento : compiler.pointer_sized = compiler.symbols.offset(ent)\n"
		~ "\t\t\tenti : compiler.pointer_sized = compiler.symbols.is_imported(ent)\n"
		~ "\t\t\trelc : compiler.pointer_sized = compiler.relocations.count()\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, sc, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, a0, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, a1, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, sz1, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, fl0, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, symc, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, ents, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, ento, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, enti, %64)\n"
		~ "\t\t\t_ : compiler.pointer_sized = compiler.emit_bits(out, relc, %64)\n"
		~ "\t\t\t_ : compiler.byte = compiler.emit(out, b0)\n"
		~ "\t\t\t_ : compiler.byte = compiler.emit_bytes(out, n0)\n"
		~ "\t\t\tpath : compiler.byte_pointer = \"summary.bin\"\n"
		~ "\t\t\t_ : compiler.section = compiler.emit_artifact(out, path)\n"
		~ "\t\t\t_ : _ = std.return(one)\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport mizu : compiler.level = compiler.levels.make(mizu_inspect)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, mizu_inspect.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_inspect.machine.schedule)\n}\n";

	assert(fp.io.writeFile("bin/slice5_backends.doir", writerBackends), "writes temp backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice5_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice5_prog.doir", "// backends: bin/slice5_backends.doir\n"
		~ "msg : std.c_string = \"Hi!\"\n"
		~ "slot : std.c_string = std.static.allocate_read_only(msg)\n"
		~ "rt : std.c_string = std.comptime_to_runtime(slot)\n"
		~ "_ : _ = std.halt()\n"), "slice5 program opens");
	assert(evaluate(build) == Outcome.built, "slice5 program builds with writer floor queries");
	assert(artifactsOf(build).length == 1, "one summary artifact emitted");
	const bytes = doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	assert(bytes.length == 80 + 1 + 5, "10 u64 fields + 1 byte + \".text\"");
	ulong readU64(size_t off) @nogc nothrow {
		ulong word = 0;
		foreach (i; 0 .. 8) word |= cast(ulong) bytes[off + i] << (i * 8);
		return word;
	}
	assert(readU64(0) == 2, "2 placed sections (.text and .rodata)");
	assert(readU64(8) == 0x401000, ".text fixed at 0x401000");
	assert(readU64(16) == 0x402000, ".rodata aligned to 0x402000");
	assert(readU64(24) == 4, ".rodata holds \"Hi!\\0\" (4 bytes)");
	assert(readU64(32) == 1, ".text flags == executable (1)");
	assert(readU64(40) >= 2, "symbols include entry and static slot");
	assert(readU64(48) == 0, "entry lives in section 0 (.text)");
	assert(readU64(56) == 0, "entry starts at offset 0");
	assert(readU64(64) == 0, "entry is not imported");
	assert(readU64(72) == 0, "zero unresolved relocations");
	assert(bytes[80] == 'H', "byte_at(.rodata, 0) == 'H'");
	assert(cast(const(char)[]) bytes[81 .. 86] == ".text", "sections.name(0) == \".text\"");
}

@system unittest { // Slice 6: target-independent Mizu comptime bridge runs comptime loops and looping write_object on a non-Mizu target
	enum nonMizuBackends = "abstract_target : namespace = {\n"
		~ "\texport machine : namespace = {\n"
		~ "\t\t%1 : compiler.pointer_sized = 1\n\t\t%8 : compiler.pointer_sized = 8\n\t\t%32 : compiler.pointer_sized = 32\n\t\t%64 : compiler.pointer_sized = 64\n"
		~ "\t\tu1 : type = compiler.base_type(%1, %1)\n\t\tu8 : type = compiler.base_type(%8, %8)\n\t\tu32 : type = compiler.base_type(%32, %32)\n\t\tu64 : type = compiler.base_type(%64, %64)\n"
		~ "\t\tpointer_sized : alias = u64\n\t\ti64 : type = compiler.signed_base_type(%64, %64)\n\t\tpointer_difference : alias = i64\n\t\tbyte_order : compiler.pointer_sized = 0\n"
		~ "\t\tr0 : compiler.assembler.register = 0\n\t\tr7 : compiler.assembler.register = 7\n"
		~ "\t\t_ : compiler.assembler.register = compiler.assembler.caller_saved_registers(r0, r7)\n"
		~ "\t\t_ : compiler.assembler.register = compiler.assembler.begin_register_allocation()\n"
		~ "\t}\n"
		~ "\texport std : namespace = {\n"
		~ "\t\treturn : (T: deduced type, value: T) -> T\n\t\tblock_result : (T: deduced type, value: T) -> T\n"
		~ "\t\tplace_label : () -> compiler.entity\n\t\tjump_to : (destination: compiler.entity) -> compiler.byte_pointer\n\t\tjump_to_if : (condition: machine.u1, destination: compiler.entity) -> compiler.byte_pointer\n"
		~ "\t\tlogical_not : (v: machine.u1) -> machine.u1\n\t\twhile : (condition: block, body: block) -> _\n"
		~ "\t\tstack : namespace = {\n\t\t\tallocate : (T: type) -> _\n\t\t}\n"
		~ "\t\tpointers : namespace = {\n\t\t\tload : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr) -> Tvalue\n\t\t\tstore : (Tptr: deduced type, Tvalue: deduced type, pointer: Tptr, value: Tvalue) -> Tvalue\n\t\t}\n"
		~ "\t\tinteger : namespace = {\n\t\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\t\tis_less : (T: deduced type, a: T, b: T) -> machine.u1\n\t\t}\n"
		~ "\t}\n"
		~ "\texport object : namespace = {\n"
		~ "\t\tcode_name : compiler.byte_pointer = \"code\"\n\t\tcode_flags : compiler.pointer_sized = 1\n\t\tcode_align : compiler.pointer_sized = 1\n"
		~ "\t\tcode : compiler.section = compiler.sections.make(code_name, code_flags, code_align)\n"
		~ "\t\tread_only : alias = code\n\t\tdata : alias = code\n\t\tzero : alias = code\n\t\tdynamic_imports : compiler.pointer_sized = 0\n"
		~ "\t}\n"
		~ "\texport tiny : namespace = {\n"
		~ "\t\temit_marker_t : type = ()\n\t\t_ : type = compiler.never_comptime(emit_marker_t)\n"
		~ "\t\temit_marker : emit_marker_t = {\n"
		~ "\t\t\tmarker : compiler.byte = 0x5A\n\t\t\t_ : compiler.byte = compiler.emit(object.code, marker)\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "\texport compiler_impl : namespace = {\n"
		~ "\t\tframe_t : type = (function: compiler.entity)\n"
		~ "\t\tprologue : frame_t\n\t\tepilogue : frame_t\n"
		~ "\t\tpass_arguments : (call: compiler.entity, i: machine.pointer_sized)\n"
		~ "\t\tcall : (function: compiler.entity, call: compiler.entity)\n"
		~ "\t\temit_return : (T: deduced type, value: T, function: compiler.entity)\n"
		~ "\t\twrite_object : () -> compiler.pointer_sized = {\n"
		~ "\t\t\tout_name : compiler.byte_pointer = \"looped\"\n\t\t\tzero : compiler.pointer_sized = 0\n\t\t\tone : compiler.pointer_sized = 1\n"
		~ "\t\t\tnothing : void = void()\n"
		~ "\t\t\tout : compiler.section = compiler.sections.make(out_name, zero, one)\n"
		~ "\t\t\tsize_code : compiler.pointer_sized = compiler.sections.size(object.code)\n"
		~ "\t\t\tword_ptr : type = compiler.pointer(compiler.pointer_sized)\n"
		~ "\t\t\tidx : word_ptr = std.stack.allocate(compiler.pointer_sized)\n"
		~ "\t\t\t_ : compiler.pointer_sized = std.pointers.store(idx, zero)\n"
		~ "\t\t\tmore : block = {\n\t\t\t\ti : compiler.pointer_sized = std.pointers.load(idx)\n\t\t\t\tg : machine.u1 = std.integer.is_less(i, size_code)\n\t\t\t\t_ : _ = std.block_result(g)\n\t\t\t}\n"
		~ "\t\t\tstep : block = {\n\t\t\t\ti : compiler.pointer_sized = std.pointers.load(idx)\n\t\t\t\tb : compiler.byte = compiler.sections.byte_at(object.code, i)\n"
		~ "\t\t\t\t_ : compiler.byte = compiler.emit(out, b)\n\t\t\t\t_ : compiler.byte = compiler.emit(out, b)\n"
		~ "\t\t\t\tni : compiler.pointer_sized = std.integer.add(i, one)\n\t\t\t\t_ : compiler.pointer_sized = std.pointers.store(idx, ni)\n"
		~ "\t\t\t\t_ : _ = std.block_result(nothing)\n\t\t\t}\n"
		~ "\t\t\t_ : void = std.while(more, step)\n"
		~ "\t\t\tpath : compiler.byte_pointer = \"looped.bin\"\n\t\t\t_ : compiler.section = compiler.emit_artifact(out, path)\n"
		~ "\t\t\t_ : _ = std.return(one)\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport flat : compiler.level = compiler.levels.make(abstract_target)\n"
		~ "\tsched : compiler.byte_pointer = \"sequential(inline_functions, assign_registers, materialize_immediates, materialize_labels, lower_functions)\"\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(flat, compiler.levels.builtin, sched)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, flat, sched)\n}\n";

	assert(fp.io.writeFile("bin/slice6_backends.doir", nonMizuBackends), "writes non-Mizu backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice6_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice6_prog.doir", "// backends: bin/slice6_backends.doir\n"
		~ "u64_ptr : type = std.types.pointer(std.numbers.u64)\n"
		~ "sum_to : (limit: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tacc : u64_ptr = std.stack.allocate(std.numbers.u64)\n\tidx : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
		~ "\tz : std.numbers.u64 = 0\n\t_ : std.numbers.u64 = std.pointers.store(acc, z)\n\t_ : std.numbers.u64 = std.pointers.store(idx, z)\n"
		~ "\tmore : block = {\n\t\ti : std.numbers.u64 = std.pointers.load(idx)\n\t\tg : std.u1 = std.integer.is_less(i, limit)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
		~ "\tstep : block = {\n\t\ti : std.numbers.u64 = std.pointers.load(idx)\n\t\ts : std.numbers.u64 = std.pointers.load(acc)\n"
		~ "\t\tns : std.numbers.u64 = std.integer.add(s, i)\n\t\t_ : std.numbers.u64 = std.pointers.store(acc, ns)\n"
		~ "\t\tone : std.numbers.u64 = 1\n\t\tni : std.numbers.u64 = std.integer.add(i, one)\n\t\t_ : std.numbers.u64 = std.pointers.store(idx, ni)\n"
		~ "\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tout : std.numbers.u64 = std.pointers.load(acc)\n\t_ : _ = std.return(out)\n}\n"
		~ "six : std.numbers.u64 = 6\nfolded : std.numbers.u64 = sum_to(six)\n"
		~ "_ : void = tiny.emit_marker()\n"), "non-Mizu target build opens");
	assert(evaluate(build) == Outcome.built, "comptime loop and looping write_object both run on non-Mizu target");
	const folded = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
	assert(!folded.isNull, "sum_to folded at comptime");
	assert(folded.get.bits == 15, "sum(0..5) == 15 on target-independent Mizu bridge");
	assert(artifactsOf(build).length == 1, "looping write_object emitted one artifact");
	const bytes = doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	assert(bytes.length == 2, "looping write_object doubled the 1-byte halt marker");
	assert(bytes[0] == 0x5A, "first copied byte");
	assert(bytes[1] == 0x5A, "second copied byte");
}

version(unittest) {
	private enum x64FlatBackends = "x64_flat : namespace = {\n"
		~ "\tmachine_path : compiler.byte_pointer = \"../machines/x86_64.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(machine_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\toutput_path : compiler.byte_pointer = \"x64_prog.bin\"\n"
		~ "\tformat_path : compiler.byte_pointer = \"../formats/format.flat.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport x64 : compiler.level = compiler.levels.make(x64_flat)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(x64, compiler.levels.builtin, x64_flat.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, x64, x64_flat.machine.schedule)\n}\n";

	private ulong buildAndRunX64(const(char)[] sourceBody) {
		assert(fp.io.writeFile("bin/slice7_x64_backends.doir", x64FlatBackends), "writes x64 flat backends");
		scope(exit) cast(void) fp.io.removeFile("bin/slice7_x64_backends.doir");
		auto fullSource = fp.string.joined("// backends: bin/slice7_x64_backends.doir\n", sourceBody);
		assert(!fullSource.isNull, "allocates x64 test source");
		scope(exit) fp.string.free(fullSource.get);
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "slice7_x64.doir", fp.string.slice(fullSource.get)), "opens x64 test program");
		assert(evaluate(build) == Outcome.built, "builds x64 test program cleanly");
		assert(artifactsOf(build).length == 1, "emits one flat x64 image");
		const bytes = doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
		assert(bytes.length > 0, "emitted non-empty x64 machine code");
		version(Posix) version(X86_64) {
			static if (fp.pointer.executableMemorySupported) {
				auto code = fp.dynarray.createExecutable!ubyte(bytes.length);
				scope(exit) fp.dynarray.free(code);
				assert(!code.isNull, "allocates executable memory");
				assert(fp.dynarray.concatenate(code, bytes), "copies x64 bytes into executable page");
				assert(fp.dynarray.makeExecutable(code), "switches page to executable");
				alias EntryFn = extern(C) ulong function() @nogc nothrow;
				auto entryFn = cast(EntryFn) fp.dynarray.slice(code).ptr;
				return entryFn();
			}
		}
		return 0;
	}
}

@system unittest { // Slice 7a: x86_64.doir executes recursion, >6 stack arguments, signed/unsigned arithmetic, div/rem, shifts, and narrow widths natively
	enum sourceText = "fact : (n: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tone : std.numbers.u64 = 1\n\tr_one : std.numbers.u64 = std.comptime_to_runtime(one)\n"
		~ "\tbase : std.u1 = std.integer.is_less_equal(n, r_one)\n"
		~ "\tt : block = {\n\t\t_ : _ = std.block_result(r_one)\n\t}\n"
		~ "\tf : block = {\n\t\tprev : std.numbers.u64 = std.integer.subtract(n, r_one)\n"
		~ "\t\tsub : std.numbers.u64 = fact(prev)\n\t\tprod : std.numbers.u64 = std.integer.multiply(n, sub)\n"
		~ "\t\t_ : _ = std.block_result(prod)\n\t}\n"
		~ "\tans : std.numbers.u64 = std.if(base, t, f)\n\t_ : _ = std.return(ans)\n}\n"
		~ "weighted8 : (a: std.numbers.u64, b: std.numbers.u64, c: std.numbers.u64, d: std.numbers.u64, e: std.numbers.u64, f: std.numbers.u64, g: std.numbers.u64, h: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\t%2 : std.numbers.u64 = 2\n\t%3 : std.numbers.u64 = 3\n\t%4 : std.numbers.u64 = 4\n\t%5 : std.numbers.u64 = 5\n\t%6 : std.numbers.u64 = 6\n\t%7 : std.numbers.u64 = 7\n\t%8 : std.numbers.u64 = 8\n"
		~ "\tr2 : std.numbers.u64 = std.comptime_to_runtime(%2)\n\tr3 : std.numbers.u64 = std.comptime_to_runtime(%3)\n\tr4 : std.numbers.u64 = std.comptime_to_runtime(%4)\n"
		~ "\tr5 : std.numbers.u64 = std.comptime_to_runtime(%5)\n\tr6 : std.numbers.u64 = std.comptime_to_runtime(%6)\n\tr7 : std.numbers.u64 = std.comptime_to_runtime(%7)\n\tr8 : std.numbers.u64 = std.comptime_to_runtime(%8)\n"
		~ "\tp2 : std.numbers.u64 = std.integer.multiply(b, r2)\n\ts0 : std.numbers.u64 = std.integer.add(a, p2)\n"
		~ "\tp3 : std.numbers.u64 = std.integer.multiply(c, r3)\n\ts1 : std.numbers.u64 = std.integer.add(s0, p3)\n"
		~ "\tp4 : std.numbers.u64 = std.integer.multiply(d, r4)\n\ts2 : std.numbers.u64 = std.integer.add(s1, p4)\n"
		~ "\tp5 : std.numbers.u64 = std.integer.multiply(e, r5)\n\ts3 : std.numbers.u64 = std.integer.add(s2, p5)\n"
		~ "\tp6 : std.numbers.u64 = std.integer.multiply(f, r6)\n\ts4 : std.numbers.u64 = std.integer.add(s3, p6)\n"
		~ "\tp7 : std.numbers.u64 = std.integer.multiply(g, r7)\n\ts5 : std.numbers.u64 = std.integer.add(s4, p7)\n"
		~ "\tp8 : std.numbers.u64 = std.integer.multiply(h, r8)\n\ts6 : std.numbers.u64 = std.integer.add(s5, p8)\n"
		~ "\t_ : _ = std.return(s6)\n}\n"
		~ "odd7 : (a: std.numbers.u64, b: std.numbers.u64, c: std.numbers.u64, d: std.numbers.u64, e: std.numbers.u64, f: std.numbers.u64, g: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tab : std.numbers.u64 = std.integer.add(a, b)\n\tcd : std.numbers.u64 = std.integer.add(c, d)\n"
		~ "\tef : std.numbers.u64 = std.integer.add(e, f)\n\tabcd : std.numbers.u64 = std.integer.add(ab, cd)\n"
		~ "\tefg : std.numbers.u64 = std.integer.add(ef, g)\n\ts : std.numbers.u64 = std.integer.add(abcd, efg)\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "c1 : std.numbers.u64 = 1\nc2 : std.numbers.u64 = 2\nc3 : std.numbers.u64 = 3\nc4 : std.numbers.u64 = 4\nc5 : std.numbers.u64 = 5\nc6 : std.numbers.u64 = 6\nc7 : std.numbers.u64 = 7\nc8 : std.numbers.u64 = 8\n"
		~ "v1 : std.numbers.u64 = std.comptime_to_runtime(c1)\nv2 : std.numbers.u64 = std.comptime_to_runtime(c2)\nv3 : std.numbers.u64 = std.comptime_to_runtime(c3)\nv4 : std.numbers.u64 = std.comptime_to_runtime(c4)\n"
		~ "v5 : std.numbers.u64 = std.comptime_to_runtime(c5)\nv6 : std.numbers.u64 = std.comptime_to_runtime(c6)\nv7 : std.numbers.u64 = std.comptime_to_runtime(c7)\nv8 : std.numbers.u64 = std.comptime_to_runtime(c8)\n"
		~ "r_fact : std.numbers.u64 = fact(v5)\n"
		~ "r_w8 : std.numbers.u64 = weighted8(v1, v2, v3, v4, v5, v6, v7, v8)\n"
		~ "r_o7 : std.numbers.u64 = odd7(v1, v2, v3, v4, v5, v6, v7)\n"
		~ "neg15 : std.numbers.i64 = -15\nfour_i : std.numbers.i64 = 4\none_i : std.numbers.i64 = 1\n"
		~ "rn15 : std.numbers.i64 = std.comptime_to_runtime(neg15)\nr4i : std.numbers.i64 = std.comptime_to_runtime(four_i)\nr1i : std.numbers.i64 = std.comptime_to_runtime(one_i)\n"
		~ "q : std.numbers.i64 = std.integer.divide(rn15, r4i)\nrem : std.numbers.i64 = std.integer.remainder(rn15, r4i)\n"
		~ "sh : std.numbers.i64 = std.shift_right(rn15, r1i)\n"
		~ "qr : std.numbers.i64 = std.integer.add(q, rem)\nqrs : std.numbers.i64 = std.integer.add(qr, sh)\n"
		~ "s_neg : std.numbers.i64 = std.integer.negate(qrs)\n"
		~ "s_u : std.numbers.u64 = std.reinterpret_bits(s_neg)\n"
		~ "t1 : std.numbers.u64 = std.integer.add(r_fact, r_w8)\nt2 : std.numbers.u64 = std.integer.add(r_o7, s_u)\n"
		~ "total : std.numbers.u64 = std.integer.add(t1, t2)\n"
		~ "_ : std.numbers.u64 = std.return(total)\n";
	immutable result = buildAndRunX64(sourceText);
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			// fact(5)=120, weighted8(1..8)=204, odd7(1..7)=28, -(-3 + -3 + -8)=14 -> 366
			assert(result == 366, "native x86-64 recursion, stack args, signed div/rem/sar return 366");
		}
	}
}

@system unittest { // Slice 7b: x86_64.doir executes spills, SSE2 floats/conversions/NaN, static read_only lea, while loops, stack.allocate, and pointers natively
	enum sourceText = "id : (x: std.numbers.u64) -> std.numbers.u64 = {\n\t_ : _ = std.return(x)\n}\n"
		~ "spill_sum : (seed: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tc1 : std.numbers.u64 = 1\nc2 : std.numbers.u64 = 2\nc3 : std.numbers.u64 = 3\nc4 : std.numbers.u64 = 4\nc5 : std.numbers.u64 = 5\nc6 : std.numbers.u64 = 6\nc7 : std.numbers.u64 = 7\n"
		~ "\tc8 : std.numbers.u64 = 8\nc9 : std.numbers.u64 = 9\nc10 : std.numbers.u64 = 10\nc11 : std.numbers.u64 = 11\nc12 : std.numbers.u64 = 12\nc13 : std.numbers.u64 = 13\nc14 : std.numbers.u64 = 14\n"
		~ "\tv1 : std.numbers.u64 = std.comptime_to_runtime(c1)\nv2 : std.numbers.u64 = std.comptime_to_runtime(c2)\nv3 : std.numbers.u64 = std.comptime_to_runtime(c3)\nv4 : std.numbers.u64 = std.comptime_to_runtime(c4)\n"
		~ "\tv5 : std.numbers.u64 = std.comptime_to_runtime(c5)\nv6 : std.numbers.u64 = std.comptime_to_runtime(c6)\nv7 : std.numbers.u64 = std.comptime_to_runtime(c7)\nv8 : std.numbers.u64 = std.comptime_to_runtime(c8)\n"
		~ "\tv9 : std.numbers.u64 = std.comptime_to_runtime(c9)\nv10 : std.numbers.u64 = std.comptime_to_runtime(c10)\nv11 : std.numbers.u64 = std.comptime_to_runtime(c11)\nv12 : std.numbers.u64 = std.comptime_to_runtime(c12)\n"
		~ "\tv13 : std.numbers.u64 = std.comptime_to_runtime(c13)\nv14 : std.numbers.u64 = std.comptime_to_runtime(c14)\n"
		~ "\tv1s : std.numbers.u64 = std.integer.add(v1, seed)\n"
		~ "\tping : std.numbers.u64 = id(v1s)\n"
		~ "\ta1 : std.numbers.u64 = std.integer.add(ping, v2)\n\ta2 : std.numbers.u64 = std.integer.add(v3, v4)\n\ta : std.numbers.u64 = std.integer.add(a1, a2)\n"
		~ "\tb1 : std.numbers.u64 = std.integer.add(v5, v6)\n\tb2 : std.numbers.u64 = std.integer.add(v7, v8)\n\tb : std.numbers.u64 = std.integer.add(b1, b2)\n"
		~ "\tc1s : std.numbers.u64 = std.integer.add(v9, v10)\n\tc2s : std.numbers.u64 = std.integer.add(v11, v12)\n\tc : std.numbers.u64 = std.integer.add(c1s, c2s)\n"
		~ "\td : std.numbers.u64 = std.integer.add(v13, v14)\n"
		~ "\tab : std.numbers.u64 = std.integer.add(a, b)\n\tcd : std.numbers.u64 = std.integer.add(c, d)\n\tout : std.numbers.u64 = std.integer.add(ab, cd)\n\t_ : _ = std.return(out)\n}\n"
		~ "float_check : (bias: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\ta : std.numbers.f64 = 3.5\nb : std.numbers.f64 = 2.5\nc : std.numbers.f64 = 4.0\nd : std.numbers.f64 = 2.0\ne : std.numbers.f64 = 16.0\n"
		~ "\tra : std.numbers.f64 = std.comptime_to_runtime(a)\nrb : std.numbers.f64 = std.comptime_to_runtime(b)\n"
		~ "\trc : std.numbers.f64 = std.comptime_to_runtime(c)\nrd : std.numbers.f64 = std.comptime_to_runtime(d)\nre : std.numbers.f64 = std.comptime_to_runtime(e)\n"
		~ "\tsum : std.numbers.f64 = std.float.add(ra, rb)\n\tprod : std.numbers.f64 = std.float.multiply(sum, rc)\n"
		~ "\tquo : std.numbers.f64 = std.float.divide(prod, rd)\n\trt : std.numbers.f64 = std.square_root(re)\n"
		~ "\tcalc : std.numbers.f64 = std.float.add(quo, rt)\n"
		~ "\ts_flt : std.numbers.f32 = std.numbers.float_convert(calc)\n\tw_flt : std.numbers.f64 = std.numbers.float_convert(s_flt)\n"
		~ "\tas_u64 : std.numbers.u64 = std.numbers.float_convert(w_flt)\n\tout : std.numbers.u64 = std.integer.add(as_u64, bias)\n\t_ : _ = std.return(out)\n}\n"
		~ "msg : std.c_string = \"Hello\"\n"
		~ "ro_msg : std.c_string = std.static.allocate_read_only(msg)\n"
		~ "ptr : std.c_string = std.comptime_to_runtime(ro_msg)\n"
		~ "u64_ptr : type = std.types.pointer(std.numbers.u64)\n"
		~ "acc : u64_ptr = std.stack.allocate(std.numbers.u64)\nidx : u64_ptr = std.stack.allocate(std.numbers.u64)\n"
		~ "z : std.numbers.u64 = 0\none : std.numbers.u64 = 1\nfive : std.numbers.u64 = 5\n"
		~ "rz : std.numbers.u64 = std.comptime_to_runtime(z)\nr1 : std.numbers.u64 = std.comptime_to_runtime(one)\nr5 : std.numbers.u64 = std.comptime_to_runtime(five)\n"
		~ "_ : std.numbers.u64 = std.pointers.store(acc, rz)\n_ : std.numbers.u64 = std.pointers.store(idx, rz)\n"
		~ "more : block = {\n\ti : std.numbers.u64 = std.pointers.load(idx)\n\tg : std.u1 = std.integer.is_less(i, r5)\n\t_ : _ = std.block_result(g)\n}\n"
		~ "step : block = {\n\ti : std.numbers.u64 = std.pointers.load(idx)\n\tp : std.c_string = std.pointers.element_pointer(ptr, i)\n"
		~ "\tch : std.numbers.u8 = std.pointers.load(p)\n\tchw : std.numbers.u64 = std.numbers.widen(ch)\n"
		~ "\ts : std.numbers.u64 = std.pointers.load(acc)\n\tns : std.numbers.u64 = std.integer.add(s, chw)\n\t_ : std.numbers.u64 = std.pointers.store(acc, ns)\n"
		~ "\tni : std.numbers.u64 = std.integer.add(i, r1)\n\t_ : std.numbers.u64 = std.pointers.store(idx, ni)\n\t_ : _ = std.block_result(std.nothing)\n}\n"
		~ "_ : void = std.while(more, step)\n"
		~ "str_sum : std.numbers.u64 = std.pointers.load(acc)\n"
		~ "r_spill : std.numbers.u64 = spill_sum(rz)\n"
		~ "r_flt : std.numbers.u64 = float_check(rz)\n"
		~ "t1 : std.numbers.u64 = std.integer.add(str_sum, r_spill)\n"
		~ "total : std.numbers.u64 = std.integer.add(t1, r_flt)\n"
		~ "_ : std.numbers.u64 = std.return(total)\n";
	immutable result = buildAndRunX64(sourceText);
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			// "Hello" sum = 72+101+108+108+111 = 500, spill_sum(1..14) = 105, float_check((3.5+2.5)*4/2 + sqrt(16)) = 16 -> 621
			assert(result == 621, "native x86-64 spills, SSE2 floats, static read_only lea, while loop return 621");
		}
	}
}

@system unittest { // Slice 8: format.hex.doir writes valid I32HEX records with 04 extended linear addressing, skips .bss, and ends with EOF
	enum hexBackends = "x64_hex : namespace = {\n"
		~ "\tmachine_path : compiler.byte_pointer = \"../machines/x86_64.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(machine_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\toutput_path : compiler.byte_pointer = \"image.hex\"\n"
		~ "\tformat_path : compiler.byte_pointer = \"../formats/format.hex.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
		~ "\tbase_addr : compiler.pointer_sized = 0x10000\n\t_ : compiler.section = compiler.sections.set_address(object.code, base_addr)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport hex : compiler.level = compiler.levels.make(x64_hex)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(hex, compiler.levels.builtin, x64_hex.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, hex, x64_hex.machine.schedule)\n}\n";
	assert(fp.io.writeFile("bin/slice8_hex_backends.doir", hexBackends), "writes hex backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice8_hex_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice8_hex.doir", "// backends: bin/slice8_hex_backends.doir\n"
		~ "msg : std.c_string = \"Hi\"\nro : std.c_string = std.static.allocate_read_only(msg)\n"
		~ "bss_t : type = std.types.pointer(std.numbers.u64)\nbss : bss_t = std.static.allocate(std.numbers.u64)\n"
		~ "ptr : std.c_string = std.comptime_to_runtime(ro)\nch : std.numbers.u8 = std.pointers.load(ptr)\n"
		~ "wide : std.numbers.u64 = std.numbers.widen(ch)\n_ : std.numbers.u64 = std.return(wide)\n"), "opens hex test program");
	assert(evaluate(build) == Outcome.built, "builds hex image cleanly");
	assert(artifactsOf(build).length == 1, "emits one hex artifact");
	const text = cast(const(char)[]) doir.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	assert(fp.string.startsWith(text, ":020000040001F9\n"), "starts with extended linear address 0x0001");
	assert(fp.string.endsWith(text, ":00000001FF\n"), "ends with I32HEX EOF record");
	assert(fp.string.contains(text, "486900"), "contains \"Hi\\0\" .rodata payload");
}

@system unittest { // Slice 9: format.elf.doir writes freestanding ELF64 without PT_INTERP and Linux dynamic ELF64 with PT_INTERP, PT_DYNAMIC, and libc imports
	Build freeBuild;
	scope(exit) free(freeBuild);
	assert(open(freeBuild, Prelude.init, "tests/native/slice9_free.doir", "// backends: backends.freestanding_elf.doir\n"
		~ "val : std.pointer_sized = 42\nval_r : std.pointer_sized = std.comptime_to_runtime(val)\n_ : _ = std.return(val_r)\n"), "opens freestanding ELF test");
	assert(evaluate(freeBuild) == Outcome.built, "builds freestanding ELF64 cleanly");
	assert(artifactsOf(freeBuild).length == 1, "emits one freestanding ELF64 artifact");
	const freeBytes = doir.emission.contents(freeBuild.emission.sections[artifactsOf(freeBuild)[0].section]);
	assert(freeBytes.length > 64, "freestanding ELF64 holds an ELF header");
	assert(fp.string.startsWith(cast(const(char)[]) freeBytes, "\x7fELF"), "freestanding ELF64 has ELF magic");
	assert(freeBytes[4] == 2, "freestanding ELF64 class is ELFCLASS64");
	assert(freeBytes[5] == 1, "freestanding ELF64 data encoding is little-endian");
	assert(freeBytes[18] == 62, "freestanding ELF64 machine is EM_X86_64");
	assert(!fp.string.contains(cast(const(char)[]) freeBytes, "/lib64/ld-linux"), "freestanding ELF64 has no PT_INTERP");

	Build dynBuild;
	scope(exit) free(dynBuild);
	assert(open(dynBuild, Prelude.init, "tests/native/slice9_dyn.doir", "// backends: backends.linux_elf.doir\n"
		~ "code_c : std.u8 = 7\ncode : std.u8 = std.comptime_to_runtime(code_c)\n_ : void = std.os.process.exit(code)\n"), "opens dynamic ELF test");
	assert(evaluate(dynBuild) == Outcome.built, "builds dynamic ELF64 cleanly");
	assert(artifactsOf(dynBuild).length == 1, "emits one dynamic ELF64 artifact");
	const dynBytes = doir.emission.contents(dynBuild.emission.sections[artifactsOf(dynBuild)[0].section]);
	assert(dynBytes.length > 64, "dynamic ELF64 holds an ELF header");
	assert(fp.string.startsWith(cast(const(char)[]) dynBytes, "\x7fELF"), "dynamic ELF64 has ELF magic");
	assert(fp.string.contains(cast(const(char)[]) dynBytes, "/lib64/ld-linux-x86-64.so.2"), "dynamic ELF64 embeds interpreter path");
	assert(fp.string.contains(cast(const(char)[]) dynBytes, "libc.so.6"), "dynamic ELF64 records libc.so.6 DT_NEEDED");
	assert(fp.string.contains(cast(const(char)[]) dynBytes, "exit"), "dynamic ELF64 records imported exit symbol");
}

@system unittest { // Phase 11 Slice 4: --module-root mirrored cache, warm std cache hit, and early cutoff on private body edits
	enum baseDir = "bin/phase11_slice4_test";
	enum cacheDir = "bin/phase11_slice4_test/cache";
	enum srcDir = "bin/phase11_slice4_test/src";
	cast(void) fp.io.directory.createDirectory(baseDir);
	cast(void) fp.io.directory.createDirectory(srcDir);
	enum leafPath = srcDir ~ "/leaf.doir";
	enum midPath = srcDir ~ "/mid.doir";
	enum appPath = srcDir ~ "/app.doir";
	cast(void) fp.io.removeFile(cacheDir ~ "/_std/standard.bin.doir");
	cast(void) fp.io.removeFile(cacheDir ~ "/leaf.bin.doir");
	cast(void) fp.io.removeFile(cacheDir ~ "/mid.bin.doir");
	scope(exit) {
		cast(void) fp.io.removeFile(leafPath);
		cast(void) fp.io.removeFile(midPath);
		cast(void) fp.io.removeFile(appPath);
		cast(void) fp.io.removeFile(cacheDir ~ "/_std/standard.bin.doir");
		cast(void) fp.io.removeFile(cacheDir ~ "/leaf.bin.doir");
		cast(void) fp.io.removeFile(cacheDir ~ "/mid.bin.doir");
	}

	enum leafV1 = "export tag : std.numbers.u64 = 7\n"
		~ "export compute : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tc : std.numbers.u64 = 10\n"
		~ "\tr : std.numbers.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum leafV2BodyOnly = "export tag : std.numbers.u64 = 7\n"
		~ "export compute : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\t// body edit only: exported interface stays identical\n"
		~ "\tc : std.numbers.u64 = 25\n"
		~ "\tr : std.numbers.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum leafV3Interface = "export tag : std.numbers.u64 = 9\n"
		~ "export compute : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tc : std.numbers.u64 = 25\n"
		~ "\tr : std.numbers.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum midSrc = "leaf : namespace = {\n\tp : std.c_string = \"leaf.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "export combine : (x: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\ta : std.numbers.u64 = leaf.compute(x)\n"
		~ "\tr : std.numbers.u64 = std.integer.add(a, leaf.tag)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum appSrc = "mid : namespace = {\n\tp : std.c_string = \"mid.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "in_val : std.numbers.u64 = 3\n"
		~ "export answer : std.numbers.u64 = mid.combine(in_val)\n";

	assert(fp.io.writeFile(leafPath, leafV1), "writes leaf v1");
	assert(fp.io.writeFile(midPath, midSrc), "writes mid");
	assert(fp.io.writeFile(appPath, appSrc), "writes app");

	// 1. Omitted moduleRoot performs zero cache writes.
	{
		Build plain;
		scope(exit) free(plain);
		assert(open(plain, Prelude.init, appPath, appSrc, Role.library), "opens plain build");
		assert(evaluate(plain) == Outcome.built, "evaluates plain build");
		const noCache = fp.io.readFile(cacheDir ~ "/leaf.bin.doir");
		assert(noCache.isNull, "no cache written without moduleRoot");
	}

	immutable cachedPrelude = Prelude("", cacheDir, srcDir);

	// 2. Cold build populates `_std/standard.bin.doir`, `leaf.bin.doir`, and `mid.bin.doir`.
	{
		Build cold;
		scope(exit) free(cold);
		assert(open(cold, cachedPrelude, appPath, appSrc, Role.library), "opens cold cached build");
		assert(evaluate(cold) == Outcome.built, "evaluates cold cached build");
		assert(cold.moduleCache.stdCacheMisses == 1, "cold build misses std cache once");
		assert(cold.moduleCache.stdCacheHits == 0, "cold build has 0 std cache hits");
		assert(cold.moduleCache.cacheMisses == 2, "cold build compiles both leaf and mid");
		assert(cold.moduleCache.cacheHits == 0, "cold build has 0 module cache hits");
	}

	// 3. Warm build hits `_std/standard.bin.doir` and both cached modules without recompiling.
	{
		Build warm;
		scope(exit) free(warm);
		assert(open(warm, cachedPrelude, appPath, appSrc, Role.library), "opens warm cached build");
		assert(evaluate(warm) == Outcome.built, "evaluates warm cached build");
		assert(warm.moduleCache.stdCacheHits == 1, "warm build hits std cache");
		assert(warm.moduleCache.stdCacheMisses == 0, "warm build does not recompile std");
		assert(warm.moduleCache.cacheHits == 2, "warm build hits both leaf and mid");
		assert(warm.moduleCache.cacheMisses == 0, "warm build has 0 module cache misses");
		const answerEnt = ecrs.context.getComponent!(doir.core.components.ast.Block)(warm.store, warm.subject).related[2];
		const foldedValue = doir.core.folding.valueOf(warm.semantics.evaluation, answerEnt);
		assert(!foldedValue.isNull, "warm build folded answer");
		assert(foldedValue.get.bits == 20, "warm build folds 3 + 10 + 7 == 20");
	}

	// 4. Early cutoff: private body edit in leaf recompiles only leaf, reusing mid's cached `.bin.doir`!
	assert(fp.io.writeFile(leafPath, leafV2BodyOnly), "writes leaf v2 body edit");
	{
		Build cutoff;
		scope(exit) free(cutoff);
		assert(open(cutoff, cachedPrelude, appPath, appSrc, Role.library), "opens early-cutoff build");
		assert(evaluate(cutoff) == Outcome.built, "evaluates early-cutoff build");
		assert(cutoff.moduleCache.stdCacheHits == 1, "early-cutoff build still hits std cache");
		assert(cutoff.moduleCache.cacheMisses == 1, "early-cutoff recompiles only leaf");
		assert(cutoff.moduleCache.cacheHits == 1, "early-cutoff reuses mid from cache without recompiling");
		const answerEnt = ecrs.context.getComponent!(doir.core.components.ast.Block)(cutoff.store, cutoff.subject).related[2];
		const foldedValue = doir.core.folding.valueOf(cutoff.semantics.evaluation, answerEnt);
		assert(!foldedValue.isNull, "early-cutoff build folded answer");
		assert(foldedValue.get.bits == 35, "early-cutoff build folds updated body 3 + 25 + 7 == 35");
	}

	// 5. Exported interface edit in leaf invalidates both leaf and downstream mid.
	assert(fp.io.writeFile(leafPath, leafV3Interface), "writes leaf v3 interface edit");
	{
		Build invalid;
		scope(exit) free(invalid);
		assert(open(invalid, cachedPrelude, appPath, appSrc, Role.library), "opens interface-change build");
		assert(evaluate(invalid) == Outcome.built, "evaluates interface-change build");
		assert(invalid.moduleCache.cacheMisses == 2, "exported constant change invalidates both leaf and mid");
		assert(invalid.moduleCache.cacheHits == 0, "downstream mid misses cache when leaf interfaceHash changes");
		const answerEnt = ecrs.context.getComponent!(doir.core.components.ast.Block)(invalid.store, invalid.subject).related[2];
		const foldedValue = doir.core.folding.valueOf(invalid.semantics.evaluation, answerEnt);
		assert(!foldedValue.isNull, "interface-change build folded answer");
		assert(foldedValue.get.bits == 37, "interface-change build folds 3 + 25 + 9 == 37");
	}
}
