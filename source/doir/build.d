/// A build (`roadmap.md` Phases 6 and 7): the builtin block, the backends file, `standard.doir` and the file the build is for, read into one store, their tower read from them before anything is evaluated (`L-Scan`, `doir.tower`), and the levels evaluated once each, the lowest first (`L-Stage`), by DOIRcore under the full profile (`P-Full`).
/// The output builtins fold through `doir.core.emission` and the tower's through `doir.tower`, and the files the build asks for are written only once it succeeds (`O-Artifact`).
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
static import doir.core.compiles;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.emission;
static import doir.core.emit;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.imports;
static import doir.core.ir_builder;
static import doir.core.jit_loader;
static import doir.core.jit_native;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.lowering;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.semantics;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.verify;
static import doir.emit;
static import doir.frontend;
static import doir.module_cache;
static import doir.multitarget;
static import doir.parser;
static import doir.passes;
static import doir.peg_frontend;
static import doir.query;
static import doir.semantics;
static import doir.source;
static import doir.testing;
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
	static import fp.os;
	static import fp.testing;
}

@nogc nothrow:

/// The builtin block every build has, `reference/compiler.doir`, built into the executable.
enum builtinText = import("compiler.doir");

/// The path the builtin block's diagnostics name.
enum builtinFile = "reference/compiler.doir";

/// The rule tags whose every case a build decides, for `tests/conformance.py --profile full`; a reject case for any other tag that it passes is pending.
static immutable string[43] decidedTags = [
	"O-Section", "O-Bits", "O-Fixup", "O-Reloc", "O-Artifact", "O-Format", "O-Bundle",
	"L-Scan", "L-Lower", "L-Tower", "L-Sema", "L-Bind", "L-Mono",
	"T-Value", "OS-Target", "T-Sig", "T-Optional", "T-Live", "T-Bridge", "T-Order", "T-Split", "T-Device",
	"TF-Overload", "I-Extern", "I-Language", "N-Kind", "OS-Sig", "OS-Comptime", "OS-Unsupported", "FP-Address", "IL-Steps",
	"I-Import", "I-Export", "I-ExportPath", "I-ExportNS", "R-Merge", "M-Freeze", "Q-Cycle",
	"WF-Term", "WF-Order", "B-Tail", "B-Defer", "V-Move",
];

/// The default backend a build with no target gets (`T-Value`): Mizu with the freestanding operating system and Mizu's portable binary, as `reference/backends.doir` pairs them, read as if it were `reference/default_backend.doir`.
enum defaultBackendText = "// The default backend (T-Value): Mizu, freestanding, writing Mizu's portable binary.\n"
	~ "arch_path : compiler.byte_pointer = \"../architectures/architecture.mizu.doir\"\n_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
	~ "abi_path : compiler.byte_pointer = \"../abis/abi.mizu.doir\"\n_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
	~ "os_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
	~ "format_path : compiler.byte_pointer = \"../formats/format.mizu.doir\"\noutput_path : compiler.byte_pointer = \"program.mizu\"\n"
	~ "table_hash : alias = instructions.table_hash\nformat_version : alias = instructions.format_version\n_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
	~ "default_target : compiler.level = compiler.levels.this_file()\n"
	~ "_ : compiler.level = compiler.levels.lower_to(default_target, compiler.levels.builtin, machine.schedule)\n"
	~ "_ : compiler.level = compiler.levels.lower_to(std.level, default_target, machine.std_schedule)\n";

/// Where a build finds the files every build has beside the builtin block: `builtin.doir`, `std/standard.doir`, and `reference/`, plus optional `--module-root` cache and user overlay settings.
struct Prelude {
	const(char)[] directory; /// The directory holding `builtin.doir`, `std/standard.doir`, and `reference/`, empty for the working directory, borrowed.
	const(char)[] moduleRoot; /// Optional `--module-root` directory for mirrored `.bin.doir` caches (empty = disabled, zero disk writes), borrowed.
	const(char)[] projectRoot; /// Optional base directory for computing relative mirrored cache paths, borrowed.
	const(char)[] builtinOverlay; /// Optional user `builtin.doir` overlay path (e.g. `~/.config/doir/builtin.doir` or `$DOIR_BUILTIN`) appended into `builtin.doir`, borrowed.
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

private struct BuildRequest {
	enum Kind : ubyte { executable, nativeLibrary, objectFile, module_ }
	Kind kind = Kind.executable;
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId sourceEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId targetRoot = ecrs.registry.invalidEntity;
	fp.string.String sourcePath;
	fp.string.String outputPath;
	bool strictPortable = false;
	bool bundleDeps = false;
}

/// One build's store, query engine and evaluation; it holds pointers into itself, so it must not move between `open` and `free`.
struct Build {
	ecrs.context.Context store; /// Holds every file's entities when `owned` is true; owned.
	doir.core.strings.Strings strings; /// Their interned names when `owned` is true; owned.
	doir.query.QueryEngine engine; /// The queries over the store, and the order keys of its positions, when `owned` is true; owned.
	doir.query.QueryEngine* activeEngine; /// The engine queries run on, either `&engine` or a borrowed engine.
	doir.core.strings.Strings* activeStrings; /// The string table queries read, either `&strings` or borrowed.
	doir.semantics.Semantics semantics; /// The core's evaluation under the full profile, which the engine's `Evaluate` queries run; owned.
	doir.core.emission.Emission emission; /// What their comptime emitted; owned.
	fp.dynarray.DynamicArray!(doir.core.emission.Emission) targetEmissions; /// Per-target isolated emissions during multi-target builds; owned.
	doir.core.emission.Emission* activeEmission = null; /// Emission currently receiving output builtins (`&emission` or `&targetEmissions[k]`), or null.
	doir.multitarget.TargetStats targetStats; /// `T-Split` query-sharing metrics for the latest `evaluate`.
	doir.multitarget.MultiTargetPlan multiTargetPlan; /// Multi-target liveness, bridge resolution, and non-host export plan; owned.
	doir.tower.Tower tower; /// Their tower; owned.
	doir.passes.PassRegistry passes; /// Unified compiler pass, built-in check, and `bind_pass` registry; owned.
	bool passesReady; /// True once `passes` has been populated for this build.
	doir.frontend.FrontendRegistry frontends; /// Registered `I-Language` frontends (PEG, raw-byte, and native C-API hooks); owned.
	void* nativeFrontendContext = null; /// Optional host context pointer (such as `DoirContext*`) forwarded to native C-API frontend callbacks.
	bool frontendsReady; /// True once `tower` frontend bindings have been synced into `frontends`.
	bool keepAllBuiltinFrontends; /// True when `openSharedBase` keeps all `builtin.doir` frontends unpruned.
	doir.emit.EmitState emit; /// Per-function query-owned lowering, regalloc, and emission state; owned.
	doir.core.jit_loader.LoadedImage jitImage; /// In-memory W^X native image populated when a schedule runs `jit_load_memory`; owned.
	doir.core.jit_loader.HostSymbolResolver jitResolver = null; /// Optional host symbol resolver forwarded to `jit_load_memory`.
	void* jitResolverContext = null; /// Opaque context forwarded to `jitResolver`.
	doir.comptime.Host comptime; /// Runs the comptime calls the core cannot fold on Mizu (`roadmap.md` Phase 7d); set its `timeout` after `open`.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) committedFiles; /// `SourceFile` entities committed through `doir.source` for this build; owned.
	doir.module_cache.ModuleCache moduleCache; /// Optional on-disk `.bin.doir` cache when `Prelude.moduleRoot` is non-empty; owned.
	doir.module_cache.CacheBridge cacheBridge; /// Bridges `Evaluation.importHook` to `moduleCache` and `semantics.evaluation`.
	fp.string.String preludeDirOwned; /// Owned copy of `Prelude.directory` borrowed by `comptime.preludeDir`.
	fp.string.String builtinOverlayOwned; /// Owned copy of `Prelude.builtinOverlay` forwarded to `compiler.build.*` child builds.
	bool usingBuiltinRegistry; /// True when the build's backends file is `builtin.doir` (eligible for overlay append and lazy target pruning).
	fp.string.String standardPath; /// Path of `std/standard.doir`, kept when caching `std`; owned.
	fp.string.String standardText; /// Primary text of `std/standard.doir`, kept when caching `std`; owned.
	fp.dynarray.DynamicArray!ubyte cachedStdBytes; /// Warm `_std/standard.bin.doir` payload loaded when `standardFromCache` is true; owned.
	bool standardFromCache; /// True when `std` skipped parsing and will splice Tier 1 from `cachedStdBytes`.
	fp.string.String backendsPathOwned; /// Path of the build's backends file, kept when caching `_backends/*.bin.doir`; owned.
	fp.string.String backendsTextOwned; /// Primary text of the build's backends file, kept when caching `_backends/*.bin.doir`; owned.
	fp.dynarray.DynamicArray!ubyte cachedBackendBytes; /// Warm `_backends/<hash>-<stem>.bin.doir` payload when `backendsFromCache` is true; owned.
	doir.module_cache.BackendCacheMeta cachedBackendMeta; /// Replayed emission/profile metadata when `backendsFromCache` is true; owned.
	ecrs.registry.EntityId backendsRoot = ecrs.registry.invalidEntity; /// Root entity of the build's backends file, or invalidEntity.
	ulong builtinDefinesHash = 0; /// Deterministic hash of `compiler.doir` and active `-D` defines.
	bool backendsFromCache; /// True when the backends file skipped parsing and spliced Tier 1 from `cachedBackendBytes`.
	ecrs.registry.EntityId subject = ecrs.registry.invalidEntity; /// The root of the file the build is for.
	ecrs.registry.EntityId topSlot = ecrs.registry.invalidEntity; /// Reserved level-0 slot for `openSharedBase`.
	Role role = Role.program; /// Role of `subject` in this build.
	fp.dynarray.DynamicArray!BuildRequest buildRequests; /// Pending child builds requested by `compiler.build.*` (`O-Build`); owned.
	fp.dynarray.DynamicArray!(fp.string.String) definesOwned; /// Owned copies of `-D` declarations inherited by `compiler.build.*` child builds.
	fp.string.String explicitBackendsPath; /// Explicit backends file path passed to a child build; owned.
	fp.string.String explicitBackendsText; /// Explicit backends file text passed to a child build; owned.
	fp.string.String explicitTargetName; /// Target namespace name selected by `compiler.build.*` when a backends file declares multiple targets; owned.
	fp.string.String explicitStdSchedule; /// Explicit `std -> target` lowering schedule inherited from a build script; owned.
	fp.dynarray.DynamicArray!(fp.string.String) extraPassImports; /// Extra pass-module paths imported by the parent build script for `explicitStdSchedule`; owned.
	bool ignoreBuildRequests; /// True when evaluating a build script solely for its target definitions (`O-Build`).
	bool emitAsLibrary; /// True when emitting root `export` / linker-metadata functions without a program root (`O-Build`).
	bool runUnitTests; /// True when `evaluate` runs comptime-eligible `unit_test` queries (`doir check`, `doir test`, `doir lsp`).
	const(char)[] testNameFilter = null; /// Optional name substring filter for `runUnitTests`, borrowed.
	const(char)[] testTagFilter = null; /// Optional tag substring filter for `runUnitTests`, borrowed.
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
/// The backends file is `builtin.doir` (plus any optional `Prelude.builtinOverlay`), unless the file is one itself or its first line names another as `backends: <path>`, relative to it.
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
	immutable opened = setupBuild(build, prelude, path, text, ecrs.registry.invalidEntity, role, defines, false);
	debug build.semantics.evaluation.verifyPasses = true;
	return opened;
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

/// Controls whether `openSharedBase` prunes registered `builtin.doir` frontends or keeps them available for multi-language sessions.
enum FrontendLoadMode : ubyte {
	prune, /// Prune inactive `builtin.doir` frontends for zero startup cost on `.doir`-only sessions.
	keepAll, /// Keep all `builtin.doir` frontends (such as `doirp`) loaded for LSP and embedding sessions.
}

/// Returns true when `path` carries a non-`.doir` file extension eligible for whole-file `I-Language` frontend dispatch.
///
/// Params:
///   path = Input file path.
///
/// Returns: True for paths such as `"app.doirp"`, false for `".doir"` or extensionless paths.
/// Examples:
/// ---
/// assert(isForeignSourcePath("tests/app.doirp"));
/// assert(!isForeignSourcePath("tests/app.doir"));
/// assert(!isForeignSourcePath("<memory>"));
/// ---
bool isForeignSourcePath(const(char)[] path) {
	const ext = fileExtensionOf(path);
	if (ext.length == 0) return false;
	return ext != ".doir" && ext != ".DOIR";
}

/// Loads the shared base levels (`compiler.doir`, `builtin.doir`, `std/standard.doir`) once into `engine` and `strings`, reserving level 0 for open documents evaluated incrementally with `evaluateDocument` (`roadmap.md` Phase 7b, 7e).
/// Returns false on allocation refusal, leaving `build` for `free`.
///
/// Params:
///   build = The build, empty; it must not move afterwards.
///   engine = Borrowed query engine.
///   strings = Borrowed interned string table.
///   prelude = Where `standard.doir` and `reference/` are.
///   frontendMode = Whether to prune or retain `builtin.doir` frontends.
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
bool openSharedBase(ref Build build, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const Prelude prelude, FrontendLoadMode frontendMode = FrontendLoadMode.prune) {
	assert(build.semantics.engine is null, "opening a build twice");

	build.owned = false;
	build.activeEngine = &engine;
	build.activeStrings = &strings;
	build.keepAllBuiltinFrontends = frontendMode == FrontendLoadMode.keepAll;
	if (!setupBuild(build, prelude, null, null, ecrs.registry.invalidEntity, Role.library, null, true)) return false;
	if (build.unreadable || build.tower.failed || hasSyntaxErrors(build)) return true;
	auto evaluation = &build.semantics.evaluation;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	evaluateAndFreezeLowerLevels(build, 0, false);
	if (build.tower.host < fp.dynarray.size(build.tower.levels))
		syncTargetPointerBits(build, build.tower.levels[build.tower.host].root);
	if (!evaluation.refused && !engine.refused && !syncFrontendsFromTower(build))
		evaluation.refused = true;
	return !evaluation.refused && !engine.refused;
}

/// Attaches an already-committed `subjectFile` onto level 0 of a `Build` opened with `openSharedBase`, allowing `evaluate` or `evaluateForJit` to compile it without reloading the frozen lower tower (`openSharedBase`).
///
/// Params:
///   build = Build opened with `openSharedBase`.
///   subjectFile = Already-committed `SourceFile` entity in `build.activeEngine.store`.
///   role = Role of the subject file in the build.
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
/// immutable file = doir.source.addFile(engine, strings, "bound.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 7\n") == 0);
/// assert(bindSharedBaseSubject(base, file, Role.program));
/// assert(evaluate(base) == Outcome.built);
/// ---
bool bindSharedBaseSubject(ref Build build, ecrs.registry.EntityId subjectFile, Role role = Role.program) {
	assert(build.activeEngine !is null, "binding subject on an unopened build");
	assert(build.topSlot != ecrs.registry.invalidEntity, "binding subject on a build without a shared base");
	assert(subjectFile != ecrs.registry.invalidEntity, "binding no subject file");

	const source = ecrs.context.getComponent!(doir.components.source.SourceFile)(*build.activeEngine.store, subjectFile);
	const path = doir.core.strings.text(*build.activeStrings, source.path);
	const rope = doir.source.textOf(*build.activeEngine, subjectFile);
	auto flat = fp.rope.text(rope, 0, fp.rope.size(rope));
	if (flat.isNull && fp.rope.size(rope) != 0) return false;
	scope(exit) if (!flat.isNull) fp.string.free(flat.get);

	build.role = role;
	if (!attachCommittedSubject(build, subjectFile, path, flat.isNull ? null : fp.string.slice(flat.get)))
		return false;
	if (doir.tower.levelOfRoot(build.tower, build.subject) == fp.pointer.notFound) {
		immutable levelIdx = fp.dynarray.size(build.tower.levels);
		immutable targetIdx = build.tower.standard != fp.pointer.notFound ? build.tower.standard : 0;
		ushort rank = 1;
		ulong belowMask = 0;
		if (targetIdx < levelIdx) {
			rank = cast(ushort) (build.tower.levels[targetIdx].rank + 1);
			belowMask = build.tower.levels[targetIdx].below | (1UL << targetIdx);
		}
		if (!fp.dynarray.pushBack(build.tower.levels, doir.tower.Level([build.subject, ecrs.registry.invalidEntity], doir.tower.LevelKind.file, rank, false, belowMask))
			|| !fp.dynarray.pushBack(build.tower.edges, doir.tower.Edge([ecrs.registry.invalidEntity, ecrs.registry.invalidEntity], levelIdx, targetIdx, false)))
			return false;
	}
	build.semantics.evaluation.levels[0] = build.subject;
	build.semantics.evaluation.program = role == Role.program ? build.subject : ecrs.registry.invalidEntity;
	build.comptime.programBytes = fp.rope.size(rope);
	return true;
}

/// Outcome status of a live in-store sandboxed evaluation via `evaluateScratch`.
enum ScratchStatus : ubyte {
	evaluated, /// Target declaration folded to a comptime constant (or no target was requested and evaluation succeeded).
	notConstant, /// Evaluation succeeded with no errors, but `target` did not fold to a comptime value.
	pending, /// Evaluation left a declaration pending.
	failed, /// A semantic, typing, or comptime error occurred (`errorMessage` holds the first diagnostic).
	refused, /// Host allocation refusal.
}

/// Owned outcome returned by `evaluateScratch`.
/// Release with `scope(exit) free(result)`.
struct ScratchResult {
	ScratchStatus status = ScratchStatus.failed; /// Evaluation outcome status.
	doir.core.components.semantics.Comptime value; /// Folded comptime scalar, float, pointer, or bytes `StringId` value.
	fp.string.String errorMessage; /// First error diagnostic text when `status == ScratchStatus.failed`; owned.
}

/// Releases heap storage owned by `result`.
///
/// Params:
///   result = Scratch evaluation result to free.
/// Examples:
/// ---
/// ScratchResult result;
/// free(result);
/// assert(result.status == ScratchStatus.failed);
/// ---
void free(ref ScratchResult result) {
	fp.string.free(result.errorMessage);
	result = ScratchResult.init;
}

/// Evaluates an in-store `scratchRoot` block on top of an `openSharedBase` build inside a full-rollback `doir.core.compiles.SandboxState` (`evaluateScratch`).
/// Reuses the frozen lower tower (`compiler`, `builtin`, `std`) directly in the caller's ECRS store with zero text printing or re-parsing, rolling back every store write, created entity, diagnostic, and comptime memory allocation before returning.
///
/// Params:
///   build = Build opened with `openSharedBase`.
///   scratchRoot = Temporary top-level `Block` entity in `build.activeEngine.store` with valid preorder `LexicalPosition` keys.
///   target = Optional declaration entity inside `scratchRoot` whose folded `Comptime` value should be extracted, or `invalidEntity`.
///
/// Returns: Owned `ScratchResult` holding status, folded value, and any diagnostic text.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// static import fp.dynarray;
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
/// immutable file = doir.source.addFile(engine, strings, "scratch.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u64 = 42\n") == 0);
/// immutable root = doir.source.rootOf(engine, file);
/// immutable target = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// auto scratch = evaluateScratch(base, root, target);
/// scope(exit) free(scratch);
/// assert(scratch.status == ScratchStatus.evaluated);
/// assert(scratch.value.bits == 42);
/// ---
ScratchResult evaluateScratch(ref Build build, ecrs.registry.EntityId scratchRoot, ecrs.registry.EntityId target = ecrs.registry.invalidEntity) {
	ScratchResult result;
	assert(build.activeEngine !is null, "evaluating scratch on an unopened build");
	assert(build.topSlot != ecrs.registry.invalidEntity, "evaluating scratch on a build without a shared base");
	if (scratchRoot == ecrs.registry.invalidEntity || build.unreadable || build.tower.failed)
		return result;

	auto evaluation = &build.semantics.evaluation;
	auto engine = build.activeEngine;
	prewarmScratchNativeHost(build);
	immutable hadNativeTarget = build.comptime.defaultNativeTarget != ecrs.registry.invalidEntity;

	doir.core.emission.Emission scratchEmission;
	scope(exit) doir.core.emission.free(scratchEmission);
	doir.core.emission.Emission* savedActiveEmission;
	savedActiveEmission = build.activeEmission;
	doir.core.emission.Emission* savedEmitEmission;
	savedEmitEmission = build.emit.emission;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	immutable savedLevel0 = evaluation.levels[0];
	immutable savedProgram = evaluation.program;
	build.activeEmission = &scratchEmission;
	build.emit.emission = &scratchEmission;
	engine.diagnostics = null;
	scope(exit) {
		doir.comptime.invalidate(build.comptime);
		if (!hadNativeTarget) build.comptime.defaultNativeTarget = ecrs.registry.invalidEntity;
		evaluation.levels[0] = savedLevel0;
		evaluation.program = savedProgram;
		engine.diagnostics = savedDiagnostics;
		build.activeEmission = savedActiveEmission;
		build.emit.emission = savedEmitEmission;
	}

	doir.core.compiles.SandboxState sandbox;
	if (!doir.core.compiles.enterSandbox(sandbox, *evaluation, scratchRoot)) {
		result.status = evaluation.refused ? ScratchStatus.refused : ScratchStatus.failed;
		return result;
	}
	scope(exit) doir.core.compiles.leaveSandbox(sandbox);

	evaluation.levels[0] = scratchRoot;
	evaluation.program = scratchRoot;
	evaluation.checkTerminators = false;
	evaluation.requireEntryTerminator = false;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;

	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(*evaluation, scratchRoot);
	return collectScratchResult(*evaluation, sandbox.savedDiagnostics, target);
}

/// Speculatively checks whether `probeBlock` compiles cleanly against the context declarations in `contextRoot` on top of an `openSharedBase` build, rolling back every store and evaluation mutation (`C-Compiles`, `probeScratch`).
///
/// Params:
///   build = Build opened with `openSharedBase`.
///   contextRoot = Top-level context `Block` entity in `build.activeEngine.store` (must contain or be an ancestor of `probeBlock`, or hold visible sibling declarations).
///   probeBlock = Candidate `Block` entity to probe via `doir.core.compiles.probeBlock`.
///
/// Returns: `ProbeResult.compiles`, `ProbeResult.fails`, `ProbeResult.perSpecialization`, or `ProbeResult.refused`.
/// Examples:
/// ---
/// static import doir.core.compiles;
/// static import doir.core.components.ast;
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
/// immutable file = doir.source.addFile(engine, strings, "probe.doir");
/// assert(doir.source.commit(engine, strings, file, "p : block = { x : std.u64 = 1 ; }\n") == 0);
/// immutable root = doir.source.rootOf(engine, file);
/// immutable blk = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[0];
/// assert(probeScratch(base, root, blk) == doir.core.compiles.ProbeResult.compiles);
/// ---
doir.core.compiles.ProbeResult probeScratch(ref Build build, ecrs.registry.EntityId contextRoot, ecrs.registry.EntityId probeBlock) {
	assert(build.activeEngine !is null, "probing scratch on an unopened build");
	assert(build.topSlot != ecrs.registry.invalidEntity, "probing scratch on a build without a shared base");
	if (contextRoot == ecrs.registry.invalidEntity || probeBlock == ecrs.registry.invalidEntity || build.unreadable || build.tower.failed)
		return doir.core.compiles.ProbeResult.fails;

	auto evaluation = &build.semantics.evaluation;
	auto engine = build.activeEngine;
	prewarmScratchNativeHost(build);
	immutable hadNativeTarget = build.comptime.defaultNativeTarget != ecrs.registry.invalidEntity;

	doir.core.emission.Emission scratchEmission;
	scope(exit) doir.core.emission.free(scratchEmission);
	doir.core.emission.Emission* savedActiveEmission;
	savedActiveEmission = build.activeEmission;
	doir.core.emission.Emission* savedEmitEmission;
	savedEmitEmission = build.emit.emission;
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	immutable savedLevel0 = evaluation.levels[0];
	immutable savedProgram = evaluation.program;
	build.activeEmission = &scratchEmission;
	build.emit.emission = &scratchEmission;
	engine.diagnostics = null;
	scope(exit) {
		doir.comptime.invalidate(build.comptime);
		if (!hadNativeTarget) build.comptime.defaultNativeTarget = ecrs.registry.invalidEntity;
		evaluation.levels[0] = savedLevel0;
		evaluation.program = savedProgram;
		engine.diagnostics = savedDiagnostics;
		build.activeEmission = savedActiveEmission;
		build.emit.emission = savedEmitEmission;
	}

	doir.core.compiles.SandboxState sandbox;
	if (!doir.core.compiles.enterSandbox(sandbox, *evaluation, contextRoot))
		return evaluation.refused ? doir.core.compiles.ProbeResult.refused : doir.core.compiles.ProbeResult.fails;
	scope(exit) doir.core.compiles.leaveSandbox(sandbox);

	evaluation.levels[0] = contextRoot;
	evaluation.program = contextRoot;
	evaluation.checkTerminators = false;
	evaluation.requireEntryTerminator = false;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;

	const ctxBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, contextRoot);
	if (ctxBlock !is null) {
		foreach (declaration; fp.dynarray.slice(ctxBlock.related)) {
			if (declaration == probeBlock) continue;
			cast(void) doir.core.semantics.evaluate(*evaluation, declaration, null);
			if (evaluation.refused) return doir.core.compiles.ProbeResult.refused;
		}
	}
	doir.core.compiles.ProbeContext probeCtx;
	return doir.core.compiles.probeBlock(*evaluation, probeBlock, probeBlock, probeCtx);
}

private void prewarmScratchNativeHost(ref Build build) {
	if (build.comptime.host != doir.comptime.ComptimeHost.jit || !doir.core.jit_native.supported)
		return;
	if (build.comptime.jitBackendRoot != ecrs.registry.invalidEntity || build.comptime.defaultNativeTarget != ecrs.registry.invalidEntity)
		return;
	auto evaluation = &build.semantics.evaluation;
	if (evaluation.targetPointerBits != 0 && evaluation.targetPointerBits != size_t.sizeof * 8)
		return;
	auto diskCache = doir.module_cache.backendDiskCache(build.comptime.moduleCache);
	cast(void) doir.core.jit_native.ensureDefaultComptimeTarget(*evaluation, build.comptime.preludeDir, build.comptime.moduleCache !is null ? &diskCache : null, build.comptime.defaultNativeTarget);
}

private ScratchResult collectScratchResult(ref doir.core.evaluation.Evaluation evaluation, size_t savedDiagnostics, ecrs.registry.EntityId target) {
	ScratchResult result;
	if (evaluation.refused) {
		result.status = ScratchStatus.refused;
		return result;
	}
	const reports = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref report; reports[savedDiagnostics .. $]) {
		if (report.kind != diagnose.Kind.error) continue;
		const copy = fp.string.clone(fp.string.slice(report.message));
		if (!copy.isNull) result.errorMessage = cast(fp.string.String) copy.get;
		result.status = ScratchStatus.failed;
		return result;
	}
	if (target == ecrs.registry.invalidEntity) {
		result.status = ScratchStatus.evaluated;
		return result;
	}
	const folded = doir.core.folding.valueOf(evaluation, target);
	if (folded.isNull) {
		result.status = evaluation.pendingAt != ecrs.registry.invalidEntity ? ScratchStatus.pending : ScratchStatus.notConstant;
		return result;
	}
	result.value = folded.get;
	result.status = ScratchStatus.evaluated;
	return result;
}

/// Whether `evaluateDocument` emits collected semantic diagnostics into `manager`.
enum DocumentDiagnostics : ubyte {
	silent, /// Evaluate silently (e.g. for hover/type queries).
	emit, /// Emit collected semantic diagnostics in lexical preorder.
}

/// Evaluates an open document rooted at `root` on top of a build opened with `openSharedBase`, reusing memoized `Evaluate` queries across edits (`roadmap.md` Phase 7b, 7e).
/// Returns false on allocation refusal.
///
/// Params:
///   build = A build opened with `openSharedBase`.
///   root = The open document's root block in `build.activeEngine`.
///   diagnosticsMode = Whether to emit semantic diagnostics into `build.activeEngine.diagnostics`.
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
bool evaluateDocument(ref Build build, ecrs.registry.EntityId root, DocumentDiagnostics diagnosticsMode = DocumentDiagnostics.silent) {
	assert(build.activeEngine !is null, "evaluating a document on an unopened build");
	assert(build.topSlot != ecrs.registry.invalidEntity, "evaluating a document on a build without a shared base");
	assert(root != ecrs.registry.invalidEntity, "evaluating no document");

	auto evaluation = &build.semantics.evaluation;
	if (build.unreadable || build.tower.failed) return true;
	auto engine = build.activeEngine;
	if (build.comptime.cachedRevision != engine.revision) {
		doir.comptime.invalidate(build.comptime);
		doir.core.emit.invalidateEncoders(build.emit.core);
		build.comptime.cachedRevision = engine.revision;
	}
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	immutable savedCheckTerm = evaluation.checkTerminators;
	immutable savedRequireEntry = evaluation.requireEntryTerminator;
	scope(exit) {
		engine.diagnostics = savedDiagnostics;
		evaluation.checkTerminators = savedCheckTerm;
		evaluation.requireEntryTerminator = savedRequireEntry;
	}
	evaluation.levels[0] = root;
	evaluation.program = root;
	evaluation.checkTerminators = true;
	evaluation.requireEntryTerminator = false;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	if (!expandLanguageBlocks(build, root)) return false;
	if (diagnosticsMode == DocumentDiagnostics.emit && savedDiagnostics !is null)
		return doir.semantics.checkFile(*engine, root, *savedDiagnostics) && !evaluation.refused && !engine.refused;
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
	doir.comptime.free(build.comptime);
	doir.frontend.free(build.frontends);
	build.frontendsReady = false;
	doir.passes.free(build.passes);
	build.passesReady = false;
	doir.core.jit_loader.free(build.jitImage);
	doir.multitarget.free(build.multiTargetPlan);
	doir.tower.free(build.tower);
	doir.emit.free(build.emit);
	foreach (ref targetEmission; fp.dynarray.slice(build.targetEmissions))
		doir.core.emission.free(targetEmission);
	fp.dynarray.free(build.targetEmissions);
	build.activeEmission = null;
	doir.core.emission.free(build.emission);
	doir.semantics.free(build.semantics);
	doir.module_cache.free(build.moduleCache);
	doir.module_cache.free(build.cachedBackendMeta);
	fp.string.free(build.preludeDirOwned);
	fp.string.free(build.builtinOverlayOwned);
	fp.string.free(build.standardPath);
	fp.string.free(build.standardText);
	fp.dynarray.free(build.cachedStdBytes);
	fp.string.free(build.backendsPathOwned);
	fp.string.free(build.backendsTextOwned);
	fp.dynarray.free(build.cachedBackendBytes);
	fp.dynarray.free(build.committedFiles);
	foreach (ref request; fp.dynarray.slice(build.buildRequests)) {
		fp.string.free(request.sourcePath);
		fp.string.free(request.outputPath);
	}
	fp.dynarray.free(build.buildRequests);
	foreach (ref def; fp.dynarray.slice(build.definesOwned)) fp.string.free(def);
	fp.dynarray.free(build.definesOwned);
	fp.string.free(build.explicitBackendsPath);
	fp.string.free(build.explicitBackendsText);
	fp.string.free(build.explicitTargetName);
	fp.string.free(build.explicitStdSchedule);
	foreach (ref extra; fp.dynarray.slice(build.extraPassImports)) fp.string.free(extra);
	fp.dynarray.free(build.extraPassImports);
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
	if (build.comptime.cachedRevision != engine.revision) {
		doir.comptime.invalidate(build.comptime);
		doir.core.emit.invalidateEncoders(build.emit.core);
		build.comptime.cachedRevision = engine.revision;
	}
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	auto evaluation = &build.semantics.evaluation;
	if (evaluation.refused) return Outcome.refused;
	if (build.unreadable || build.tower.failed || hasSyntaxErrors(build)) return Outcome.failed;
	immutable subject = doir.core.evaluation.levelOf(*evaluation, build.subject);
	assert(subject != fp.pointer.notFound, "the file the build is for is a level");
	if (fp.dynarray.size(build.tower.targets) > 1)
		return evaluateMultiTarget(build);
	build.targetStats = doir.multitarget.TargetStats(fp.dynarray.size(build.tower.targets), 0, 0);
	if (build.tower.host < fp.dynarray.size(build.tower.levels))
		syncTargetPointerBits(build, build.tower.levels[build.tower.host].root);
	version(DoirPhaseProfile) { static import bc.thread; immutable t0 = bc.thread.monotonicNanoseconds(); }
	evaluateAndFreezeLowerLevels(build, subject, true);
	version(DoirPhaseProfile) immutable t1 = bc.thread.monotonicNanoseconds();
	if (!evaluation.refused && !reportedError(build) && !expandLanguageBlocks(build, build.subject))
		evaluation.refused = true;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	evaluation.sensitivitySite = ecrs.registry.invalidEntity;
	immutable savedCheckTerm = evaluation.checkTerminators;
	evaluation.checkTerminators = build.role != Role.backends;
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, true))(*evaluation, build.subject); // `refused` says if it failed
	evaluation.checkTerminators = savedCheckTerm;
	version(DoirPhaseProfile) immutable t2 = bc.thread.monotonicNanoseconds();
	if (!evaluation.refused && !reportedError(build))
		if (!runChecksForEvaluated(build, true)) evaluation.refused = true;
	if (build.runUnitTests && !evaluation.refused && !reportedError(build))
		if (!doir.testing.runComptimeTests(build, build.subject, build.testNameFilter, build.testTagFilter)) evaluation.refused = true;
	if (!evaluation.refused && !reportedError(build))
		if (!doir.multitarget.analyzeLiveness(build.multiTargetPlan, build.tower, *evaluation, build.subject)) evaluation.refused = true;
	checkFormatImports(build);
	version(DoirPhaseProfile) immutable t3 = bc.thread.monotonicNanoseconds();
	immutable lowers = evaluation.program != ecrs.registry.invalidEntity && fp.dynarray.size(build.tower.levels) > build.tower.host;
	if (fp.dynarray.size(build.buildRequests) > 0) {
		if (!evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build))
			cast(void) executeBuildRequests(build);
	} else if (lowers && !evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build)) {
		if (fp.dynarray.size(build.extraPassImports) > 0 && !loadExtraPassImports(build))
			evaluation.refused = true;
		else if (build.emitAsLibrary)
			runLibraryEmission(build);
		else if (doir.query.query!LowerProgram(*engine, LowerProgram.Key([build.subject, build.tower.levels[build.tower.host].root])) is null)
			evaluation.refused = true;
	}
	version(DoirPhaseProfile) {
		immutable t4 = bc.thread.monotonicNanoseconds();
		cast(void) fp.io.print(fp.io.Console.error, "[PROF] eval: lowerLevels=", (t1 - t0) / 1_000_000, "ms subject=", (t2 - t1) / 1_000_000, "ms checks+live=", (t3 - t2) / 1_000_000, "ms LowerProgram=", (t4 - t3) / 1_000_000, "ms\n");
	}
	if (evaluation.poisoned) {
		evaluation.pendingAt = ecrs.registry.invalidEntity;
		if (!evaluation.refused && !reportedError(build))
			cast(void) doir.core.evaluation.report(*evaluation, build.subject, diagnose.Kind.error, "S-Error: cannot lower or build code containing poisoned `compiler.error_type` bindings", "resolve the earlier syntax or semantic error before generating code");
	}
	if (!gatherDiagnostics(build)) evaluation.refused = true;
	cast(void) doir.core.emission.finishContributions(*evaluation, build.emission); // what it finds is reported
	if (evaluation.refused || engine.refused) return Outcome.refused;
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return Outcome.failed;
	return evaluation.pendingAt == ecrs.registry.invalidEntity ? Outcome.built : Outcome.pending;
}

private bool prepareJitMultiTarget(ref Build build) {
	immutable targetCount = fp.dynarray.size(build.tower.targets);
	if (targetCount <= 1) return true;
	foreach (ref oldEmission; fp.dynarray.slice(build.targetEmissions))
		doir.core.emission.free(oldEmission);
	fp.dynarray.clear(build.targetEmissions);
	foreach (_; 0 .. targetCount)
		if (!fp.dynarray.pushBack(build.targetEmissions, doir.core.emission.Emission.init)) return false;
	size_t activeTarget = 0;
	const levels = fp.dynarray.slice(build.tower.levels);
	if (build.tower.jitBackend < levels.length) {
		immutable jitIdx = doir.tower.targetIndexOf(build.tower, levels[build.tower.jitBackend].root);
		if (jitIdx < targetCount) activeTarget = jitIdx;
	} else if (build.tower.host < levels.length) {
		immutable hostIdx = doir.tower.targetIndexOf(build.tower, levels[build.tower.host].root);
		if (hostIdx < targetCount) activeTarget = hostIdx;
	}
	return configureTargetVisibility(build, activeTarget);
}

/// Evaluates `build` for in-process **Full JIT** execution (`roadmap.md` Phase 13): evaluates and freezes lower levels, evaluates the subject, executes `L-Sema` checks, and runs custom tower passes down to `std.level` without retiring AST declarations or emitting target artifacts.
///
/// Params:
///   build = An opened build.
///
/// Returns: Evaluation outcome; diagnostics are collected in `build.semantics.evaluation.diagnostics`.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : std.u8 = 1\n"));
/// assert(evaluateForJit(build) == Outcome.built);
/// ---
Outcome evaluateForJit(ref Build build) {
	assert(build.subject != ecrs.registry.invalidEntity, "evaluating a build that is not open");

	auto engine = build.activeEngine;
	if (build.comptime.cachedRevision != engine.revision) {
		doir.comptime.invalidate(build.comptime);
		doir.core.emit.invalidateEncoders(build.emit.core);
		build.comptime.cachedRevision = engine.revision;
	}
	diagnose.Manager* savedDiagnostics;
	savedDiagnostics = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiagnostics;
	auto evaluation = &build.semantics.evaluation;
	if (evaluation.refused) return Outcome.refused;
	if (build.unreadable || build.tower.failed || hasSyntaxErrors(build)) return Outcome.failed;
	immutable subject = doir.core.evaluation.levelOf(*evaluation, build.subject);
	assert(subject != fp.pointer.notFound, "the file the build is for is a level");
	if (!prepareJitMultiTarget(build)) return Outcome.refused;
	evaluateAndFreezeLowerLevels(build, subject, true);
	if (!evaluation.refused && !reportedError(build) && !expandLanguageBlocks(build, build.subject))
		evaluation.refused = true;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	evaluation.sensitivitySite = ecrs.registry.invalidEntity;
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, true))(*evaluation, build.subject);
	if (!evaluation.refused && !reportedError(build))
		if (!runChecksForEvaluated(build, true)) evaluation.refused = true;
	if (!evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build)) {
		immutable stdLevel = build.tower.standard;
		if (stdLevel < fp.dynarray.size(build.tower.levels)) {
			immutable stdRoot = build.tower.levels[stdLevel].root;
			if (stdRoot != build.subject) {
				const lowered = doir.query.query!LowerForJit(*engine, LowerForJit.Key([build.subject, stdRoot]));
				if (lowered is null) {
					evaluation.refused = true;
				} else if (*lowered == doir.core.lowering.Lowered.pending && evaluation.pendingAt == ecrs.registry.invalidEntity) {
					evaluation.pendingAt = build.subject;
					evaluation.pendingReason = "custom tower pass returned pending";
				}
			}
		}
	}
	if (evaluation.poisoned) {
		evaluation.pendingAt = ecrs.registry.invalidEntity;
		if (!evaluation.refused && !reportedError(build))
			cast(void) doir.core.evaluation.report(*evaluation, build.subject, diagnose.Kind.error, "S-Error: cannot lower or build code containing poisoned `compiler.error_type` bindings", "resolve the earlier syntax or semantic error before generating code");
	}
	if (!gatherDiagnostics(build)) evaluation.refused = true;
	if (evaluation.refused || engine.refused) return Outcome.refused;
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return Outcome.failed;
	return evaluation.pendingAt == ecrs.registry.invalidEntity ? Outcome.built : Outcome.pending;
}

version(unittest) package(doir) __gshared size_t checkEntityRuns = 0; /// Count of `CheckEntity.compute` executions for incremental memoization tests.
version(unittest) package(doir) __gshared size_t libraryQueryRuns = 0; /// Count of `LibraryQuery.compute` executions for `Q-Library` memoization tests.

/// Maximum argument count supported by a memoized `compiler.levels.bind_query` call (`Q-Library`).
enum size_t maxLibraryQueryArgs = 8;

/// Key identifying one memoized `LibraryQuery` invocation (`Q-Library`, `E-Remap`).
struct LibraryQueryKey {
	ecrs.relation.Relation!1 routine = ecrs.relation.Relation!1([ecrs.registry.invalidEntity]); /// Bound query function entity.
	size_t argCount = 0; /// Active argument count in `arguments`.
	doir.core.components.semantics.Comptime[maxLibraryQueryArgs] arguments; /// Argument comptime values.

	/// Remaps every entity id held inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Key to remap in place.
	///   remap = Entity remapping table.
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// LibraryQueryKey key;
	/// immutable ecrs.registry.EntityId[1] remap = [0];
	/// LibraryQueryKey.remapEntities(key, remap[]);
	/// assert(key.routine.related[0] == ecrs.registry.invalidEntity);
	/// ---
	static void remapEntities(ref LibraryQueryKey self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		ecrs.relation.Relation!1.remapEntities(self.routine, remap);
		foreach (i; 0 .. self.argCount)
			doir.core.components.semantics.Comptime.remapEntities(self.arguments[i], remap);
	}
}

/// Cached outcome and comptime return value of one `LibraryQuery` invocation (`Q-Library`, `E-Remap`).
struct LibraryQueryValue {
	doir.core.host.HookResult outcome = doir.core.host.HookResult.failed; /// Execution outcome (`done`, `pending`, `failed`).
	doir.core.components.semantics.Comptime result; /// Returned comptime value on `done`.

	/// Remaps every entity id held inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Value to remap in place.
	///   remap = Entity remapping table.
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// LibraryQueryValue value;
	/// immutable ecrs.registry.EntityId[1] remap = [0];
	/// LibraryQueryValue.remapEntities(value, remap[]);
	/// assert(value.result.entity == ecrs.registry.invalidEntity);
	/// ---
	static void remapEntities(ref LibraryQueryValue self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		doir.core.components.semantics.Comptime.remapEntities(self.result, remap);
	}
}

/// Memoized library query registered via `compiler.levels.bind_query` (`Q-Library`, `M-Freeze`): executes read-only, tracks every ECRS read via `DemandHooks.recordRead`, and cuts off downstream dependents on equal results.
struct LibraryQuery {
	alias Key = LibraryQueryKey; /// Routine entity plus comptime arguments.
	alias Value = LibraryQueryValue; /// Execution outcome plus comptime result.

	/// Compares two `LibraryQueryKey` keys for equality.
	///
	/// Params:
	///   first = First key.
	///   second = Second key.
	/// Returns: True when both keys denote the same query call.
	/// Examples:
	/// ---
	/// LibraryQueryKey first, second;
	/// assert(LibraryQuery.keyEqual(first, second));
	/// ---
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow {
		if (first.routine.related[0] != second.routine.related[0] || first.argCount != second.argCount) return false;
		foreach (i; 0 .. first.argCount)
			if (!comptimeValueEqual(first.arguments[i], second.arguments[i])) return false;
		return true;
	}

	/// Hashes `key` deterministically for `doir.query` lookup.
	///
	/// Params:
	///   key = Key to hash.
	/// Returns: 64/32-bit hash value.
	/// Examples:
	/// ---
	/// LibraryQueryKey key;
	/// assert(LibraryQuery.keyHash(key) == LibraryQuery.keyHash(key));
	/// ---
	static size_t keyHash(ref const Key key) @nogc nothrow {
		ulong hash = hashCombine(cast(ulong) key.routine.related[0], cast(ulong) key.argCount);
		foreach (i; 0 .. key.argCount) {
			hash = hashCombine(hash, cast(ulong) key.arguments[i].kind);
			hash = hashCombine(hash, key.arguments[i].bits);
			hash = hashCombine(hash, cast(ulong) key.arguments[i].entity);
		}
		return cast(size_t) hash;
	}

	/// Compares two `LibraryQueryValue` results for incremental early cutoff.
	///
	/// Params:
	///   first = Previous cached value.
	///   second = Recomputed value.
	/// Returns: True when both outcomes and comptime results match.
	/// Examples:
	/// ---
	/// LibraryQueryValue first, second;
	/// assert(LibraryQuery.valueEqual(first, second));
	/// ---
	static bool valueEqual(ref const Value first, ref const Value second) @nogc nothrow {
		return first.outcome == second.outcome && comptimeValueEqual(first.result, second.result);
	}

	/// Runs the bound query function under `readOnlyIr = true` and transfers reported diagnostics into query storage.
	///
	/// Params:
	///   engine = Build query engine.
	///   key = Bound query routine and arguments.
	/// Returns: Computed `LibraryQueryValue`.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!LibraryQuery);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		version(unittest) ++libraryQueryRuns;
		Value answer;
		immutable routine = key.routine.related[0];
		if (!doir.query.read(engine, routine)) return answer;
		foreach (i; 0 .. key.argCount)
			if (key.arguments[i].kind == doir.core.components.semantics.ComptimeKind.entity && key.arguments[i].entity != ecrs.registry.invalidEntity)
				if (!doir.query.read(engine, key.arguments[i].entity)) return answer;
		auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
		auto build = cast(Build*) evaluation.builtinContext;
		if (build is null) return answer;
		immutable savedReadOnly = evaluation.readOnlyIr;
		immutable savedRewrite = evaluation.rewriteRoot;
		evaluation.readOnlyIr = true;
		evaluation.rewriteRoot = ecrs.registry.invalidEntity;
		immutable before = fp.dynarray.size(evaluation.diagnostics);
		scope(exit) {
			evaluation.readOnlyIr = savedReadOnly;
			evaluation.rewriteRoot = savedRewrite;
		}
		answer.outcome = doir.comptime.evaluate(build.comptime, *evaluation, routine, routine, key.arguments[0 .. key.argCount], answer.result, doir.comptime.FailurePolicy.reportErrors);
		transferCheckDiagnostics(engine, *evaluation, before);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(engine);
			answer.outcome = doir.core.host.HookResult.failed;
		}
		return answer;
	}
}

private static assert(ecrs.registry.hasRemapEntities!LibraryQueryKey, "LibraryQueryKey must implement remapEntities");
private static assert(ecrs.registry.hasRemapEntities!LibraryQueryValue, "LibraryQueryValue must implement remapEntities");

/// Memoized per-entity `L-Sema` check query (`compiler.levels.check(level, name)`): records reads on the check site, the entity, and its body subtree so incremental edits re-check only affected declarations.
struct CheckEntity {
	alias Key = ecrs.relation.Relation!2; /// `[checkSite, entity]`.
	alias Value = bool; /// True if `entity` passed the check without reporting errors.

	/// Runs the registered check named by `key.related[0]` on `key.related[1]`.
	///
	/// Params:
	///   engine = Build query engine.
	///   key = Check site entity and target entity to check.
	///
	/// Returns: True when the check passed without errors.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!CheckEntity);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		version(unittest) ++checkEntityRuns;
		immutable checkSite = key.related[0];
		immutable entity = key.related[1];
		if (!doir.query.read(engine, checkSite)) return false;
		auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
		auto build = cast(Build*) evaluation.builtinContext;
		if (build is null || !recordCheckSubtreeReads(*build, engine, entity, 0)) return false;
		const named = findTowerCheck(*build, checkSite);
		if (named is null) return true;
		if (!ensurePassRegistry(*build)) {
			doir.query.fail(engine);
			return false;
		}
		const name = doir.core.strings.text(*build.activeStrings, named.name);
		const entry = doir.passes.find(build.passes, name);
		if (entry is null) return false;
		immutable before = fp.dynarray.size(evaluation.diagnostics);
		immutable passed = doir.passes.runCheckEntity(engine, *evaluation, build.comptime, *entry, checkSite, entity);
		transferCheckDiagnostics(engine, *evaluation, before);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(engine);
			return false;
		}
		return passed;
	}
}

/// The program's lowering onto the host target, as the query that owns what it retires (`L-Lower`, `L-Erase`): it runs the passes of the host's edge onto builtin, then retires each of the program's declarations for the target.
/// Afterwards no query of a level beneath the program may have read one, which it checks on the engine's dependency graph.
/// A build runs it once, after every level is evaluated; what lowering emits is not yet owned by queries (`roadmap.md` Phase 9), so it must not run twice.
struct LowerProgram {
	alias Key = ecrs.relation.Relation!2; /// The program's root, and the host target backend's root, which names the target.
	alias Value = doir.core.lowering.Lowered; /// How it went.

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
		version(DoirPhaseProfile) { static import bc.thread; immutable t0 = bc.thread.monotonicNanoseconds(); }
		immutable lowered = runDescentPipeline(*build, engine, key.related[0], key.related[1]);
		version(DoirPhaseProfile) immutable t1 = bc.thread.monotonicNanoseconds();
		if (lowered != doir.core.lowering.Lowered.done || build.emit.runtimeLines == 0) return lowered;
		if (!retireAll(engine, key.related[0], key.related[1])) return doir.core.lowering.Lowered.failed;
		version(DoirPhaseProfile) immutable t2 = bc.thread.monotonicNanoseconds();
		immutable rb = readBarrier(*build, key.related[0]);
		version(DoirPhaseProfile) {
			immutable t3 = bc.thread.monotonicNanoseconds();
			cast(void) fp.io.print(fp.io.Console.error, "[PROF] LowerProgram: descent=", (t1 - t0) / 1_000_000, "ms retire=", (t2 - t1) / 1_000_000, "ms readBarrier=", (t3 - t2) / 1_000_000, "ms\n");
		}
		return rb ? lowered : doir.core.lowering.Lowered.failed;
	}
}

private struct LowerForJit {
	alias Key = ecrs.relation.Relation!2;
	alias Value = doir.core.lowering.Lowered;

	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
		auto build = cast(Build*) evaluation.builtinContext;
		return runDescentPipeline(*build, engine, key.related[0], key.related[1]);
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
const(doir.core.emission.Artifact)[] artifactsOf(ref const Build build) {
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
	assert(doir.core.emission.validateInvariants(build.emission), "writing an inconsistent emission");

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
	if (const annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*store, entity))
		return typeof(return)(diagnose.Location(annotated.location));
	auto found = doir.core.locations.rootRange(*store, entity);
	if (!found.isNull) {
		if (auto file = doir.core.evaluation.fileOf(build.semantics.evaluation, found.get.root))
			return doir.core.locations.locationOf(*store, entity, fp.string.slice(file.path), fp.string.slice(file.text));
	}
	if (const stored = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*store, entity)) {
		if (build.activeStrings !is null && stored.file != doir.core.strings.unnamed) {
			const filePath = doir.core.strings.text(*build.activeStrings, stored.file);
			return typeof(return)(diagnose.Location(diagnose.LineColumnRange(filePath, diagnose.LineColumn(stored.startLine, stored.startColumn), diagnose.LineColumn(stored.endLine, stored.endColumn))));
		}
	}
	return typeof(return).init;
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
	bool deferPaste;
	bool foreignWholeFile;
}

private const(char)[] fileExtensionOf(const(char)[] path) {
	size_t slash = 0;
	foreach (i, character; path)
		if (character == '/' || character == '\\') slash = i + 1;
	size_t lastDot = fp.pointer.notFound;
	foreach (i; slash .. path.length)
		if (path[i] == '.') lastDot = i;
	if (lastDot == fp.pointer.notFound || lastDot == slash || lastDot + 1 >= path.length) return null;
	return path[lastDot .. $];
}

/// Creates a synthetic root Block holding one whole-file `LanguageBlock` entity keyed by the file's extension (`I-Language`).
package(doir) ecrs.registry.EntityId createForeignDocumentRoot(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const(char)[] path, const(char)[] text) {
	auto store = engine.store;
	const ext = fileExtensionOf(path);
	immutable extId = doir.core.strings.intern(strings, ext);
	immutable bodyId = doir.core.strings.intern(strings, text);
	if (extId == doir.core.strings.refused || bodyId == doir.core.strings.refused)
		return ecrs.registry.invalidEntity;
	immutable root = ecrs.context.addEntity(*store);
	immutable langEntity = ecrs.context.addEntity(*store);
	if (root == ecrs.registry.invalidEntity || langEntity == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	auto rootBlock = ecrs.context.addComponent!(doir.core.components.ast.Block)(*store, root);
	if (rootBlock is null || !fp.dynarray.pushBack(rootBlock.related, langEntity))
		return ecrs.registry.invalidEntity;
	immutable childKey = doir.core.positions.between(engine.positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	if (childKey == doir.core.positions.refused) return ecrs.registry.invalidEntity;
	if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*store, root, doir.core.components.source.LexicalPosition(doir.core.positions.root))
		|| !ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, root, doir.core.components.source.SourceSpan(0, cast(uint) text.length))
		|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, langEntity, doir.core.components.ast.Parent([root]))
		|| !ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*store, langEntity, doir.core.components.source.LexicalPosition(childKey))
		|| !ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, langEntity, doir.core.components.source.SourceSpan(0, cast(uint) text.length))
		|| !ecrs.context.setComponent!(doir.core.components.ast.LanguageBlock)(*store, langEntity, doir.core.components.ast.LanguageBlock(extId, bodyId, 0, cast(uint) text.length)))
		return ecrs.registry.invalidEntity;
	return root;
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
	size_t[4] commitToPending;
	size_t commitCount = 0;
	foreach (i, ref item; pending) {
		if (item.foreignWholeFile) {
			roots[i] = createForeignDocumentRoot(*engine, *strings, item.path, item.text);
			if (roots[i] == ecrs.registry.invalidEntity) return false;
			continue;
		}
		immutable file = doir.source.addFile(*engine, *strings, item.path);
		if (file == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(build.committedFiles, file)) return false;
		commitToPending[commitCount] = i;
		commits[commitCount++] = doir.source.FileCommit(file, item.text);
	}
	if (commitCount > 0 && doir.source.commitFiles(*engine, *strings, commits[0 .. commitCount], doir.parser.LanguageMode.record) == fp.pointer.allocationRefused)
		return false;
	foreach (k; 0 .. commitCount)
		roots[commitToPending[k]] = doir.source.rootOf(*engine, commits[k].file);
	foreach (i, ref item; pending) {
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
	foreach (i, root; roots[0 .. pending.length])
		if (!pending[i].deferPaste && !pending[i].foreignWholeFile && !doir.core.paste.pasteFiles(build.semantics.evaluation, root)) return false;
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
	build.semantics.evaluation.parsePegCstHook = &doir.peg_frontend.parsePegCstHook;
	build.semantics.evaluation.demand.evalBoundQuery = &evalBoundQueryCallback;
	build.semantics.evaluation.demand.boundQueryContext = &build;
	build.comptime.programBytes = programBytes;
	if (prelude.directory.length > 0) {
		const clonedDir = fp.string.clone(prelude.directory);
		if (clonedDir.isNull) return false;
		fp.string.free(build.preludeDirOwned);
		build.preludeDirOwned = cast() clonedDir.get;
		build.comptime.preludeDir = fp.string.slice(build.preludeDirOwned);
	}
	if (prelude.builtinOverlay.length > 0) {
		const clonedOverlay = fp.string.clone(prelude.builtinOverlay);
		if (clonedOverlay.isNull) return false;
		fp.string.free(build.builtinOverlayOwned);
		build.builtinOverlayOwned = cast() clonedOverlay.get;
	}
	if (prelude.moduleRoot.length > 0) {
		if (!doir.module_cache.configure(build.moduleCache, prelude.moduleRoot, prelude.projectRoot)) return false;
		build.comptime.moduleCache = &build.moduleCache;
	}
	build.cacheBridge = doir.module_cache.CacheBridge(&build.moduleCache, &build.semantics.evaluation, &parseForeignImportedFile, &expandImportedLanguageBlocks, &build);
	doir.module_cache.attachBridge(build.cacheBridge);
	return true;
}

private ecrs.registry.EntityId parseForeignImportedFile(void* rawBuild, ref doir.core.evaluation.Evaluation evaluation, const(char)[] canonical, ref fp.string.String sourceText) @trusted {
	auto build = cast(Build*) rawBuild;
	if (build is null || !isForeignSourcePath(canonical)) return ecrs.registry.invalidEntity;
	immutable root = createForeignDocumentRoot(*build.activeEngine, *build.activeStrings, canonical, fp.string.slice(sourceText));
	if (root == ecrs.registry.invalidEntity || !doir.core.evaluation.addFile(evaluation, root, canonical, sourceText)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	sourceText = fp.string.String.init;
	return root;
}

private bool expandImportedLanguageBlocks(void* rawBuild, ecrs.registry.EntityId root) @trusted {
	auto build = cast(Build*) rawBuild;
	if (build is null) return true;
	if (!expandBuiltinPegBlocks(*build, root)) return false;
	return expandLanguageBlocks(*build, root);
}

private enum standardStubText = "std : namespace = {\n\texport level : compiler.level = compiler.levels.this_file()\n\texport os : namespace = {}\n\texport u1 : alias = machine.u1\n}\n";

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

// Queues the backends file, deferring parse when the module cache can probe `_backends/<hash>-<stem>.bin.doir`.
private StandardLoad queueOrDeferBackends(ref Build build, const Prelude prelude, const(char)[] path, const(char)[] text, bool sharedBase, ref PendingFile[4] pending, ref size_t pendingCount, ref size_t backendsSlot, ref fp.string.String backendsOwnedText) {
	if (fp.string.size(build.explicitBackendsPath) > 0) {
		if (fp.string.size(build.explicitBackendsText) > 0) {
			backendsSlot = pendingCount++;
			pending[backendsSlot] = PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(build.explicitBackendsPath), fp.string.slice(build.explicitBackendsText), false, false, build.usingBuiltinRegistry);
			return StandardLoad.queued;
		}
		auto explicitCopy = fp.string.clone(fp.string.slice(build.explicitBackendsPath));
		if (explicitCopy.isNull) return StandardLoad.failed;
		immutable queuedExplicit = queueReadFile(build, pending, pendingCount, explicitCopy.get);
		if (queuedExplicit.isNull) return StandardLoad.failed;
		backendsSlot = queuedExplicit.get;
		if (backendsSlot != fp.pointer.notFound) pending[backendsSlot].deferPaste = build.usingBuiltinRegistry;
		return StandardLoad.queued;
	}
	const selected = sharedBase
		? BackendsSelection(fp.string.joined(prelude.directory, "builtin.doir").get(fp.string.String.init), true)
		: backendsPath(prelude, path, text);
	build.usingBuiltinRegistry = selected.usedBuiltinRegistry;
	auto backends = cast(fp.string.String) selected.path;
	if (backends.isNull) return StandardLoad.failed;
	if (doir.module_cache.isEnabled(build.moduleCache)) {
		const readBackends = build.semantics.evaluation.readFile(fp.string.slice(backends));
		if (!readBackends.isNull) {
			backendsOwnedText = cast(fp.string.String) readBackends.get;
			build.backendsPathOwned = backends;
			return StandardLoad.deferred;
		}
	}
	immutable queued = queueReadFile(build, pending, pendingCount, backends);
	if (queued.isNull) return StandardLoad.failed;
	backendsSlot = queued.get;
	if (backendsSlot != fp.pointer.notFound) pending[backendsSlot].deferPaste = build.usingBuiltinRegistry;
	return StandardLoad.queued;
}

// Commits the deferred backends text on a cache miss (or cache splice fallback); false on refusal.
private bool commitDeferredBackendsSource(ref Build build, const Prelude prelude, bool sharedBase, ref fp.string.String backendsOwnedText, ref ecrs.registry.EntityId backendsRoot) {
	build.backendsTextOwned = backendsOwnedText;
	backendsOwnedText = fp.string.String.init;
	PendingFile[1] pendingBackends = [PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(build.backendsPathOwned), fp.string.slice(build.backendsTextOwned), false, false, build.usingBuiltinRegistry)];
	ecrs.registry.EntityId[1] backendRoots;
	if (!commitPending(build, pendingBackends[], backendRoots[])) return false;
	backendsRoot = backendRoots[0];
	build.backendsRoot = backendsRoot;
	if (!prepareCommittedBackends(build, prelude, backendsRoot, sharedBase)) return false;
	return true;
}

// Replays cached backend emission settings (`bitOrder` and section definitions) into `build.emission`; false on refusal.
private bool replayBackendEmission(ref Build build) {
	build.emission.bitOrder = build.cachedBackendMeta.bitOrder;
	if (build.emission.bitOrder != doir.core.emission.BitOrder.undeclared)
		build.emission.bitOrderSite = build.backendsRoot;
	foreach (ref item; fp.dynarray.slice(build.cachedBackendMeta.sections)) {
		const copiedName = fp.string.clone(fp.string.slice(item.name));
		if (copiedName.isNull && fp.string.size(item.name) > 0) return false;
		doir.core.emission.Section section;
		section.name = copiedName.isNull ? fp.string.String.init : cast(fp.string.String) copiedName.get;
		section.flags = item.flags;
		section.alignment = item.alignment;
		section.fixedAddress = item.fixedAddress;
		section.hasFixedAddress = item.hasFixedAddress;
		section.made = build.backendsRoot;
		if (!fp.dynarray.pushBack(build.emission.sections, section)) {
			fp.string.free(section.name);
			return false;
		}
	}
	return true;
}

private ecrs.registry.EntityId childAtDottedPath(ref const Build build, ecrs.registry.EntityId root, const(char)[] dottedPath) {
	if (dottedPath.length == 0) return root;
	ecrs.registry.EntityId cursor = root;
	size_t start = 0;
	foreach (i; 0 .. dottedPath.length + 1) {
		if (i < dottedPath.length && dottedPath[i] != '.') continue;
		const segment = dottedPath[start .. i];
		if (segment.length > 0) {
			cursor = directChildNamed(build, cursor, segment);
			if (cursor == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		}
		start = i + 1;
	}
	return cursor;
}

// Replays cached backend register ranges into `build.emit` after the tower and spliced backend root exist; false on refusal.
private bool replayBackendProfiles(ref Build build) {
	foreach (ref profile; fp.dynarray.slice(build.cachedBackendMeta.profiles)) {
		const targetName = fp.string.slice(profile.targetName);
		immutable targetRoot = childAtDottedPath(build, build.backendsRoot, targetName);
		if (targetRoot == ecrs.registry.invalidEntity) continue;
		foreach (ref range; fp.dynarray.slice(profile.ranges))
			if (!doir.core.emit.addRegisterRange(build.emit.core, targetRoot, range.kind, range.first, range.last))
				return false;
		foreach (aliasPair; fp.dynarray.slice(profile.aliases))
			if (!doir.core.emit.addRegisterAlias(build.emit.core, targetRoot, aliasPair.first, aliasPair.second))
				return false;
		if (profile.unifiedArgSlots && !doir.core.emit.enableUnifiedArgSlots(build.emit.core, targetRoot))
			return false;
	}
	return true;
}

// Whether `block` or any descendant contains a `LanguageBlock` requiring unpruned builtin frontends.
// bounded: `doir.core.limits.maxNesting`, AST block nesting inside `build.subject`
private bool blockUsesLanguageFrontend(ref const ecrs.context.Context store, ecrs.registry.EntityId block) {
	if (block == ecrs.registry.invalidEntity) return false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(store, block)) return true;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return false;
	foreach (entity; fp.dynarray.slice(entries.related))
		if (blockUsesLanguageFrontend(store, entity)) return true;
	return false;
}

// Resolves deferred backends and `standard.doir` (probing `_backends/*.bin.doir` and `_std/standard.bin.doir` caches first); false on refusal.
private bool resolveDeferredBackendsAndStd(ref Build build, const Prelude prelude, bool sharedBase, ecrs.registry.EntityId builtin, const(char[])[] defines, StandardLoad backendsLoad, StandardLoad standardLoad, ref fp.string.String backendsOwnedText, ref fp.string.String stdOwnedText, ref ecrs.registry.EntityId backendsRoot, ref ecrs.registry.EntityId standardRoot) {
	build.builtinDefinesHash = computeBuiltinDefinesHash(build, prelude, defines);
	bool backendCacheHit = false;
	immutable needsFrontends = build.keepAllBuiltinFrontends || blockUsesLanguageFrontend(*build.activeEngine.store, build.subject);
	if (backendsLoad == StandardLoad.deferred && !needsFrontends) {
		backendCacheHit = doir.module_cache.checkBackendCache(build.moduleCache, fp.string.slice(build.backendsPathOwned), fp.string.slice(backendsOwnedText), build.builtinDefinesHash, build.semantics.evaluation.readFile, build.cachedBackendBytes, build.cachedBackendMeta);
	}
	if (backendCacheHit) {
		build.moduleCache.targetFingerprint = build.cachedBackendMeta.targetFingerprint;
		build.semantics.evaluation.targetFingerprint = build.cachedBackendMeta.targetFingerprint;
		if (standardLoad == StandardLoad.deferred && !resolveDeferredStandard(build, stdOwnedText, standardRoot)) return false;
		auto evaluation = &build.semantics.evaluation;
		if (standardRoot != ecrs.registry.invalidEntity && !doir.core.evaluation.addLevel(*evaluation, standardRoot)) return false;
		if (!doir.core.evaluation.addLevel(*evaluation, builtin)) return false;
		immutable loaded = doir.core.modules.loadModuleInterface(*evaluation, ecrs.registry.invalidEntity, fp.dynarray.slice(build.cachedBackendBytes), fp.string.slice(build.backendsPathOwned), 0, doir.core.modules.TargetCheck.ignore);
		fp.dynarray.clear(evaluation.levels);
		if (loaded != ecrs.registry.invalidEntity) {
			backendsRoot = loaded;
			build.backendsRoot = loaded;
			build.backendsFromCache = true;
			++build.moduleCache.backendCacheHits;
			return replayBackendEmission(build);
		}
	}
	if (backendsLoad == StandardLoad.deferred && !commitDeferredBackendsSource(build, prelude, sharedBase, backendsOwnedText, backendsRoot)) return false;
	if (build.unreadable || hasSyntaxErrors(build)) return true;
	immutable fingerprint = computeTargetFingerprint(build, backendsRoot, defines);
	build.moduleCache.targetFingerprint = fingerprint;
	build.semantics.evaluation.targetFingerprint = fingerprint;
	if (standardLoad == StandardLoad.deferred && !resolveDeferredStandard(build, stdOwnedText, standardRoot)) return false;
	return true;
}

// Shared setup for `open`, `openCommitted`, and `openSharedBase`; false on refusal.
private bool setupBuild(ref Build build, const Prelude prelude, const(char)[] path, const(char)[] text, ecrs.registry.EntityId subjectFile, Role role, const(char[])[] defines, bool sharedBase) {
	build.role = role;
	if (!configureBuildHooks(build, prelude, text.length)) return false;

	PendingFile[4] pending;
	size_t pendingCount = 0;
	scope(exit) freePending(pending[0 .. pendingCount]);
	pending[pendingCount++] = PendingFile(fp.string.String.init, fp.string.String.init, builtinFile, builtinText);
	size_t subjectSlot = fp.pointer.notFound, backendsSlot = fp.pointer.notFound, standardSlot = fp.pointer.notFound;
	if (!sharedBase && subjectFile == ecrs.registry.invalidEntity) {
		subjectSlot = pendingCount++;
		pending[subjectSlot] = PendingFile(fp.string.String.init, fp.string.String.init, path, text, false, false, false, isForeignSourcePath(path));
	}
	fp.string.String backendsOwnedText;
	scope(exit) fp.string.free(backendsOwnedText);
	StandardLoad backendsLoad = StandardLoad.queued;
	if (sharedBase || role != Role.backends) {
		backendsLoad = queueOrDeferBackends(build, prelude, path, text, sharedBase, pending, pendingCount, backendsSlot, backendsOwnedText);
		if (backendsLoad == StandardLoad.failed) return false;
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
	if (defines.length && !saveDefines(build, defines)) return false;
	if (defines.length && !addDefines(build, builtin, defines)) return false;
	if (build.unreadable || hasSyntaxErrors(build)) return true;

	ecrs.registry.EntityId backendsRoot = backendsSlot == fp.pointer.notFound ? ecrs.registry.invalidEntity : roots[backendsSlot];
	build.backendsRoot = backendsRoot;
	if (!prepareCommittedBackends(build, prelude, backendsRoot, sharedBase)) return false;
	if (build.unreadable || hasSyntaxErrors(build)) return true;
	ecrs.registry.EntityId standardRoot = standardSlot == fp.pointer.notFound ? ecrs.registry.invalidEntity : roots[standardSlot];
	if (!resolveDeferredBackendsAndStd(build, prelude, sharedBase, builtin, defines, backendsLoad, standardLoad, backendsOwnedText, stdOwnedText, backendsRoot, standardRoot))
		return false;
	if (build.unreadable || hasSyntaxErrors(build)) return true;

	ecrs.registry.EntityId[3] files;
	size_t fileCount = 0;
	if (!sharedBase) files[fileCount++] = build.subject;
	if (backendsRoot != ecrs.registry.invalidEntity) files[fileCount++] = backendsRoot;
	if (standardRoot != ecrs.registry.invalidEntity) files[fileCount++] = standardRoot;
	if (!finishSetupTower(build, prelude, builtin, files[0 .. fileCount], standardRoot, sharedBase)) return false;
	if (build.backendsFromCache && !build.tower.failed && !replayBackendProfiles(build)) return false;
	return true;
}

private ulong computeBuiltinDefinesHash(ref const Build build, const Prelude prelude, const(char[])[] defines) {
	ulong hash = doir.core.modules.hashText(builtinText);
	foreach (defineLine; defines)
		hash = hashCombine(hash, doir.core.modules.hashText(defineLine));
	if (build.usingBuiltinRegistry) {
		if (prelude.builtinOverlay.length > 0) {
			hash = hashCombine(hash, doir.core.modules.hashText(prelude.builtinOverlay));
			const readOverlay = build.semantics.evaluation.readFile(prelude.builtinOverlay);
			if (!readOverlay.isNull) {
				auto overlayText = cast(fp.string.String) readOverlay.get;
				scope(exit) fp.string.free(overlayText);
				hash = hashCombine(hash, doir.core.modules.hashText(fp.string.slice(overlayText)));
			}
		}
		if (fp.string.size(build.explicitTargetName) > 0)
			hash = hashCombine(hash, doir.core.modules.hashText(fp.string.slice(build.explicitTargetName)));
		if (build.subject != ecrs.registry.invalidEntity)
			hash = hashSubjectTargetRefs(*build.activeEngine.store, *build.activeStrings, build.subject, hash);
	}
	return hash == 0 ? 1UL : hash;
}

// bounded: `doir.core.limits.maxNesting`, AST block nesting inside `build.subject`
private ulong hashSubjectTargetRefs(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId block, ulong seed) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return seed;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity)) {
			const name = doir.core.strings.text(strings, call.name);
			if (name == "compiler.levels.set_host" || name == "compiler.jit_backend" || name == "compiler.levels.bundle" || fp.string.startsWith(name, "compiler.build.")) {
				seed = hashCombine(seed, doir.core.modules.hashText(name));
				if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity))
					foreach (argument; fp.dynarray.slice(inputs.names))
						seed = hashCombine(seed, doir.core.modules.hashText(doir.core.strings.text(strings, argument)));
			}
		}
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity))
			foreach (argument; fp.dynarray.slice(inputs.names)) {
				const text = doir.core.strings.text(strings, argument);
				if (fp.string.startsWith(text, "targets.")) seed = hashCombine(seed, doir.core.modules.hashText(text));
			}
		if (const value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(store, entity)) {
			const text = doir.core.strings.text(strings, value.name);
			if (fp.string.startsWith(text, "targets.")) seed = hashCombine(seed, doir.core.modules.hashText(text));
		}
		if (const aliased = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(store, entity)) {
			const text = doir.core.strings.text(strings, aliased.name);
			if (fp.string.startsWith(text, "targets.")) seed = hashCombine(seed, doir.core.modules.hashText(text));
		}
		if (const langBlock = ecrs.context.findComponent!(doir.core.components.ast.LanguageBlock)(store, entity))
			seed = hashCombine(seed, doir.core.modules.hashText(doir.core.strings.text(strings, langBlock.languageName)));
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity))
			seed = hashSubjectTargetRefs(store, strings, entity, seed);
	}
	return seed;
}

// Computes a deterministic target fingerprint from the builtin block, backends files (with pasted machine/OS/format sources), and `-D` defines.
private ulong computeTargetFingerprint(ref const Build build, ecrs.registry.EntityId backendsRoot, const(char[])[] defines) {
	ulong hash = doir.core.modules.hashText(builtinText);
	if (backendsRoot != ecrs.registry.invalidEntity || build.role == Role.backends) {
		foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files)) {
			if (build.role != Role.backends && file.root == build.subject) continue;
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
	if (build.tower.standard < fp.dynarray.size(build.tower.levels)) {
		build.tower.levels[build.tower.standard].root = loaded;
		if (!doir.tower.scanCachedBoundPasses(build.tower, *evaluation, loaded, build.tower.standard))
			return false;
		if (!stampBoundQueries(build)) return false;
		build.passesReady = false;
	}
	if (!doir.semantics.freezeLevel(build.semantics, evalLevelIndex)) return false;
	++build.moduleCache.stdCacheHits;
	return true;
}

// Narrows a multi-target backends file to the single target requested by `compiler.build.*` (`O-Build`).
private void selectExplicitTarget(ref Build build) {
	if (build.tower.failed || fp.string.size(build.explicitTargetName) == 0 || fp.dynarray.size(build.tower.targets) <= 1)
		return;
	const wanted = fp.string.slice(build.explicitTargetName);
	size_t chosen = fp.pointer.notFound;
	foreach (targetIdx; fp.dynarray.slice(build.tower.targets)) {
		if (targetIdx >= fp.dynarray.size(build.tower.levels)) continue;
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*build.activeEngine.store, build.tower.levels[targetIdx].root);
		if (named !is null && doir.core.strings.text(*build.activeStrings, named.value) == wanted) {
			chosen = targetIdx;
			break;
		}
	}
	if (chosen == fp.pointer.notFound) return;
	fp.dynarray.clear(build.tower.targets);
	cast(void) fp.dynarray.pushBack(build.tower.targets, chosen);
	fp.dynarray.clear(build.tower.hosts);
	cast(void) fp.dynarray.pushBack(build.tower.hosts, chosen);
	fp.dynarray.clear(build.tower.bundleSlices);
	build.tower.bundled = false;
	build.tower.bundleLevel = fp.pointer.notFound;
}

// Scans and finishes the tower, adding the default backend if needed, binds its sites, and adds evaluation levels; false on refusal.
private bool finishSetupTower(ref Build build, const Prelude prelude, ecrs.registry.EntityId builtin, const(ecrs.registry.EntityId)[] files, ecrs.registry.EntityId standardRoot, bool sharedBase) {
	foreach (fileRoot; files)
		if (!expandBuiltinPegBlocks(build, fileRoot)) return false;
	if (!doir.tower.readTower(build.tower, build.semantics.evaluation, builtin, files)) return false;
	selectExplicitTarget(build);
	if (!build.tower.failed && fp.dynarray.size(build.tower.targets) == 0) {
		auto defaultPath = fp.string.joined(prelude.directory, "reference/default_backend.doir");
		if (defaultPath.isNull) return false;
		scope(exit) fp.string.free(defaultPath.get);
		PendingFile[1] fallback = [PendingFile(fp.string.String.init, fp.string.String.init, fp.string.slice(defaultPath.get), defaultBackendText)];
		ecrs.registry.EntityId[1] root;
		if (!commitPending(build, fallback[], root[]) || !doir.tower.addDefaultBackendWithEdges(build.tower, build.semantics.evaluation, files, root[0])) return false;
	}
	build.tower.standard = standardRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.tower.levelOfRoot(build.tower, standardRoot);
	if (!build.tower.failed && !doir.tower.finishTower(build.tower, build.semantics.evaluation)) return false;
	if (!build.tower.failed && build.tower.jitBackend != fp.pointer.notFound)
		build.comptime.jitBackendRoot = build.tower.levels[build.tower.jitBackend].root;
	return build.tower.failed || (doir.tower.bindSites(build.tower, *build.activeEngine.store) && addLevels(build, sharedBase) && stampBoundQueries(build));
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

private struct BackendsSelection {
	fp.string.String path;
	bool usedBuiltinRegistry;
}

// The backends file for the file at `path`: the one its first line names after `backends:`, or `builtin.doir`; owned, null on refusal.
private BackendsSelection backendsPath(const Prelude prelude, const(char)[] path, const(char)[] text) {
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
		if (fp.string.concatenate(joined, path[0 .. directory]) && fp.string.concatenate(joined, named)) return BackendsSelection(joined, false);
	} else if (fp.string.concatenate(joined, prelude.directory) && fp.string.concatenate(joined, "builtin.doir")) {
		return BackendsSelection(joined, true);
	}
	fp.string.free(joined);
	return BackendsSelection.init;
}

// bounded: `doir.core.limits.maxNesting + 2`
private bool subjectHasLanguageBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId block, size_t depth = 0) {
	if (block == ecrs.registry.invalidEntity || depth >= doir.core.limits.maxNesting + 2) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return false;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(store, entity)) return true;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)
			&& subjectHasLanguageBlock(store, entity, depth + 1))
			return true;
	}
	return false;
}

private bool inheritBuiltinFrontends(ref Build build, const Prelude prelude, ecrs.registry.EntityId backendsRoot) {
	auto store = build.activeEngine.store;
	auto strings = build.activeStrings;
	auto builtinPath = fp.string.joined(prelude.directory, "builtin.doir");
	if (builtinPath.isNull) return false;
	scope(exit) fp.string.free(builtinPath.get);
	const readBuiltin = build.semantics.evaluation.readFile(fp.string.slice(builtinPath.get));
	if (readBuiltin.isNull) return true;
	auto builtinSrc = cast(fp.string.String) readBuiltin.get;
	scope(exit) fp.string.free(builtinSrc);
	immutable builtinRoot = doir.core.paste.appendText(build.semantics.evaluation, backendsRoot, fp.string.slice(builtinPath.get), fp.string.slice(builtinSrc));
	if (builtinRoot == ecrs.registry.invalidEntity) return false;
	if (hasSyntaxErrors(build)) return true;
	BuiltinScan scan;
	scan.dropOverlayTargetsNamespace = true;
	scan.dropOverlayHosts = true;
	scope(exit) {
		fp.dynarray.free(scan.targets);
		fp.dynarray.free(scan.frontends);
	}
	if (!collectBuiltinTargetsInBlock(*store, *strings, backendsRoot, backendsRoot, builtinRoot, scan)) return false;
	scanSubjectTargetUsage(*store, *strings, build.subject, true, scan);
	foreach (ref target; fp.dynarray.slice(scan.targets))
		target.keep = !target.fromOverlay;
	if (!pruneBuiltinBlock(*store, *strings, backendsRoot, backendsRoot, builtinRoot, scan)) return false;
	return doir.core.paste.pasteFiles(build.semantics.evaluation, backendsRoot);
}

private bool prepareCommittedBackends(ref Build build, const Prelude prelude, ecrs.registry.EntityId backendsRoot, bool sharedBase) {
	if (backendsRoot == ecrs.registry.invalidEntity) return true;
	if (build.usingBuiltinRegistry) return prepareBuiltinRegistry(build, prelude, backendsRoot, sharedBase);
	if (!sharedBase && build.subject != ecrs.registry.invalidEntity && prelude.directory.length > 0
		&& subjectHasLanguageBlock(*build.activeEngine.store, build.subject))
		return inheritBuiltinFrontends(build, prelude, backendsRoot);
	return true;
}

private struct BuiltinTarget {
	ecrs.registry.EntityId declaration = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId namespaceEntity = ecrs.registry.invalidEntity;
	const(char)[] levelName;
	const(char)[] namespaceName;
	bool fromOverlay;
	bool keep;
}

private struct BuiltinFrontend {
	ecrs.registry.EntityId bindEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId namespaceEntity = ecrs.registry.invalidEntity;
	const(char)[] languageName;
	const(char)[] namespaceName;
	const(char)[] extension;
	bool keep;
}

private struct BuiltinScan {
	fp.dynarray.DynamicArray!BuiltinTarget targets;
	fp.dynarray.DynamicArray!BuiltinFrontend frontends;
	size_t baseHostCount = 0;
	const(char)[] baseHostName;
	size_t overlayHostCount = 0;
	const(char)[] overlayHostName;
	size_t subjectHostCount = 0;
	const(char)[] subjectHostName;
	bool subjectHasBundle = false;
	bool subjectHasBuildRequest = false;
	bool subjectDeclaresTarget = false;
	bool subjectUsesHostAlias = false;
	bool keepAllFrontends = false;
	size_t winningHostIdx = fp.pointer.notFound;
	size_t activeHostIdx = fp.pointer.notFound;
	bool dropBaseHosts = false;
	bool dropOverlayHosts = false;
	bool dropOverlayTargetsNamespace = false;
	bool needFallbackHostRewrite = false;
	bool rewroteFallbackHost = false;
}

// Appends any optional user `builtin.doir` overlay, prunes inactive registered targets before pasting, and pastes active target files; false on refusal.
private bool prepareBuiltinRegistry(ref Build build, const Prelude prelude, ecrs.registry.EntityId backendsRoot, bool sharedBase) {
	ecrs.registry.EntityId overlayRoot = ecrs.registry.invalidEntity;
	if (prelude.builtinOverlay.length > 0) {
		const readOverlay = build.semantics.evaluation.readFile(prelude.builtinOverlay);
		if (readOverlay.isNull) {
			build.unreadable = true;
			auto message = fp.string.joined("cannot read builtin overlay `", prelude.builtinOverlay, "`");
			if (message.isNull) return false;
			scope(exit) fp.string.free(message.get);
			return doir.core.evaluation.report(build.semantics.evaluation, ecrs.registry.invalidEntity, diagnose.Kind.error, fp.string.slice(message.get), "check $DOIR_BUILTIN or remove the broken overlay file");
		}
		auto overlayText = cast(fp.string.String) readOverlay.get;
		scope(exit) fp.string.free(overlayText);
		overlayRoot = doir.core.paste.appendText(build.semantics.evaluation, backendsRoot, prelude.builtinOverlay, fp.string.slice(overlayText));
		if (overlayRoot == ecrs.registry.invalidEntity) return false;
		if (hasSyntaxErrors(build)) return true;
	}
	if (!pruneUnusedBuiltinTargets(build, backendsRoot, overlayRoot, sharedBase)) return false;
	return doir.core.paste.pasteFiles(build.semantics.evaluation, backendsRoot);
}

private bool isFromOverlay(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId overlayRoot) {
	if (overlayRoot == ecrs.registry.invalidEntity) return false;
	ecrs.registry.EntityId cursor = entity;
	foreach (_; 0 .. 64) {
		if (const pasted = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(store, cursor))
			if (pasted.root == overlayRoot) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) break;
		cursor = parent.parent;
	}
	return false;
}

// bounded: `doir.core.limits.maxNesting`, namespace nesting inside `builtin.doir`
private ecrs.registry.EntityId findNamespaceByName(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId block, const(char)[] wanted) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
		if (flags is null || (flags.flags & doir.core.components.ast.Flags.Namespace) == 0) continue;
		if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity))
			if (doir.core.strings.text(strings, named.value) == wanted) return entity;
		immutable nested = findNamespaceByName(store, strings, entity, wanted);
		if (nested != ecrs.registry.invalidEntity) return nested;
	}
	return ecrs.registry.invalidEntity;
}

private const(char)[] stripTargetQualifier(const(char)[] raw) {
	return fp.string.startsWith(raw, "targets.") ? raw["targets.".length .. $] : raw;
}

private size_t findBuiltinTarget(const(BuiltinTarget)[] targets, const(char)[] name) {
	const clean = stripTargetQualifier(name);
	foreach (index, ref target; targets)
		if (target.levelName == clean || target.namespaceName == clean) return index;
	return fp.pointer.notFound;
}

private bool matchesBuiltinTargetRef(const(char)[] text, ref const BuiltinTarget target) {
	if (fp.string.startsWith(text, "targets.")) {
		const rest = text["targets.".length .. $];
		if (rest == target.levelName) return true;
		if (rest.length > target.levelName.length && fp.string.startsWith(rest, target.levelName) && rest[target.levelName.length] == '.') return true;
	}
	if (text == target.namespaceName) return true;
	return text.length > target.namespaceName.length && fp.string.startsWith(text, target.namespaceName) && text[target.namespaceName.length] == '.';
}

// Resolves a string-literal declaration named `wanted` inside `block` or `registryRoot` before evaluation.
private const(char)[] resolveBuiltinString(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId registryRoot, ecrs.registry.EntityId block, const(char)[] wanted) {
	foreach (scopeBlock; [block, registryRoot]) {
		const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, scopeBlock);
		if (entries is null) continue;
		foreach (entity; fp.dynarray.slice(entries.related)) {
			const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity);
			if (named is null || doir.core.strings.text(strings, named.value) != wanted) continue;
			if (const constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(store, entity))
				if (constant.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
					return doir.core.strings.text(strings, constant.bytesValue);
		}
	}
	return null;
}

private const(char)[] firstDottedSegment(const(char)[] text) {
	size_t dot = 0;
	while (dot < text.length && text[dot] != '.') ++dot;
	return text[0 .. dot];
}

private bool equalAsciiLower(const(char)[] first, const(char)[] second) {
	if (first.length != second.length) return false;
	foreach (i; 0 .. first.length) {
		immutable firstUpper = first[i] >= 'A' && first[i] <= 'Z';
		immutable secondUpper = second[i] >= 'A' && second[i] <= 'Z';
		immutable leftChar = firstUpper ? cast(char) (first[i] + 32) : first[i];
		immutable rightChar = secondUpper ? cast(char) (second[i] + 32) : second[i];
		if (leftChar != rightChar) return false;
	}
	return true;
}

private size_t findBuiltinFrontend(const(BuiltinFrontend)[] frontends, const(char)[] language) {
	foreach (index, ref fe; frontends)
		if (fe.languageName == language) return index;
	return fp.pointer.notFound;
}

// bounded: `doir.core.limits.maxNesting`, namespace nesting inside `builtin.doir`
private bool collectBuiltinTargetsInBlock(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId registryRoot, ecrs.registry.EntityId block, ecrs.registry.EntityId overlayRoot, ref BuiltinScan scan) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return true;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity)) {
			const calleeName = doir.core.strings.text(strings, call.name);
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity);
			if (calleeName == "compiler.levels.make" && inputs !is null && fp.dynarray.size(inputs.names) == 1) {
				const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity);
				const levelName = named is null ? null : doir.core.strings.text(strings, named.value);
				const nsName = doir.core.strings.text(strings, inputs.names[0]);
				immutable nsEntity = findNamespaceByName(store, strings, registryRoot, nsName);
				if (levelName.length > 0 && nsEntity != ecrs.registry.invalidEntity) {
					if (!fp.dynarray.pushBack(scan.targets, BuiltinTarget(entity, nsEntity, levelName, nsName, isFromOverlay(store, entity, overlayRoot), false)))
						return false;
				}
			} else if (calleeName == "compiler.levels.set_host" && inputs !is null && fp.dynarray.size(inputs.names) == 1) {
				const hostArg = doir.core.strings.text(strings, inputs.names[0]);
				if (isFromOverlay(store, entity, overlayRoot)) {
					++scan.overlayHostCount;
					scan.overlayHostName = hostArg;
				} else {
					++scan.baseHostCount;
					scan.baseHostName = hostArg;
				}
			} else if ((calleeName == "compiler.levels.bind_peg_frontend" && inputs !is null && fp.dynarray.size(inputs.names) == 3)
				|| (calleeName == "compiler.levels.bind_frontend" && inputs !is null && fp.dynarray.size(inputs.names) == 2)) {
				immutable isPeg = calleeName == "compiler.levels.bind_peg_frontend";
				const langName = resolveBuiltinString(store, strings, registryRoot, block, doir.core.strings.text(strings, inputs.names[isPeg ? 0 : 1]));
				const lowerArg = doir.core.strings.text(strings, inputs.names[isPeg ? 2 : 0]);
				const nsName = firstDottedSegment(lowerArg);
				immutable nsEntity = findNamespaceByName(store, strings, registryRoot, nsName);
				if (langName.length > 0 && nsEntity != ecrs.registry.invalidEntity) {
					if (!fp.dynarray.pushBack(scan.frontends, BuiltinFrontend(entity, nsEntity, langName, nsName, null, scan.keepAllFrontends)))
						return false;
				}
			} else if (calleeName == "compiler.levels.bind_frontend_extension" && inputs !is null && fp.dynarray.size(inputs.names) == 2) {
				const extText = resolveBuiltinString(store, strings, registryRoot, block, doir.core.strings.text(strings, inputs.names[0]));
				const langName = resolveBuiltinString(store, strings, registryRoot, block, doir.core.strings.text(strings, inputs.names[1]));
				immutable feIdx = findBuiltinFrontend(fp.dynarray.slice(scan.frontends), langName);
				if (feIdx != fp.pointer.notFound && extText.length > 0)
					scan.frontends[feIdx].extension = extText;
			}
		}
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0)
			if (!collectBuiltinTargetsInBlock(store, strings, registryRoot, entity, overlayRoot, scan)) return false;
	}
	return true;
}

private void markNameReference(const(char)[] text, ref BuiltinScan scan) {
	if (text == "targets.host" || fp.string.startsWith(text, "targets.host.")) {
		scan.subjectUsesHostAlias = true;
		return;
	}
	if (text == "frontends" || fp.string.startsWith(text, "frontends.")) {
		foreach (ref fe; fp.dynarray.slice(scan.frontends)) fe.keep = true;
		return;
	}
	foreach (ref fe; fp.dynarray.slice(scan.frontends))
		if (text == fe.namespaceName || (text.length > fe.namespaceName.length && fp.string.startsWith(text, fe.namespaceName) && text[fe.namespaceName.length] == '.'))
			fe.keep = true;
	foreach (ref target; fp.dynarray.slice(scan.targets))
		if (matchesBuiltinTargetRef(text, target)) target.keep = true;
}

private void markLanguageBlockUsage(ref const doir.core.components.ast.LanguageBlock langBlock, ref const doir.core.strings.Strings strings, ref BuiltinScan scan) {
	const lang = doir.core.strings.text(strings, langBlock.languageName);
	foreach (ref fe; fp.dynarray.slice(scan.frontends)) {
		if (lang.length > 0 && lang[0] == '.') {
			if (fe.extension.length > 0 && equalAsciiLower(fe.extension, lang)) fe.keep = true;
		} else if (fe.languageName == lang) {
			fe.keep = true;
		}
	}
	const bodyText = doir.core.strings.text(strings, langBlock.bodyText);
	if (fp.string.find(bodyText, "targets.") != fp.pointer.notFound) {
		foreach (ref target; fp.dynarray.slice(scan.targets)) {
			auto needle = fp.string.joined("targets.", target.levelName);
			if (!needle.isNull) {
				scope(exit) fp.string.free(needle.get);
				if (fp.string.find(bodyText, fp.string.slice(needle.get)) != fp.pointer.notFound) target.keep = true;
			}
		}
	}
}

// bounded: `doir.core.limits.maxNesting`, AST block nesting inside `build.subject`
private void scanSubjectTargetUsage(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId block, bool levelScope, ref BuiltinScan scan) {
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (const langBlock = ecrs.context.findComponent!(doir.core.components.ast.LanguageBlock)(store, entity))
			markLanguageBlockUsage(*langBlock, strings, scan);
		if (const constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(store, entity)) {
			if (constant.kind == doir.core.components.ast.ConstantVal.Kind.bytes) {
				const text = doir.core.strings.text(strings, constant.bytesValue);
				foreach (ref fe; fp.dynarray.slice(scan.frontends)) {
					if (fe.extension.length > 0 && text.length >= fe.extension.length
						&& equalAsciiLower(text[$ - fe.extension.length .. $], fe.extension))
						fe.keep = true;
				}
			}
		}
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity)) {
			const calleeName = doir.core.strings.text(strings, call.name);
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity);
			if (levelScope && calleeName == "compiler.levels.set_host" && inputs !is null && fp.dynarray.size(inputs.names) == 1) {
				++scan.subjectHostCount;
				scan.subjectHostName = doir.core.strings.text(strings, inputs.names[0]);
				immutable targetIdx = findBuiltinTarget(fp.dynarray.slice(scan.targets), scan.subjectHostName);
				if (targetIdx != fp.pointer.notFound) scan.targets[targetIdx].keep = true;
			} else if (levelScope && calleeName == "compiler.levels.bundle") {
				scan.subjectHasBundle = true;
			} else if (levelScope && calleeName == "compiler.levels.lower_to" && inputs !is null && fp.dynarray.size(inputs.names) == 3
				&& doir.core.strings.text(strings, inputs.names[1]) == "compiler.levels.builtin") {
				scan.subjectDeclaresTarget = true;
			} else if (calleeName == "compiler.build.executable" || calleeName == "compiler.build.native_library" || calleeName == "compiler.build.object_file") {
				scan.subjectHasBuildRequest = true;
			}
			markNameReference(calleeName, scan);
			if (inputs !is null)
				foreach (argument; fp.dynarray.slice(inputs.names))
					markNameReference(doir.core.strings.text(strings, argument), scan);
		}
		if (const value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(store, entity))
			markNameReference(doir.core.strings.text(strings, value.name), scan);
		if (const aliased = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(store, entity))
			markNameReference(doir.core.strings.text(strings, aliased.name), scan);
		if (const typed = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(store, entity))
			markNameReference(doir.core.strings.text(strings, typed.name), scan);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) {
			const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
			immutable isNs = flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0;
			scanSubjectTargetUsage(store, strings, entity, levelScope && isNs, scan);
		}
	}
}

private void decideActiveBuiltinTargets(ref const Build build, bool sharedBase, ref BuiltinScan scan) {
	auto targets = fp.dynarray.slice(scan.targets);
	if (targets.length == 0) return;
	immutable baseIdx = scan.baseHostCount > 0 ? findBuiltinTarget(targets, scan.baseHostName) : 0;
	immutable overlayIdx = scan.overlayHostCount > 0
		? (stripTargetQualifier(scan.overlayHostName) == "host" ? baseIdx : findBuiltinTarget(targets, scan.overlayHostName))
		: fp.pointer.notFound;
	immutable defaultHostIdx = overlayIdx != fp.pointer.notFound ? overlayIdx : (baseIdx != fp.pointer.notFound ? baseIdx : 0);
	if (scan.subjectHostCount > 0) {
		scan.winningHostIdx = stripTargetQualifier(scan.subjectHostName) == "host" ? defaultHostIdx : findBuiltinTarget(targets, scan.subjectHostName);
		scan.dropBaseHosts = true;
		scan.dropOverlayHosts = true;
	} else if (scan.subjectHasBundle) {
		scan.winningHostIdx = defaultHostIdx;
		scan.dropBaseHosts = true;
		scan.dropOverlayHosts = true;
	} else if (scan.overlayHostCount > 0) {
		scan.winningHostIdx = defaultHostIdx;
		scan.dropBaseHosts = true;
	} else {
		scan.winningHostIdx = defaultHostIdx;
	}
	if (fp.string.size(build.explicitTargetName) > 0) {
		immutable chosen = findBuiltinTarget(targets, fp.string.slice(build.explicitTargetName));
		if (chosen != fp.pointer.notFound) {
			foreach (ref target; targets) target.keep = false;
			targets[chosen].keep = true;
			scan.activeHostIdx = chosen;
			scan.dropBaseHosts = true;
			scan.dropOverlayHosts = true;
			return;
		}
	}
	if (sharedBase || build.subject == ecrs.registry.invalidEntity) {
		if (scan.winningHostIdx != fp.pointer.notFound) targets[scan.winningHostIdx].keep = true;
	} else {
		if (scan.subjectUsesHostAlias && scan.winningHostIdx != fp.pointer.notFound)
			targets[scan.winningHostIdx].keep = true;
		size_t keptCount = 0;
		foreach (ref target; targets) {
			if (target.keep) ++keptCount;
		}
		if (!scan.subjectDeclaresTarget && !scan.subjectHasBundle && scan.winningHostIdx != fp.pointer.notFound) {
			if (!scan.subjectHasBuildRequest || keptCount == 0) targets[scan.winningHostIdx].keep = true;
		}
	}
	size_t finalKept = 0;
	foreach (index, ref target; targets) {
		if (!target.keep) continue;
		++finalKept;
		if (scan.activeHostIdx == fp.pointer.notFound) scan.activeHostIdx = index;
	}
	if (scan.winningHostIdx != fp.pointer.notFound && targets[scan.winningHostIdx].keep)
		scan.activeHostIdx = scan.winningHostIdx;
	if (finalKept >= 2 && !scan.subjectHasBundle && scan.subjectHostCount == 0
		&& (scan.winningHostIdx == fp.pointer.notFound || !targets[scan.winningHostIdx].keep)
		&& scan.activeHostIdx != fp.pointer.notFound) {
		scan.needFallbackHostRewrite = true;
	}
}

private bool isOverlayTargetsNamespace(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId entity, ecrs.registry.EntityId overlayRoot) {
	if (!isFromOverlay(store, entity, overlayRoot)) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Namespace) == 0) return false;
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity);
	return named !is null && doir.core.strings.text(strings, named.value) == "targets";
}

private bool shouldPruneBuiltinEntity(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId registryRoot, ecrs.registry.EntityId block, ecrs.registry.EntityId entity, ecrs.registry.EntityId overlayRoot, ref BuiltinScan scan) {
	if (scan.dropOverlayTargetsNamespace && isOverlayTargetsNamespace(store, strings, entity, overlayRoot)) return true;
	const targets = fp.dynarray.slice(scan.targets);
	foreach (ref target; targets)
		if (!target.keep && (entity == target.declaration || entity == target.namespaceEntity)) return true;
	const frontends = fp.dynarray.slice(scan.frontends);
	foreach (ref fe; frontends)
		if (!fe.keep && (entity == fe.bindEntity || entity == fe.namespaceEntity)) return true;
	const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity);
	if (call is null) return false;
	const calleeName = doir.core.strings.text(strings, call.name);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(store, entity);
	if ((calleeName == "compiler.levels.bind_frontend_extension" || calleeName == "compiler.levels.bind_frontend_formatter")
		&& inputs !is null && fp.dynarray.size(inputs.names) == 2) {
		immutable nameArgIdx = calleeName == "compiler.levels.bind_frontend_extension" ? 1 : 0;
		const langName = resolveBuiltinString(store, strings, registryRoot, block, doir.core.strings.text(strings, inputs.names[nameArgIdx]));
		immutable feIdx = findBuiltinFrontend(frontends, langName);
		if (feIdx != fp.pointer.notFound && !frontends[feIdx].keep) return true;
	}
	if (calleeName == "compiler.levels.lower_to" && inputs !is null && fp.dynarray.size(inputs.names) == 3) {
		immutable fromIdx = findBuiltinTarget(targets, doir.core.strings.text(strings, inputs.names[0]));
		immutable toIdx = findBuiltinTarget(targets, doir.core.strings.text(strings, inputs.names[1]));
		return (fromIdx != fp.pointer.notFound && !targets[fromIdx].keep) || (toIdx != fp.pointer.notFound && !targets[toIdx].keep);
	}
	if (calleeName == "compiler.levels.set_host" && inputs !is null && fp.dynarray.size(inputs.names) == 1) {
		immutable fromOverlay = isFromOverlay(store, entity, overlayRoot);
		if (fromOverlay ? scan.dropOverlayHosts : scan.dropBaseHosts) return true;
		immutable hostIdx = findBuiltinTarget(targets, doir.core.strings.text(strings, inputs.names[0]));
		if (hostIdx != fp.pointer.notFound && !targets[hostIdx].keep) {
			if (scan.needFallbackHostRewrite && !scan.rewroteFallbackHost && scan.activeHostIdx != fp.pointer.notFound) {
				auto targetName = fp.string.joined("targets.", targets[scan.activeHostIdx].levelName);
				if (!targetName.isNull) {
					scope(exit) fp.string.free(targetName.get);
					if (auto writableInputs = ecrs.context.findForWriting!(doir.core.components.ast.LookupFunctionInputs)(store, entity)) {
						writableInputs.names[0] = doir.core.strings.intern(strings, fp.string.slice(targetName.get));
						scan.rewroteFallbackHost = true;
						return false;
					}
				}
			}
			return true;
		}
	}
	return false;
}

// bounded: `doir.core.limits.maxNesting`, namespace nesting inside `builtin.doir`
private bool pruneBuiltinBlock(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId registryRoot, ecrs.registry.EntityId block, ecrs.registry.EntityId overlayRoot, ref BuiltinScan scan) {
	auto entries = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return true;
	size_t writeIndex = 0;
	foreach (readIndex; 0 .. fp.dynarray.size(entries.related)) {
		immutable entity = entries.related[readIndex];
		if (shouldPruneBuiltinEntity(store, strings, registryRoot, block, entity, overlayRoot, scan)) continue;
		entries.related[writeIndex++] = entity;
	}
	immutable removedCount = fp.dynarray.size(entries.related) - writeIndex;
	if (removedCount > 0) cast(void) fp.dynarray.removeLast(entries.related, removedCount);
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (scan.activeHostIdx != fp.pointer.notFound && ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(store, entity)) {
			if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity)) {
				if (doir.core.strings.text(strings, named.value) == "host") {
					auto qualified = fp.string.joined("targets.", scan.targets[scan.activeHostIdx].levelName);
					if (qualified.isNull) return false;
					scope(exit) fp.string.free(qualified.get);
					immutable interned = doir.core.strings.intern(strings, fp.string.slice(qualified.get));
					if (interned == doir.core.strings.unnamed) return false;
					if (!ecrs.context.setComponent!(doir.core.components.ast.LookupAlias)(store, entity, doir.core.components.ast.LookupAlias(interned)))
						return false;
				}
			}
		}
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0)
			if (!pruneBuiltinBlock(store, strings, registryRoot, entity, overlayRoot, scan)) return false;
	}
	return true;
}

private bool pruneUnusedBuiltinTargets(ref Build build, ecrs.registry.EntityId backendsRoot, ecrs.registry.EntityId overlayRoot, bool sharedBase) {
	auto store = build.activeEngine.store;
	auto strings = build.activeStrings;
	BuiltinScan scan;
	scan.keepAllFrontends = build.keepAllBuiltinFrontends;
	scope(exit) {
		fp.dynarray.free(scan.targets);
		fp.dynarray.free(scan.frontends);
	}
	if (!collectBuiltinTargetsInBlock(*store, *strings, backendsRoot, backendsRoot, overlayRoot, scan)) return false;
	if (fp.dynarray.size(scan.targets) == 0 && fp.dynarray.size(scan.frontends) == 0) return true;
	if (!sharedBase && build.subject != ecrs.registry.invalidEntity) {
		if (!expandBuiltinPegBlocks(build, build.subject)) return false;
		scanSubjectTargetUsage(*store, *strings, build.subject, true, scan);
	}
	decideActiveBuiltinTargets(build, sharedBase, scan);
	return pruneBuiltinBlock(*store, *strings, backendsRoot, backendsRoot, overlayRoot, scan);
}

private void saveBackendCacheWithStdStub(ref Build build, ecrs.registry.EntityId root, size_t replacedStdLevel, ecrs.registry.EntityId replacedStdStub) {
	auto evaluation = &build.semantics.evaluation;
	ecrs.registry.EntityId savedLoaded = ecrs.registry.invalidEntity;
	if (replacedStdStub != ecrs.registry.invalidEntity && replacedStdLevel < fp.dynarray.size(evaluation.levels)) {
		savedLoaded = evaluation.levels[replacedStdLevel];
		evaluation.levels[replacedStdLevel] = replacedStdStub;
	}
	scope(exit) {
		if (savedLoaded != ecrs.registry.invalidEntity)
			evaluation.levels[replacedStdLevel] = savedLoaded;
	}
	cast(void) doir.module_cache.saveBackendCache(build.moduleCache, *evaluation, build.emission, build.emit.core, root, fp.string.slice(build.backendsPathOwned), fp.string.slice(build.backendsTextOwned), build.builtinDefinesHash);
}

// Evaluates, checks, freezes, and caches every level below `skipIndex` (lowest first).
private void evaluateAndFreezeLowerLevels(ref Build build, size_t skipIndex, bool runChecks) {
	auto evaluation = &build.semantics.evaluation;
	immutable levelCount = fp.dynarray.size(evaluation.levels);
	size_t replacedStdLevel = fp.pointer.notFound;
	ecrs.registry.EntityId replacedStdStub = ecrs.registry.invalidEntity;
	foreach_reverse (i; 0 .. levelCount) {
		if (i == skipIndex || doir.semantics.isFrozen(build.semantics, i)) continue;
		immutable root = evaluation.levels[i];
		version(DoirPhaseProfile) { static import bc.thread; immutable tl0 = bc.thread.monotonicNanoseconds(); }
		if (build.backendsFromCache && root == build.backendsRoot) continue;
		if (build.standardFromCache && root == standardRoot(build)) {
			replacedStdLevel = i;
			replacedStdStub = root;
			if (!loadCachedStandard(build, i)) evaluation.refused = true;
			version(DoirPhaseProfile) cast(void) fp.io.print(fp.io.Console.error, "[PROF] level ", i, " (cached std): ", (bc.thread.monotonicNanoseconds() - tl0) / 1_000_000, "ms\n");
			continue;
		}
		if (doir.core.evaluation.fileOf(*evaluation, root) is null) continue;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(*evaluation, root);
		if (root == build.backendsRoot && build.tower.host < fp.dynarray.size(build.tower.levels))
			syncTargetPointerBits(build, build.tower.levels[build.tower.host].root);
		version(DoirPhaseProfile) {
			const fileInfo = doir.core.evaluation.fileOf(*evaluation, root);
			cast(void) fp.io.print(fp.io.Console.error, "[PROF] level ", i, " (", fileInfo !is null ? fp.string.slice(fileInfo.path) : "?", "): ", (bc.thread.monotonicNanoseconds() - tl0) / 1_000_000, "ms\n");
		}
	}
	if (runChecks && !evaluation.refused && !reportedError(build))
		if (!runChecksForEvaluated(build, false)) evaluation.refused = true;
	immutable freezeCount = fp.dynarray.size(evaluation.levels);
	foreach_reverse (i; 0 .. freezeCount) {
		if (i == skipIndex || doir.semantics.isFrozen(build.semantics, i)) continue;
		immutable root = evaluation.levels[i];
		if (!doir.semantics.freezeLevel(build.semantics, i)) evaluation.refused = true;
		if (!build.backendsFromCache && root == build.backendsRoot && doir.module_cache.isEnabled(build.moduleCache) && fp.dynarray.size(build.tower.targets) <= 1 && !build.keepAllBuiltinFrontends && fp.dynarray.size(build.tower.frontends) == 0 && !reportedError(build))
			saveBackendCacheWithStdStub(build, root, replacedStdLevel, replacedStdStub);
		if (!build.standardFromCache && root == standardRoot(build) && evaluation.targetPointerBits == 64 && doir.module_cache.isEnabled(build.moduleCache) && fp.dynarray.size(build.tower.targets) <= 1 && !reportedError(build))
			cast(void) doir.module_cache.saveStandardCache(build.moduleCache, *evaluation, root, fp.string.slice(build.standardPath), fp.string.slice(build.standardText));
	}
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

// The text of an edge's pass list, a string literal its `passes` declaration is bound to; empty if it is none.
private const(char)[] passesOf(ref Build build, ref const doir.tower.Edge edge) {
	if (edge.passes == ecrs.registry.invalidEntity) return null;
	const value = doir.core.folding.valueOf(build.semantics.evaluation, edge.passes);
	if (value.isNull || value.get.kind != doir.core.components.semantics.ComptimeKind.bytes) return null;
	return doir.core.strings.text(*build.activeStrings, doir.core.strings.StringId(cast(uint) value.get.bits));
}

// Walks every declared lowering edge from `program` down through `target` onto `builtin` (`L-Lower`), executing each edge's schedule through `doir.passes.runSchedule`.
private doir.core.lowering.Lowered runDescentPipeline(ref Build build, ref doir.query.QueryEngine engine, ecrs.registry.EntityId program, ecrs.registry.EntityId target) {
	auto evaluation = &build.semantics.evaluation;
	if (!ensurePassRegistry(build)) {
		evaluation.refused = true;
		return doir.core.lowering.Lowered.failed;
	}
	immutable programLevel = doir.tower.levelOfRoot(build.tower, program);
	immutable targetLevel = doir.tower.levelOfRoot(build.tower, target);
	if (programLevel == fp.pointer.notFound || targetLevel == fp.pointer.notFound) return doir.core.lowering.Lowered.done;
	fp.dynarray.DynamicArray!size_t pathEdges;
	scope(exit) fp.dynarray.free(pathEdges);
	if (!doir.tower.descentPath(build.tower, programLevel, targetLevel, pathEdges)) {
		evaluation.refused = true;
		return doir.core.lowering.Lowered.failed;
	}
	doir.emit.EmitPipeline pipeline;
	pipeline.state = &build.emit;
	pipeline.emission = activeEmissionOf(build);
	pipeline.jitImage = &build.jitImage;
	pipeline.jitResolver = build.jitResolver;
	pipeline.jitResolverContext = build.jitResolverContext;
	scope(exit) doir.emit.free(pipeline);
	immutable resolvedTargetIdx = doir.tower.targetIndexOf(build.tower, target);
	doir.passes.PassContext context;
	context.engine = &engine;
	context.evaluation = evaluation;
	context.tower = &build.tower;
	context.registry = &build.passes;
	context.comptime = &build.comptime;
	context.driver = &pipeline;
	context.program = program;
	context.target = target;
	context.activeRoot = program;
	context.targetIndex = resolvedTargetIdx == fp.pointer.notFound ? 0 : resolvedTargetIdx;
	const edges = fp.dynarray.slice(build.tower.edges);
	foreach (edgeIndex; fp.dynarray.slice(pathEdges)) {
		const edge = &edges[edgeIndex];
		immutable useExplicitStd = edge.from == build.tower.standard && fp.string.size(build.explicitStdSchedule) > 0;
		if (!edge.explicit && !useExplicitStd) continue;
		const schedule = useExplicitStd ? fp.string.slice(build.explicitStdSchedule) : passesOf(build, *edge);
		context.edgeSite = edge.site != ecrs.registry.invalidEntity ? edge.site : target;
		context.fromLevel = edge.from;
		context.toLevel = edge.to;
		context.hasRuntimeCode = edge.from != build.tower.standard
			|| doir.emit.hasTopLevelRuntime(*evaluation, program)
			|| build.emit.exportedEntries.length > 0;
		bool changed;
		changed = false;
		immutable outcome = doir.passes.runSchedule(build.passes, context, schedule, changed);
		if (outcome == doir.passes.PassOutcome.pending) return doir.core.lowering.Lowered.pending;
		if (outcome == doir.passes.PassOutcome.failed) return doir.core.lowering.Lowered.failed;
		if (evaluation.verifyPasses && !verifyDescentEdge(*evaluation, context))
			return doir.core.lowering.Lowered.failed;
	}
	return doir.core.lowering.Lowered.done;
}

private struct EdgeRetiredState {
	const(ecrs.context.Context)* store = null;
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
}

private bool isEdgeEntityRetired(const(void)* rawContext, ecrs.registry.EntityId entity) @trusted {
	const state = cast(const(EdgeRetiredState)*) rawContext;
	if (state is null || state.store is null || state.target == ecrs.registry.invalidEntity) return false;
	const lowered = ecrs.context.findComponent!(doir.components.lowering.Lowered)(*state.store, entity);
	if (lowered is null) return false;
	foreach (ref item; fp.dynarray.slice(lowered.entries))
		if (item.effect.related[0] == state.target) return true;
	return false;
}

private bool verifyDescentEdge(ref doir.core.evaluation.Evaluation evaluation, ref const doir.passes.PassContext context) @trusted {
	const retired = EdgeRetiredState(evaluation.store, context.target);
	doir.core.verify.VerifyOptions opts;
	opts.site = context.edgeSite;
	opts.passName = "L-Lower";
	opts.targetIndex = cast(uint) context.targetIndex;
	if (context.target != ecrs.registry.invalidEntity) {
		opts.isRetired = &isEdgeEntityRetired;
		opts.retiredContext = &retired;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) roots;
	scope(exit) fp.dynarray.free(roots);
	if (!fp.dynarray.pushBack(roots, context.activeRoot)) {
		evaluation.refused = true;
		return false;
	}
	foreach (loweredRoot; context.loweredRoots) {
		if (!fp.dynarray.pushBack(roots, loweredRoot)) {
			evaluation.refused = true;
			return false;
		}
	}
	return doir.core.verify.verifyScopes(evaluation, fp.dynarray.slice(roots), opts);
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
	if (!build.activeEngine.trackDependencies) return true;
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
		if (doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.related[0])) == fp.pointer.notFound) continue;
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
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.semantics.IndexBlock))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.block)) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.semantics.CheckBlockTerm))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.related[0])) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!CheckEntity)(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.related[1])) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!(doir.testing.RunComptimeTest))(*store, owner))
		return doir.core.evaluation.levelOf(build.semantics.evaluation, fileRootOf(build, key.key.related[0])) != fp.pointer.notFound;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!LibraryQuery)(*store, owner)) {
		immutable routineRoot = fileRootOf(build, key.key.routine.related[0]);
		if (doir.core.evaluation.levelOf(build.semantics.evaluation, routineRoot) != fp.pointer.notFound) return true;
		foreach (ref imported; fp.dynarray.slice(build.semantics.evaluation.imports))
			if (imported.root == routineRoot) return true;
		return false;
	}
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!LowerProgram)(*store, owner))
		return key.key.related[0] == build.subject;
	if (auto key = ecrs.context.findComponent!(doir.components.query.QueryKey!LowerForJit)(*store, owner))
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

/// Copies what every query reported into the build's diagnostics, in the order the queries were first demanded; false on refusal.
///
/// Params:
///   build = Active build whose query diagnostics should be gathered.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, Prelude.init, "a.doir", "x : std.u8 = 1\n"));
/// assert(gatherDiagnostics(build));
/// ---
package(doir) bool gatherDiagnostics(ref Build build) {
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

// Populates `build.passes` once with compiler checks and tower `bind_pass` functions (including any bound inside imported modules); false on allocation refusal.
private bool ensurePassRegistry(ref Build build) {
	if (!scanImportedModuleBindings(build)) return false;
	if (build.passesReady) return true;
	if (!doir.passes.registerBuiltinChecks(build.passes)
		|| !doir.emit.registerCompilerPasses(build.passes)
		|| !doir.passes.registerBoundPasses(build.passes, build.tower, *build.activeStrings))
		return false;
	build.passesReady = true;
	return true;
}

private bool scanImportedModuleBindings(ref Build build) {
	auto evaluation = &build.semantics.evaluation;
	immutable beforePasses = fp.dynarray.size(build.tower.bound);
	immutable beforeQueries = fp.dynarray.size(build.tower.boundQueries);
	immutable beforeFrontends = fp.dynarray.size(build.tower.frontends);
	immutable beforeExts = fp.dynarray.size(build.tower.frontendExtensions);
	foreach (ref imported; fp.dynarray.slice(evaluation.imports)) {
		if (!doir.tower.scanCachedBoundPasses(build.tower, *evaluation, imported.root, imported.level, doir.tower.BindingSource.imported))
			return false;
	}
	if (fp.dynarray.size(build.tower.bound) != beforePasses) build.passesReady = false;
	if (fp.dynarray.size(build.tower.frontends) != beforeFrontends || fp.dynarray.size(build.tower.frontendExtensions) != beforeExts)
		build.frontendsReady = false;
	if (fp.dynarray.size(build.tower.boundQueries) != beforeQueries && !stampBoundQueries(build))
		return false;
	return true;
}

/// Populates `build.frontends` from `build.tower` declarations without disturbing pre-registered C-API native host frontends.
package(doir) bool syncFrontendsFromTower(ref Build build) {
	if (build.frontendsReady) return true;
	if (!doir.frontend.registerBuiltinPegFrontend(build.frontends)) return false;
	auto strings = build.activeStrings;
	foreach (ref fe; fp.dynarray.slice(build.tower.frontends)) {
		const lang = doir.core.strings.text(*strings, fe.name);
		if (fe.isPeg) {
			const peg = doir.core.strings.text(*strings, fe.pegSource);
			if (!doir.frontend.registerPegFrontend(build.frontends, lang, peg, fe.lowerFn, fe.site)) return false;
		} else {
			if (!doir.frontend.registerRawFrontend(build.frontends, lang, fe.lowerFn, fe.site)) return false;
		}
	}
	foreach (ref ext; fp.dynarray.slice(build.tower.frontendExtensions)) {
		if (!doir.frontend.registerExtension(build.frontends, doir.core.strings.text(*strings, ext.extension), doir.core.strings.text(*strings, ext.language), ext.site))
			return false;
	}
	foreach (ref formatter; fp.dynarray.slice(build.tower.frontendFormatters))
		cast(void) doir.frontend.registerFormatter(build.frontends, doir.core.strings.text(*strings, formatter.language), formatter.formatFn);
	build.frontendsReady = true;
	return true;
}

// bounded: `doir.core.limits.maxNesting`, AST block nesting depth
private ecrs.registry.EntityId findNextLanguageBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId block, ref ecrs.registry.EntityId enclosingOut, size_t depth = 0) {
	if (depth >= doir.core.limits.maxNesting) return ecrs.registry.invalidEntity;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(store, entity)) {
			enclosingOut = block;
			return entity;
		}
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) {
			immutable nested = findNextLanguageBlock(store, entity, enclosingOut, depth + 1);
			if (nested != ecrs.registry.invalidEntity) return nested;
		}
	}
	return ecrs.registry.invalidEntity;
}

private doir.frontend.SourceOrigin originOfLanguageBlock(ref const Build build, ecrs.registry.EntityId langEntity, uint bodyOffset) {
	doir.frontend.SourceOrigin origin;
	origin.baseByteOffset = bodyOffset;
	const file = doir.core.evaluation.fileOf(build.semantics.evaluation, fileRootOf(build, langEntity));
	if (file is null) return origin;
	origin.file = fp.string.slice(file.path);
	const text = fp.string.slice(file.text);
	immutable limit = bodyOffset <= text.length ? bodyOffset : text.length;
	uint line = 1;
	uint col = 1;
	foreach (character; text[0 .. limit]) {
		if (character == '\n') {
			++line;
			col = 1;
		} else {
			++col;
		}
	}
	origin.baseLine = line;
	origin.baseColumn = col;
	return origin;
}

private void detachLanguageBlock(ref ecrs.context.Context store, ecrs.registry.EntityId enclosingBlock, ecrs.registry.EntityId langEntity) {
	if (auto block = ecrs.context.findForWriting!(doir.core.components.ast.Block)(store, enclosingBlock)) {
		auto items = fp.dynarray.slice(block.related);
		foreach (i, item; items) {
			if (item != langEntity) continue;
			foreach (j; i + 1 .. items.length) block.related[j - 1] = block.related[j];
			cast(void) fp.dynarray.removeLast(block.related, 1);
			break;
		}
	}
	cast(void) ecrs.context.removeComponent!(doir.core.components.ast.LanguageBlock)(store, langEntity);
	cast(void) ecrs.context.removeComponent!(doir.core.components.ast.Parent)(store, langEntity);
}

private bool runPegFrontendBlock(ref Build build, ref doir.frontend.FrontendEntry entry, ecrs.registry.EntityId enclosingBlock, ecrs.registry.EntityId langEntity, const(char)[] bodyText, doir.frontend.SourceOrigin origin) {
	auto evaluation = &build.semantics.evaluation;
	auto store = build.activeEngine.store;
	if (!demand(build, entry.lowerFn, true)) return !evaluation.refused;
	if (!doir.frontend.ensureCompiled(entry)) {
		const errText = fp.string.size(entry.compileError) > 0 ? fp.string.slice(entry.compileError) : "invalid PEG grammar";
		auto message = fp.string.joined("I-Language: failed to compile PEG grammar for `", fp.string.slice(entry.name), "`: ", errText);
		if (message.isNull) return false;
		scope(exit) fp.string.free(message.get);
		immutable reportSite = entry.site != ecrs.registry.invalidEntity ? entry.site : langEntity;
		return doir.core.evaluation.report(*evaluation, reportSite, diagnose.Kind.error, fp.string.slice(message.get), "fix the PEG grammar passed to compiler.levels.bind_peg_frontend");
	}
	immutable parsed = doir.frontend.parseIntoFrontendEcrs(entry, *store, *build.activeStrings, bodyText, origin);
	if (!parsed.ok || parsed.root == ecrs.registry.invalidEntity) return false;
	scope(exit) doir.frontend.removeCstSubtree(*store, parsed.root);
	if (parsed.errorCount > 0)
		cast(void) doir.frontend.reportCstDiagnosticsToEvaluation(*evaluation, parsed.root, langEntity);
	doir.core.components.semantics.Comptime[3] arguments = [
		doir.core.components.semantics.Comptime([parsed.root], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([enclosingBlock], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([langEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	doir.core.components.semantics.Comptime ignored;
	immutable savedTimeout = build.comptime.timeout;
	if (savedTimeout <= 0.0) build.comptime.timeout = 30.0;
	scope(exit) build.comptime.timeout = savedTimeout;
	cast(void) doir.comptime.evaluate(build.comptime, *evaluation, langEntity, entry.lowerFn, arguments[], ignored, doir.comptime.FailurePolicy.reportErrors);
	return !evaluation.refused;
}

// bounded: `doir.core.limits.maxNesting`, AST block nesting depth
private ecrs.registry.EntityId findNextBuiltinPegBlock(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId block, ref ecrs.registry.EntityId enclosingOut, size_t depth = 0) {
	if (depth >= doir.core.limits.maxNesting) return ecrs.registry.invalidEntity;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (const lb = ecrs.context.findComponent!(doir.core.components.ast.LanguageBlock)(store, entity)) {
			const lang = doir.core.strings.text(strings, lb.languageName);
			if (lang == "peg" || lang == ".peg") {
				enclosingOut = block;
				return entity;
			}
		}
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) {
			immutable nested = findNextBuiltinPegBlock(store, strings, entity, enclosingOut, depth + 1);
			if (nested != ecrs.registry.invalidEntity) return nested;
		}
	}
	return ecrs.registry.invalidEntity;
}

/// Expands built-in `language "peg"` / `.peg` blocks inside `root` ahead of tower scanning so `source` and `bind_frontend` are immediately visible to `doir.tower` (`I-Language`, Wave D).
package(doir) bool expandBuiltinPegBlocks(ref Build build, ecrs.registry.EntityId root) {
	auto store = build.activeEngine.store;
	auto engine = build.activeEngine;
	enum size_t maxPegRounds = 64;
	foreach (round; 0 .. maxPegRounds) {
		ecrs.registry.EntityId enclosingBlock = ecrs.registry.invalidEntity;
		immutable langEntity = findNextBuiltinPegBlock(*store, *build.activeStrings, root, enclosingBlock);
		if (langEntity == ecrs.registry.invalidEntity) return true;
		immutable langBlock = ecrs.context.getComponent!(doir.core.components.ast.LanguageBlock)(*store, langEntity);
		const bodyText = doir.core.strings.text(*build.activeStrings, langBlock.bodyText);
		const origin = originOfLanguageBlock(build, langEntity, langBlock.bodyStartByte);
		if (!doir.peg_frontend.expandPegBlock(build.semantics.evaluation, enclosingBlock, langEntity, bodyText, origin))
			return false;
		detachLanguageBlock(*store, enclosingBlock, langEntity);
		if (!engine.trackDependencies) {
			++build.semantics.evaluation.nameIndexEpoch;
		} else if (doir.query.runsNoQuery(*engine)) {
			doir.query.beginRevision(*engine);
			if (!doir.query.markChanged(*engine, enclosingBlock)) return false;
			build.comptime.cachedRevision = engine.revision;
		}
	}
	return true;
}

private bool runFrontendOnBlock(ref Build build, ref doir.frontend.FrontendEntry entry, ecrs.registry.EntityId enclosingBlock, ecrs.registry.EntityId langEntity, ref const doir.core.components.ast.LanguageBlock langBlock) @trusted {
	auto evaluation = &build.semantics.evaluation;
	const bodyText = doir.core.strings.text(*build.activeStrings, langBlock.bodyText);
	const origin = originOfLanguageBlock(build, langEntity, langBlock.bodyStartByte);
	immutable savedRewrite = evaluation.rewriteRoot;
	evaluation.rewriteRoot = enclosingBlock;
	scope(exit) evaluation.rewriteRoot = savedRewrite;

	if (entry.kind == doir.frontend.FrontendKind.builtinPeg)
		return doir.peg_frontend.expandPegBlock(*evaluation, enclosingBlock, langEntity, bodyText, origin);
	if (entry.kind == doir.frontend.FrontendKind.peg)
		return runPegFrontendBlock(build, entry, enclosingBlock, langEntity, bodyText, origin);
	if (entry.kind == doir.frontend.FrontendKind.rawBytes) {
		if (!demand(build, entry.lowerFn, true)) return !evaluation.refused;
		doir.core.components.semantics.Comptime[4] arguments = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], langBlock.bodyText.value, doir.core.components.semantics.ComptimeKind.bytes),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], bodyText.length, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([enclosingBlock], 0, doir.core.components.semantics.ComptimeKind.entity),
			doir.core.components.semantics.Comptime([langEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
		];
		doir.core.components.semantics.Comptime ignored;
		immutable savedTimeout = build.comptime.timeout;
		if (savedTimeout <= 0.0) build.comptime.timeout = 30.0;
		scope(exit) build.comptime.timeout = savedTimeout;
		cast(void) doir.comptime.evaluate(build.comptime, *evaluation, langEntity, entry.lowerFn, arguments[], ignored, doir.comptime.FailurePolicy.reportErrors);
		return !evaluation.refused;
	}
	if (entry.nativeCallback is null) return true;
	fp.string.String pathZ;
	scope(exit) fp.string.free(pathZ);
	if (!fp.string.concatenate(pathZ, origin.file) || !fp.string.concatenate(pathZ, "\0")) return false;
	immutable beforeDiag = fp.dynarray.size(evaluation.diagnostics);
	void* hostCtx = build.nativeFrontendContext !is null ? build.nativeFrontendContext : cast(void*) evaluation;
	immutable status = entry.nativeCallback(entry.nativeUserData, hostCtx, bodyText.ptr, bodyText.length, pathZ.ptr, origin.baseByteOffset, origin.baseLine, origin.baseColumn, enclosingBlock, langEntity);
	if (status != 0 && fp.dynarray.size(evaluation.diagnostics) == beforeDiag) {
		auto message = fp.string.joined("I-Language: native frontend `", fp.string.slice(entry.name), "` failed to lower foreign block");
		if (message.isNull) return false;
		scope(exit) fp.string.free(message.get);
		return doir.core.evaluation.report(*evaluation, langEntity, diagnose.Kind.error, fp.string.slice(message.get), "check the foreign-language source inside this block");
	}
	return !evaluation.refused;
}

private bool reportUnknownFrontend(ref Build build, ecrs.registry.EntityId langEntity, const(char)[] langText) {
	const isExt = langText.length > 0 && langText[0] == '.';
	auto message = isExt
		? fp.string.joined("I-Language: no frontend registered for file extension `", langText, "`")
		: fp.string.joined("I-Language: unknown language `", langText, "` has no registered frontend");
	if (message.isNull) return false;
	scope(exit) fp.string.free(message.get);
	return doir.core.evaluation.report(build.semantics.evaluation, langEntity, diagnose.Kind.error, fp.string.slice(message.get), "register a frontend with compiler.levels.bind_frontend, compiler.levels.bind_peg_frontend, or compiler.levels.bind_frontend_extension");
}

/// Expands every `LanguageBlock` inside `root` before semantic evaluation (`I-Language`); false only on allocation refusal.
package(doir) bool expandLanguageBlocks(ref Build build, ecrs.registry.EntityId root) {
	if (!scanImportedModuleBindings(build) || !syncFrontendsFromTower(build)) return false;
	auto store = build.activeEngine.store;
	auto engine = build.activeEngine;
	enum size_t maxExpansionRounds = 64;
	foreach (round; 0 .. maxExpansionRounds) {
		ecrs.registry.EntityId enclosingBlock = ecrs.registry.invalidEntity;
		immutable langEntity = findNextLanguageBlock(*store, root, enclosingBlock);
		if (langEntity == ecrs.registry.invalidEntity) return true;
		immutable langBlock = ecrs.context.getComponent!(doir.core.components.ast.LanguageBlock)(*store, langEntity);
		const langText = doir.core.strings.text(*build.activeStrings, langBlock.languageName);
		auto entry = (langText.length > 0 && langText[0] == '.')
			? doir.frontend.findFrontendForPath(build.frontends, langText)
			: doir.frontend.findFrontend(build.frontends, langText);
		if (entry is null) {
			immutable ok = reportUnknownFrontend(build, langEntity, langText);
			detachLanguageBlock(*store, enclosingBlock, langEntity);
			if (!ok) return false;
			continue;
		}
		if (!runFrontendOnBlock(build, *entry, enclosingBlock, langEntity, langBlock)) return false;
		detachLanguageBlock(*store, enclosingBlock, langEntity);
		if (!engine.trackDependencies) {
			++build.semantics.evaluation.nameIndexEpoch;
		} else if (doir.query.runsNoQuery(*engine)) {
			doir.query.beginRevision(*engine);
			if (!doir.query.markChanged(*engine, enclosingBlock)) return false;
			build.comptime.cachedRevision = engine.revision;
		}
	}
	return doir.core.evaluation.report(build.semantics.evaluation, root, diagnose.Kind.error, "I-Language: language block expansion exceeded the maximum nesting limit", "avoid frontends that emit unbounded nested language blocks");
}

private bool stampBoundQueries(ref Build build) {
	auto store = build.activeEngine.store;
	foreach (ref item; fp.dynarray.slice(build.tower.boundQueries)) {
		if (item.subject == ecrs.registry.invalidEntity) continue;
		if (!ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*store, item.subject)
			&& ecrs.context.addComponent!(doir.core.components.types.BoundQuery)(*store, item.subject) is null)
			return false;
	}
	return true;
}

private bool comptimeValueEqual(ref const doir.core.components.semantics.Comptime first, ref const doir.core.components.semantics.Comptime second) {
	return first.kind == second.kind && first.bits == second.bits && first.entity == second.entity;
}

// wrapper: `DemandHooks.evalBoundQuery` callback dispatching `compiler.levels.bind_query` calls through memoized `LibraryQuery`
private doir.core.host.HookResult evalBoundQueryCallback(void* rawContext, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto build = cast(Build*) rawContext;
	if (build is null || build.activeEngine is null || result is null) return doir.core.host.HookResult.failed;
	if (count > maxLibraryQueryArgs) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "Q-Library: bound query call passes more arguments than supported", "pass at most eight arguments to a bound query");
		return doir.core.host.HookResult.failed;
	}
	LibraryQueryKey key;
	key.routine = ecrs.relation.Relation!1([routine]);
	key.argCount = count;
	foreach (i; 0 .. count) key.arguments[i] = arguments[i];
	const answer = doir.query.query!LibraryQuery(*build.activeEngine, key);
	if (answer is null) {
		if (build.activeEngine.refused) evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	*result = answer.result;
	return answer.outcome;
}

private const(doir.tower.Named)* findTowerCheck(ref const Build build, ecrs.registry.EntityId checkSite) {
	foreach (ref item; fp.dynarray.slice(build.tower.checks))
		if (item.site == checkSite) return &item;
	return null;
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private bool recordCheckSubtreeReads(ref const Build build, ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, size_t depth) {
	if (!doir.query.read(engine, entity)) return false;
	if (depth >= doir.core.limits.maxNesting) return true;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, entity);
	if (entries is null) return true;
	foreach (child; fp.dynarray.slice(entries.related)) {
		if (doir.tower.levelOfRoot(build.tower, child) != fp.pointer.notFound) continue;
		if (!recordCheckSubtreeReads(build, engine, child, depth + 1)) return false;
	}
	return true;
}

// Moves diagnostics reported during `CheckEntity` into query-owned `QueryDiagnostics` so cache hits replay them.
private void transferCheckDiagnostics(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, size_t before) {
	auto items = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref diagnostic; items[before .. $]) {
		doir.core.diagnostics.Related[8] related;
		size_t count = 0;
		foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations))
			if (count < related.length) related[count++] = doir.core.diagnostics.Related([annotation.target], fp.string.slice(annotation.message));
		cast(void) doir.query.report(engine, diagnostic.subject, diagnostic.kind, fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint), related[0 .. count]);
		doir.core.diagnostics.free(diagnostic);
	}
	cast(void) fp.dynarray.resize(evaluation.diagnostics, before);
}

// Runs `L-Sema` checks for either non-subject levels (`forSubject == false`) or `subject` and its nested levels (`forSubject == true`), lowest rank first.
private bool runChecksForEvaluated(ref Build build, bool forSubject) {
	if (fp.dynarray.size(build.tower.checks) == 0) return true;
	const levels = fp.dynarray.slice(build.tower.levels);
	size_t[doir.core.evaluation.maxTowerLevels] order;
	size_t count = 0;
	foreach (index; 1 .. levels.length) {
		immutable belongsToSubject = levels[index].root == build.subject || fileRootOf(build, levels[index].root) == build.subject;
		if (belongsToSubject != forSubject) continue;
		order[count++] = index;
	}
	foreach (i; 1 .. count)
		for (size_t j = i; j > 0 && levels[order[j - 1]].rank > levels[order[j]].rank; --j) {
			immutable swap = order[j];
			order[j] = order[j - 1];
			order[j - 1] = swap;
		}
	foreach (towerLevel; order[0 .. count])
		if (!runLevelChecks(build, towerLevel)) return false;
	return true;
}

// Runs every `compiler.levels.check` attached to `towerLevel` as memoized `CheckEntity` queries; false on refusal.
private bool runLevelChecks(ref Build build, size_t towerLevel) {
	bool hasCheck = false;
	foreach (ref item; fp.dynarray.slice(build.tower.checks))
		if (item.level == towerLevel) {
			hasCheck = true;
			break;
		}
	if (!hasCheck) return true;
	if (!ensurePassRegistry(build)) return false;
	immutable levelRoot = build.tower.levels[towerLevel].root;
	foreach (ref item; fp.dynarray.slice(build.tower.checks)) {
		if (item.level != towerLevel) continue;
		const name = doir.core.strings.text(*build.activeStrings, item.name);
		const entry = doir.passes.find(build.passes, name);
		if (entry is null) {
			auto message = fp.string.joined("L-Sema: unknown check `", name, "` attached to level");
			if (message.isNull) return false;
			scope(exit) fp.string.free(message.get);
			if (!doir.core.evaluation.report(build.semantics.evaluation, item.site, diagnose.Kind.error, fp.string.slice(message.get), "name a compiler-provided check or bind a check function with `compiler.levels.bind_pass`"))
				return false;
			continue;
		}
		if (!doir.passes.visibleForCheck(build.tower, *entry, towerLevel)) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([entry.site], "bound here, not in a level beneath the checked level")];
			if (!doir.core.evaluation.report(build.semantics.evaluation, item.site, diagnose.Kind.error, "L-Bind: check function is not declared in a level beneath the level it checks", "declare and bind the check function in a lower level", related[]))
				return false;
			continue;
		}
		if (!demandCheckBlock(build, item.site, levelRoot, 0)) return false;
	}
	return true;
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private bool demandCheckBlock(ref Build build, ecrs.registry.EntityId checkSite, ecrs.registry.EntityId block, size_t depth) {
	if (depth > doir.core.limits.maxNesting) return true;
	if (!doir.core.evaluation.ensureBodyHydrated(build.semantics.evaluation, block)) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*build.activeEngine.store, block);
	if (entries is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) snapshot;
	scope(exit) fp.dynarray.free(snapshot);
	foreach (child; fp.dynarray.slice(entries.related))
		if (!fp.dynarray.pushBack(snapshot, child)) return false;
	foreach (entity; fp.dynarray.slice(snapshot)) {
		if (doir.tower.levelOfRoot(build.tower, entity) != fp.pointer.notFound) continue;
		if (doir.query.query!CheckEntity(*build.activeEngine, CheckEntity.Key([checkSite, entity])) is null)
			return false;
		if (doir.core.evaluation.hasBody(*build.activeEngine.store, entity))
			if (!demandCheckBlock(build, checkSite, entity, depth + 1)) return false;
	}
	return true;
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
			if (build.multiTargetPlan.targetCount > 1) {
				immutable tIdx = doir.tower.targetIndexOf(build.tower, level.root);
				if (tIdx != fp.pointer.notFound && tIdx < 64 && (doir.multitarget.liveMaskOf(build.multiTargetPlan, owner) & (1UL << tIdx)) == 0)
					continue;
			}
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([dynamicImports], "format declares `object.dynamic_imports = 0` here")];
			cast(void) doir.core.evaluation.report(build.semantics.evaluation, imported.site, diagnose.Kind.error, "O-Format: this format does not support dynamic library imports (`object.dynamic_imports = 0`)", "pair this target with a format that supports dynamic imports, such as `format.elf.doir`", related[]);
			break;
		}
	}
}

private bool registerDynamicFrontend(ref Build build, ecrs.registry.EntityId call, const(char)[] sub, const(doir.core.components.semantics.Comptime)[] given) {
	auto store = build.activeEngine.store;
	auto strings = build.activeStrings;
	if (sub == "bind_frontend" && given.length == 2 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity && given[1].kind == doir.core.components.semantics.ComptimeKind.bytes) {
		immutable targetFn = doir.core.types.through(*store, given[0].entity);
		immutable nameId = doir.core.strings.StringId(cast(uint) given[1].bits);
		if (!doir.frontend.registerRawFrontend(build.frontends, doir.core.strings.text(*strings, nameId), targetFn, call)) return false;
		return true;
	}
	if (sub == "bind_peg_frontend" && given.length == 3 && given[0].kind == doir.core.components.semantics.ComptimeKind.bytes && given[1].kind == doir.core.components.semantics.ComptimeKind.bytes && given[2].kind == doir.core.components.semantics.ComptimeKind.entity) {
		immutable nameId = doir.core.strings.StringId(cast(uint) given[0].bits);
		immutable pegId = doir.core.strings.StringId(cast(uint) given[1].bits);
		immutable lowerFn = doir.core.types.through(*store, given[2].entity);
		if (!doir.frontend.registerPegFrontend(build.frontends, doir.core.strings.text(*strings, nameId), doir.core.strings.text(*strings, pegId), lowerFn, call)) return false;
		return true;
	}
	if (sub == "bind_frontend_extension" && given.length == 2 && given[0].kind == doir.core.components.semantics.ComptimeKind.bytes && given[1].kind == doir.core.components.semantics.ComptimeKind.bytes) {
		immutable extId = doir.core.strings.StringId(cast(uint) given[0].bits);
		immutable langId = doir.core.strings.StringId(cast(uint) given[1].bits);
		return doir.frontend.registerExtension(build.frontends, doir.core.strings.text(*strings, extId), doir.core.strings.text(*strings, langId), call);
	}
	if (sub == "bind_frontend_formatter" && given.length == 2 && given[0].kind == doir.core.components.semantics.ComptimeKind.bytes && given[1].kind == doir.core.components.semantics.ComptimeKind.entity) {
		immutable langId = doir.core.strings.StringId(cast(uint) given[0].bits);
		immutable fmtFn = doir.core.types.through(*store, given[1].entity);
		cast(void) doir.frontend.registerFormatter(build.frontends, doir.core.strings.text(*strings, langId), fmtFn);
		return true;
	}
	return true;
}

private doir.core.host.HookResult foldLevelsBuiltin(ref Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId call, const(char)[] sub, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.semantics.Comptime* result) {
	immutable folded = doir.tower.fold(build.tower, evaluation, call, sub, given, result);
	if (folded != doir.core.host.HookResult.done) return folded;
	if ((sub == "bind_pass" || sub == "bind_query") && given.length == 2
		&& given[0].kind == doir.core.components.semantics.ComptimeKind.entity
		&& given[1].kind == doir.core.components.semantics.ComptimeKind.bytes) {
		immutable targetFn = doir.core.types.through(*evaluation.store, given[0].entity);
		immutable nameId = doir.core.strings.StringId(cast(uint) given[1].bits);
		immutable lvl = towerLevelOf(build, site);
		immutable isImported = lvl == fp.pointer.notFound;
		immutable kind = sub == "bind_query" ? doir.tower.BindingKind.query : doir.tower.BindingKind.pass;
		immutable source = isImported ? doir.tower.BindingSource.imported : doir.tower.BindingSource.level;
		immutable beforePasses = fp.dynarray.size(build.tower.bound);
		if (!doir.tower.registerDynamicBinding(build.tower, call, targetFn, nameId, isImported ? 0 : lvl, kind, source)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
		if (fp.dynarray.size(build.tower.bound) != beforePasses) build.passesReady = false;
		if (sub == "bind_query" && !stampBoundQueries(build)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	} else if (sub == "bind_frontend" || sub == "bind_peg_frontend" || sub == "bind_frontend_extension" || sub == "bind_frontend_formatter") {
		if (!registerDynamicFrontend(build, call, sub, given)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	}
	return folded;
}

// Folds the bodyless `compiler` builtins the core does not: the tower's (doir.tower) and the floor's assembler names, and passes the output builtins to doir.core.emission.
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
	if (fp.string.startsWith(path, "levels."))
		return foldLevelsBuiltin(*build, *evaluation, site, call, path["levels.".length .. $], given, result);
	if (path == "jit_backend") return doir.tower.fold(build.tower, *evaluation, call, path, given, result);
	if (fp.string.startsWith(path, "build.")) {
		if (path == "build.output_kind" || path == "build.output_path")
			return doir.core.emission.foldWith(*evaluation, *activeEmissionForSite(*build, site), call, prototype, given, result);
		return foldBuildRequest(*build, *evaluation, call, path, given, result);
	}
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
	if (isAssemblerRuntimeBuiltin(path))
		return doir.core.emit.foldAssembler(build.emit.core, *evaluation, call, path, given, *result);
	if (fp.string.startsWith(path, "assembler.") && path != "assembler.bit_order")
		return foldRegisterRange(*build, *evaluation, site, path, given, result);
	return doir.core.emission.foldWith(*evaluation, *activeEmissionForSite(*build, site), call, prototype, given, result);
}

// --- top-level DOIR build scripts (`O-Build`, `O-Visibility`, `O-Linker`) ----

private bool saveDefines(ref Build build, const(char[])[] defines) {
	foreach (defineLine; defines) {
		const copied = fp.string.clone(defineLine);
		if (copied.isNull && defineLine.length > 0) return false;
		if (!fp.dynarray.pushBack(build.definesOwned, copied.isNull ? fp.string.String.init : cast(fp.string.String) copied.get)) {
			if (!copied.isNull) {
				auto owned = cast(fp.string.String) copied.get;
				fp.string.free(owned);
			}
			return false;
		}
	}
	return true;
}

private bool isSafeOutputPath(const(char)[] path) {
	if (path.length == 0 || path[0] == '/' || path[0] == '\\') return false;
	size_t segmentStart = 0;
	foreach (i, character; path) {
		if (character != '/' && character != '\\') continue;
		if (path[segmentStart .. i] == "..") return false;
		segmentStart = i + 1;
	}
	return path[segmentStart .. $] != "..";
}

private const(char)[] directoryPartOf(const(char)[] path) {
	size_t splitAt = path.length;
	while (splitAt > 0 && path[splitAt - 1] != '/' && path[splitAt - 1] != '\\') --splitAt;
	return path[0 .. splitAt];
}

private doir.core.host.HookResult foldBuildRequest(ref Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.semantics.Comptime* result) {
	immutable isModule = path == "build.module";
	immutable validCount = isModule ? (given.length >= 2 && given.length <= 4) : (given.length == 3);
	if (!validCount) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: wrong argument count for `compiler.build.*`", "pass `(source, target, output_path)` or `(source, output_path[, strict_portable[, bundle_deps]])` for `compiler.build.module`");
		return doir.core.host.HookResult.failed;
	}
	if (build.ignoreBuildRequests || build.role == Role.backends) {
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 1UL, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	BuildRequest request;
	request.site = call;
	if (path == "build.executable") request.kind = BuildRequest.Kind.executable;
	else if (path == "build.native_library") request.kind = BuildRequest.Kind.nativeLibrary;
	else if (path == "build.object_file") request.kind = BuildRequest.Kind.objectFile;
	else if (isModule) request.kind = BuildRequest.Kind.module_;
	else return doir.core.host.HookResult.pending;
	if (!fillBuildRequestSource(build, evaluation, call, given[0], request)) return doir.core.host.HookResult.failed;
	if (!isModule && !fillBuildRequestTarget(build, evaluation, call, given[1], request)) {
		fp.string.free(request.sourcePath);
		return doir.core.host.HookResult.failed;
	}
	if (isModule && !fillModuleBuildFlags(evaluation, call, given[2 .. $], request)) {
		fp.string.free(request.sourcePath);
		return doir.core.host.HookResult.failed;
	}
	const outputArg = given[isModule ? 1 : 2];
	if (outputArg.kind != doir.core.components.semantics.ComptimeKind.bytes || evaluation.strings is null) {
		fp.string.free(request.sourcePath);
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: output path must be a comptime string", "pass a relative path literal such as `\"out/program\"`");
		return doir.core.host.HookResult.failed;
	}
	const outputText = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) outputArg.bits));
	if (!isSafeOutputPath(outputText)) {
		fp.string.free(request.sourcePath);
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Artifact: build output path must be a non-empty relative path without `..`", "pass a relative output path under the build output directory");
		return doir.core.host.HookResult.failed;
	}
	const copiedOut = fp.string.clone(outputText);
	if (copiedOut.isNull) {
		fp.string.free(request.sourcePath);
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	request.outputPath = cast(fp.string.String) copiedOut.get;
	if (!fp.dynarray.pushBack(build.buildRequests, request)) {
		fp.string.free(request.sourcePath);
		fp.string.free(request.outputPath);
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 1UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private bool fillModuleBuildFlags(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] extra, ref BuildRequest request) {
	if (extra.length >= 1) {
		if (extra[0].kind != doir.core.components.semantics.ComptimeKind.integer) {
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: `strict_portable` must be a comptime bit (`0` or `1`)", "pass `0`/`1` or `std.false`/`std.true`");
			return false;
		}
		request.strictPortable = extra[0].bits != 0;
	}
	if (extra.length >= 2) {
		if (extra[1].kind != doir.core.components.semantics.ComptimeKind.integer) {
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: `bundle_deps` must be a comptime bit (`0` or `1`)", "pass `0`/`1` or `std.false`/`std.true`");
			return false;
		}
		request.bundleDeps = extra[1].bits != 0;
	}
	return true;
}

private bool fillBuildRequestSource(ref const Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ref const doir.core.components.semantics.Comptime sourceArg, ref BuildRequest request) {
	if (sourceArg.kind == doir.core.components.semantics.ComptimeKind.bytes && evaluation.strings !is null) {
		const rawPath = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) sourceArg.bits));
		if (rawPath.length == 0) {
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: source file path must not be empty", "pass a readable `.doir` source path or `compiler.levels.this_file()`");
			return false;
		}
		const subjectFile = doir.core.evaluation.fileOf(evaluation, build.subject);
		const baseDir = subjectFile is null ? null : directoryPartOf(fp.string.slice(subjectFile.path));
		const normalized = doir.core.imports.normalizePath(baseDir, rawPath);
		if (normalized.isNull) {
			evaluation.refused = true;
			return false;
		}
		request.sourcePath = cast(fp.string.String) normalized.get;
		return true;
	}
	if (sourceArg.kind == doir.core.components.semantics.ComptimeKind.entity && sourceArg.entity != ecrs.registry.invalidEntity) {
		request.sourceEntity = doir.core.types.through(*evaluation.store, sourceArg.entity);
		return true;
	}
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: source must be a comptime file path or `compiler.levels.this_file()`", "pass a string literal path or level entity");
	return false;
}

private bool fillBuildRequestTarget(ref const Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ref const doir.core.components.semantics.Comptime targetArg, ref BuildRequest request) {
	if (targetArg.kind != doir.core.components.semantics.ComptimeKind.entity || targetArg.entity == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: target must be a `compiler.level` declared with `compiler.levels.make`", "pass a target level such as `targets.linux`");
		return false;
	}
	immutable resolved = doir.core.types.through(*evaluation.store, targetArg.entity);
	if (doir.tower.levelOfRoot(build.tower, resolved) != fp.pointer.notFound) {
		request.targetRoot = resolved;
		return true;
	}
	const folded = doir.core.folding.valueOf(evaluation, resolved);
	if (!folded.isNull) {
		immutable foldedValue = folded.get;
		if (foldedValue.kind == doir.core.components.semantics.ComptimeKind.entity
			&& doir.tower.levelOfRoot(build.tower, foldedValue.entity) != fp.pointer.notFound) {
			request.targetRoot = foldedValue.entity;
			return true;
		}
	}
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Build: target does not name a registered backend level", "declare the target with `compiler.levels.make` and lower it onto `compiler.levels.builtin`");
	return false;
}

private bool executeBuildRequests(ref Build build) {
	foreach (ref request; fp.dynarray.slice(build.buildRequests)) {
		immutable ok = request.kind == BuildRequest.Kind.module_
			? runModuleBuildRequest(build, request)
			: runNativeBuildRequest(build, request);
		if (!ok) return false;
	}
	return true;
}

private bool readRequestSource(ref Build build, ref const BuildRequest request, ref fp.string.String outPath, ref fp.string.String outText) {
	auto evaluation = &build.semantics.evaluation;
	if (request.sourceEntity != ecrs.registry.invalidEntity) {
		const sourceFile = doir.core.evaluation.fileOf(*evaluation, fileRootOf(build, request.sourceEntity));
		if (sourceFile is null) {
			cast(void) doir.core.evaluation.report(*evaluation, request.site, diagnose.Kind.error, "O-Build: source entity has no backing DOIR file", "pass a file path or `compiler.levels.this_file()`");
			return false;
		}
		const copiedPath = fp.string.clone(fp.string.slice(sourceFile.path));
		const copiedText = fp.string.clone(fp.string.slice(sourceFile.text));
		if (copiedPath.isNull || copiedText.isNull) {
			if (!copiedPath.isNull) { auto ownedPath = cast(fp.string.String) copiedPath.get; fp.string.free(ownedPath); }
			if (!copiedText.isNull) { auto ownedText = cast(fp.string.String) copiedText.get; fp.string.free(ownedText); }
			evaluation.refused = true;
			return false;
		}
		outPath = cast(fp.string.String) copiedPath.get;
		outText = cast(fp.string.String) copiedText.get;
		return true;
	}
	const srcSlice = fp.string.slice(request.sourcePath);
	const readOpt = evaluation.readFile(srcSlice);
	if (readOpt.isNull) {
		cast(void) doir.core.evaluation.report(*evaluation, request.site, diagnose.Kind.error, "O-Build: cannot read source file named by `compiler.build.*`", "check that the source path exists relative to the build script");
		return false;
	}
	const copiedPath = fp.string.clone(srcSlice);
	if (copiedPath.isNull) {
		auto ownedSource = cast(fp.string.String) readOpt.get;
		fp.string.free(ownedSource);
		evaluation.refused = true;
		return false;
	}
	outPath = cast(fp.string.String) copiedPath.get;
	outText = cast(fp.string.String) readOpt.get;
	return true;
}

private bool copyChildDiagnostics(ref Build parent, ref const Build child, ecrs.registry.EntityId site) {
	bool reportedAny = false;
	foreach (ref diagnostic; fp.dynarray.slice(child.semantics.evaluation.diagnostics)) {
		if (diagnostic.kind != diagnose.Kind.error) continue;
		reportedAny = true;
		if (!doir.core.evaluation.report(parent.semantics.evaluation, site, diagnose.Kind.error, fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint)))
			return false;
	}
	if (!reportedAny) {
		const hint = child.semantics.evaluation.pendingReason.length != 0
			? child.semantics.evaluation.pendingReason
			: "check diagnostics in the source file named by `compiler.build.*`";
		return doir.core.evaluation.report(parent.semantics.evaluation, site, diagnose.Kind.error, "O-Build: child build failed", hint);
	}
	return true;
}

private bool configureChildTargetAndPasses(ref Build parent, ref Build child, ref const BuildRequest request) {
	const targetFileRoot = fileRootOf(parent, request.targetRoot);
	child.usingBuiltinRegistry = parent.usingBuiltinRegistry && targetFileRoot == parent.backendsRoot;
	const targetFile = doir.core.evaluation.fileOf(parent.semantics.evaluation, targetFileRoot);
	if (targetFile !is null) {
		const pathCopy = fp.string.clone(fp.string.slice(targetFile.path));
		const textCopy = fp.string.clone(fp.string.slice(targetFile.text));
		if (pathCopy.isNull || textCopy.isNull) {
			if (!pathCopy.isNull) { auto ownedPath = cast(fp.string.String) pathCopy.get; fp.string.free(ownedPath); }
			if (!textCopy.isNull) { auto ownedText = cast(fp.string.String) textCopy.get; fp.string.free(ownedText); }
			return false;
		}
		child.explicitBackendsPath = cast(fp.string.String) pathCopy.get;
		child.explicitBackendsText = cast(fp.string.String) textCopy.get;
	} else if (targetFileRoot == parent.backendsRoot && fp.string.size(parent.backendsPathOwned) > 0) {
		const pathCopy = fp.string.clone(fp.string.slice(parent.backendsPathOwned));
		if (pathCopy.isNull) return false;
		child.explicitBackendsPath = cast(fp.string.String) pathCopy.get;
	}
	if (const targetNameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*parent.activeEngine.store, request.targetRoot)) {
		const tname = doir.core.strings.text(*parent.activeStrings, targetNameComp.value);
		if (tname.length != 0) {
			const nameCopy = fp.string.clone(tname);
			if (nameCopy.isNull) return false;
			child.explicitTargetName = cast(fp.string.String) nameCopy.get;
		}
	}
	foreach (ref edge; fp.dynarray.slice(parent.tower.edges)) {
		if (!edge.explicit || edge.from != parent.tower.standard) continue;
		if (edge.to >= fp.dynarray.size(parent.tower.levels) || parent.tower.levels[edge.to].root != request.targetRoot) continue;
		const sched = passesOf(parent, edge);
		if (sched.length == 0) continue;
		const schedCopy = fp.string.clone(sched);
		if (schedCopy.isNull) return false;
		fp.string.free(child.explicitStdSchedule);
		child.explicitStdSchedule = cast(fp.string.String) schedCopy.get;
	}
	if (!scanImportedModuleBindings(parent)) return false;
	foreach (ref imported; fp.dynarray.slice(parent.semantics.evaluation.imports)) {
		bool hasPass = false;
		foreach (ref bound; fp.dynarray.slice(parent.tower.bound)) {
			if (within(parent, bound.site, imported.root)) {
				hasPass = true;
				break;
			}
		}
		if (!hasPass) continue;
		const impCopy = fp.string.clone(fp.string.slice(imported.path));
		if (impCopy.isNull || !fp.dynarray.pushBack(child.extraPassImports, cast(fp.string.String) impCopy.get)) {
			if (!impCopy.isNull) { auto ownedImport = cast(fp.string.String) impCopy.get; fp.string.free(ownedImport); }
			return false;
		}
	}
	return true;
}

private bool runNativeBuildRequest(ref Build parent, ref const BuildRequest request) {
	fp.string.String sourcePath, sourceText;
	scope(exit) {
		fp.string.free(sourcePath);
		fp.string.free(sourceText);
	}
	if (!readRequestSource(parent, request, sourcePath, sourceText)) return false;

	Build child;
	scope(exit) free(child);
	child.ignoreBuildRequests = true;
	child.emitAsLibrary = request.kind == BuildRequest.Kind.nativeLibrary || request.kind == BuildRequest.Kind.objectFile;
	if (!configureChildTargetAndPasses(parent, child, request)) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	final switch (request.kind) {
		case BuildRequest.Kind.executable:
			child.emission.outputKind = doir.core.emission.OutputKind.pieExecutable;
			break;
		case BuildRequest.Kind.nativeLibrary:
			child.emission.outputKind = doir.core.emission.OutputKind.sharedLibrary;
			break;
		case BuildRequest.Kind.objectFile:
			child.emission.outputKind = doir.core.emission.OutputKind.objectFile;
			break;
		case BuildRequest.Kind.module_:
			break;
	}
	const outCopy = fp.string.clone(fp.string.slice(request.outputPath));
	if (outCopy.isNull) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	child.emission.outputPathOverride = cast(fp.string.String) outCopy.get;

	fp.dynarray.DynamicArray!(const(char)[]) defineSlices;
	scope(exit) fp.dynarray.free(defineSlices);
	foreach (ref def; fp.dynarray.slice(parent.definesOwned))
		if (!fp.dynarray.pushBack(defineSlices, fp.string.slice(def))) {
			parent.semantics.evaluation.refused = true;
			return false;
		}
	const prelude = Prelude(fp.string.slice(parent.preludeDirOwned), fp.string.slice(parent.moduleCache.rootDir), fp.string.slice(parent.moduleCache.projectDir), fp.string.slice(parent.builtinOverlayOwned));
	if (!open(child, prelude, fp.string.slice(sourcePath), fp.string.slice(sourceText), Role.program, fp.dynarray.slice(defineSlices), parent.activeEngine.workers)) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	child.comptime.timeout = parent.comptime.timeout;
	child.comptime.host = parent.comptime.host;
	immutable outcome = evaluate(child);
	if (outcome == Outcome.refused) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	if (outcome != Outcome.built) {
		cast(void) copyChildDiagnostics(parent, child, request.site);
		return false;
	}
	foreach (ref artifact; artifactsOf(child)) {
		const bytes = doir.core.emission.contents(child.emission.sections[artifact.section]);
		if (!doir.core.emission.addRawArtifact(parent.semantics.evaluation, parent.emission, request.site, fp.string.slice(artifact.path), bytes))
			return false;
	}
	return true;
}

private bool runModuleBuildRequest(ref Build parent, ref const BuildRequest request) {
	fp.string.String sourcePath, sourceText;
	scope(exit) {
		fp.string.free(sourcePath);
		fp.string.free(sourceText);
	}
	if (!readRequestSource(parent, request, sourcePath, sourceText)) return false;

	Build child;
	scope(exit) free(child);
	child.ignoreBuildRequests = true;
	fp.dynarray.DynamicArray!(const(char)[]) defineSlices;
	scope(exit) fp.dynarray.free(defineSlices);
	foreach (ref def; fp.dynarray.slice(parent.definesOwned))
		if (!fp.dynarray.pushBack(defineSlices, fp.string.slice(def))) {
			parent.semantics.evaluation.refused = true;
			return false;
		}
	const prelude = Prelude(fp.string.slice(parent.preludeDirOwned), fp.string.slice(parent.moduleCache.rootDir), fp.string.slice(parent.moduleCache.projectDir), fp.string.slice(parent.builtinOverlayOwned));
	if (!open(child, prelude, fp.string.slice(sourcePath), fp.string.slice(sourceText), Role.library, fp.dynarray.slice(defineSlices), parent.activeEngine.workers)) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	child.comptime.timeout = parent.comptime.timeout;
	child.comptime.host = parent.comptime.host;
	immutable outcome = evaluate(child);
	if (outcome == Outcome.refused) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	if (outcome == Outcome.failed) {
		cast(void) copyChildDiagnostics(parent, child, request.site);
		return false;
	}
	auto childEval = &child.semantics.evaluation;
	if (!doir.core.modifiers.freeze(*childEval, child.subject)) {
		parent.semantics.evaluation.refused = true;
		return false;
	}
	if (request.strictPortable && childEval.targetSensitivity != doir.core.evaluation.TargetSensitivity.none) {
		const reason = doir.module_cache.sensitivitySummary(childEval.targetSensitivity);
		const msgOpt = fp.string.joined("I-Import: `strict_portable` rejected module because it ", reason);
		if (msgOpt.isNull) {
			parent.semantics.evaluation.refused = true;
			return false;
		}
		auto message = cast(fp.string.String) msgOpt.get;
		scope(exit) fp.string.free(message);
		cast(void) doir.core.evaluation.report(parent.semantics.evaluation, request.site, diagnose.Kind.error, fp.string.slice(message), "keep portable libraries above `std` without reading target-specific `machine.*`, pointer-width layout, `-D` defines, or `std.os.*` at comptime, or pass `0` for `strict_portable`");
		return false;
	}
	immutable bundling = request.bundleDeps ? doir.module_cache.DependencyBundling.allPeers : doir.module_cache.DependencyBundling.subtreeOnly;
	const writtenOpt = doir.module_cache.serializeUnifiedModule(*childEval, child.moduleCache, child.subject, fp.string.slice(sourcePath), fp.string.slice(sourceText), fp.string.slice(request.outputPath), bundling);
	if (writtenOpt.isNull) {
		cast(void) doir.core.evaluation.report(parent.semantics.evaluation, request.site, diagnose.Kind.error, "O-Build: failed to serialize `.bin.doir` module", "check that all referenced external symbols belong to `std` or peer modules");
		return false;
	}
	auto written = cast(doir.core.modules.SerializedModule) writtenOpt.get;
	scope(exit) doir.core.modules.free(written);
	return doir.core.emission.addRawArtifact(parent.semantics.evaluation, parent.emission, request.site, fp.string.slice(request.outputPath), fp.dynarray.slice(written.bytes));
}

private bool loadExtraPassImports(ref Build build) {
	auto evaluation = &build.semantics.evaluation;
	immutable subjectLevel = doir.core.evaluation.levelOf(*evaluation, build.subject);
	if (subjectLevel == fp.pointer.notFound) return true;
	foreach (ref extra; fp.dynarray.slice(build.extraPassImports)) {
		const impPath = fp.string.slice(extra);
		bool alreadyImported = false;
		foreach (ref existing; fp.dynarray.slice(evaluation.imports))
			if (fp.string.slice(existing.path) == impPath) { alreadyImported = true; break; }
		if (alreadyImported) continue;
		const importedRoot = doir.core.imports.importNormalized(*evaluation, build.subject, impPath);
		if (importedRoot == ecrs.registry.invalidEntity) return !evaluation.refused;
	}
	return true;
}

private bool hasUnspecializableComptimeParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId fnType) {
	auto store = evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return false;
	const parameters = fp.dynarray.slice(inputs.related);
	immutable count = parameters.length;
	immutable isVariadic = doir.core.types.isRuntimeVariadicFunctionType(evaluation, fnType);
	immutable limit = isVariadic ? count - 1 : count;
	foreach (parameter; parameters[0 .. limit]) {
		doir.core.types.demand(evaluation, parameter);
		immutable paramFlags = doir.core.types.flagsAt(evaluation, parameter, doir.core.positions.end);
		if ((paramFlags & (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) != 0)
			return true;
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written is null) continue;
		immutable paramType = doir.core.types.demandThrough(evaluation, written.type);
		if (const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, paramType)) {
			if (def.unique == doir.core.components.ast.ReservedUnique.deducedType
				|| def.unique == doir.core.components.ast.ReservedUnique.type
				|| def.unique == doir.core.components.ast.ReservedUnique.block
				|| def.unique == doir.core.components.ast.ReservedUnique.pack)
				return true;
		}
		if (doir.core.types.shapeOf(*store, paramType) == doir.core.types.Shape.function_) return true;
		immutable typeFlags = doir.core.types.flagsAt(evaluation, paramType, doir.core.positions.end);
		if ((typeFlags & doir.core.components.ast.Flags.AlwaysComptime) != 0) return true;
	}
	return false;
}

// bounded: `doir.core.limits.maxNesting`, nested exported namespace depth inside `build.subject`
private bool collectLibraryRootsInBlock(ref Build build, ecrs.registry.EntityId blockEntity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries, size_t depth, bool inheritedExport = false) {
	if (depth >= doir.core.limits.maxNesting) return true;
	auto store = build.activeEngine.store;
	auto evaluation = &build.semantics.evaluation;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity);
	if (block is null) return true;
	foreach (declaration; fp.dynarray.slice(block.related)) {
		immutable flags = doir.core.types.flagsAt(*evaluation, declaration, doir.core.positions.end);
		immutable target = doir.core.types.through(*store, declaration);
		immutable isInternal = (flags & doir.core.components.ast.Flags.Internal) != 0;
		if (isInternal) continue;
		immutable hasExport = (flags & doir.core.components.ast.Flags.Export) != 0;
		immutable isExport = hasExport || inheritedExport;
		if ((flags & doir.core.components.ast.Flags.Namespace) != 0) {
			if (!collectLibraryRootsInBlock(build, target, entries, depth + 1, isExport)) return false;
			continue;
		}
		if (!doir.core.evaluation.hasBody(*store, target)) continue;
		const typeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
		if (typeComp is null) continue;
		immutable fnType = doir.core.types.demandThrough(*evaluation, typeComp.type);
		if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) continue;
		immutable fnFlags = doir.core.types.flagsAt(*evaluation, fnType, doir.core.positions.end);
		if ((fnFlags & (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) != 0) continue;
		if (hasUnspecializableComptimeParameter(*evaluation, fnType)) continue;
		immutable hasLinker = ecrs.context.hasComponent!(doir.core.components.types.LinkerMetadata)(*store, target);
		if (!isExport && !hasLinker) continue;
		bool seen = false;
		foreach (existing; fp.dynarray.slice(entries))
			if (existing == target) { seen = true; break; }
		if (!seen && !fp.dynarray.pushBack(entries, target)) return false;
	}
	return true;
}

private void runLibraryEmission(ref Build build) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries;
	scope(exit) fp.dynarray.free(entries);
	if (!collectLibraryRootsInBlock(build, build.subject, entries, 0)) {
		build.semantics.evaluation.refused = true;
		return;
	}
	build.emit.emitProgramRoot = false;
	build.emit.useExportEntryHook = false;
	build.emit.exportedEntries = fp.dynarray.slice(entries);
	scope(exit) {
		build.emit.emitProgramRoot = true;
		build.emit.useExportEntryHook = true;
		build.emit.exportedEntries = null;
	}
	immutable targetRoot = build.tower.levels[build.tower.host].root;
	if (doir.query.query!LowerProgram(*build.activeEngine, LowerProgram.Key([build.subject, targetRoot])) is null)
		build.semantics.evaluation.refused = true;
}

// --- multi-target orchestration (Phase 14: T-Split, T-Live, T-Bridge, O-Bundle) ---

private doir.core.emission.Emission* activeEmissionOf(ref Build build) {
	return build.activeEmission !is null ? build.activeEmission : &build.emission;
}

private doir.core.emission.Emission* activeEmissionForSite(ref Build build, ecrs.registry.EntityId site) {
	if (build.activeEmission !is null) return build.activeEmission;
	if (fp.dynarray.size(build.targetEmissions) > 0) {
		immutable levelIdx = towerLevelOf(build, site);
		if (levelIdx < fp.dynarray.size(build.tower.levels)) {
			immutable targetIdx = doir.tower.targetIndexOf(build.tower, build.tower.levels[levelIdx].root);
			if (targetIdx < fp.dynarray.size(build.targetEmissions))
				return &build.targetEmissions[targetIdx];
		}
	}
	return &build.emission;
}

private ulong allTargetsMaskOf(ref const doir.tower.Tower tower) {
	immutable count = fp.dynarray.size(tower.targets);
	return count == 0 ? 0UL : (count >= 64 ? ~0UL : ((1UL << count) - 1UL));
}

private size_t popcountMask(ulong value) {
	size_t count = 0;
	while (value != 0) {
		value &= value - 1;
		++count;
	}
	return count;
}

private ulong reachesOfRoot(ref const Build build, ecrs.registry.EntityId root) {
	immutable towerIdx = doir.tower.levelOfRoot(build.tower, root);
	return towerIdx == fp.pointer.notFound ? 0UL : doir.tower.reachesTargets(build.tower, towerIdx);
}

// Callback for `Semantics.targetEntityHook`: true when `entity` belongs to a level reaching strictly fewer than all targets (`T-Split`).
private bool isTargetSpecificEntity(void* rawContext, ecrs.registry.EntityId entity) {
	auto build = cast(const(Build)*) rawContext;
	immutable levelIdx = towerLevelOf(*build, entity);
	if (levelIdx == fp.pointer.notFound) return false;
	immutable reaches = doir.tower.reachesTargets(build.tower, levelIdx);
	return reaches != 0 && reaches != allTargetsMaskOf(build.tower);
}

// Determines `machine.pointer_sized` width (32 or 64) for `targetRoot` and updates `evaluation.targetPointerBits` (`H-Target`).
private void syncTargetPointerBits(ref Build build, ecrs.registry.EntityId targetRoot) {
	auto evaluation = &build.semantics.evaluation;
	auto store = evaluation.store;
	if (targetRoot == ecrs.registry.invalidEntity || evaluation.strings is null) return;
	immutable ptrEntity = findTargetDecl(*evaluation, targetRoot, "machine", "pointer_sized");
	ulong bits = size_t.sizeof * 8;
	if (ptrEntity != ecrs.registry.invalidEntity) {
		immutable resolved = doir.core.types.through(*store, ptrEntity);
		if (const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, resolved)) {
			if (def.size == 32 || def.size == 64) bits = def.size;
		} else if (const lookup = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*store, resolved)) {
			const spelled = doir.core.strings.text(*evaluation.strings, lookup.name);
			if (spelled == "u32" || spelled == "machine.u32") bits = 32;
			else if (spelled == "u64" || spelled == "machine.u64") bits = 64;
		}
	}
	if (evaluation.targetPointerBits != bits) {
		evaluation.targetPointerBits = bits;
		fp.dynarray.clear(evaluation.layouts);
	}
}

private ecrs.registry.EntityId findTargetDecl(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetRoot, const(char)[] nsName, const(char)[] leafName) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, targetRoot);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != nsName) continue;
		const inner = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (inner is null) continue;
		foreach (member; fp.dynarray.slice(inner.related)) {
			const mName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (mName !is null && doir.core.strings.text(*evaluation.strings, mName.value) == leafName)
				return member;
		}
	}
	return ecrs.registry.invalidEntity;
}

// Filters every evaluation level's visibility mask (`R-Unqual`) so shared levels see only `targetIdx`'s backend branch (`T-Split`).
private bool configureTargetVisibility(ref Build build, size_t targetIdx) {
	auto evaluation = &build.semantics.evaluation;
	const towerLevels = fp.dynarray.slice(build.tower.levels);
	const evalLevels = fp.dynarray.slice(evaluation.levels);
	immutable ulong targetBit = targetIdx < 64 ? (1UL << targetIdx) : 0UL;
	foreach (evalIdx, root; evalLevels) {
		immutable towerIdx = doir.tower.levelOfRoot(build.tower, root);
		if (towerIdx == fp.pointer.notFound) continue;
		ulong below = towerLevels[towerIdx].below;
		if (towerLevels[towerIdx].kind == doir.tower.LevelKind.file)
			foreach (ref inner; towerLevels)
				if (inner.kind == doir.tower.LevelKind.namespace && fileRootOf(build, inner.root) == root) below |= inner.below;
		ulong mask = 0;
		foreach (candidateIdx; 0 .. towerLevels.length) {
			if ((below & (1UL << candidateIdx)) == 0) continue;
			immutable reaches = doir.tower.reachesTargets(build.tower, candidateIdx);
			if (reaches != 0 && (reaches & targetBit) == 0) continue;
			immutable evalPos = doir.core.evaluation.levelOf(*evaluation, towerLevels[candidateIdx].root);
			if (evalPos != fp.pointer.notFound && evalPos > evalIdx && evalPos < doir.core.evaluation.maxTowerLevels)
				mask |= 1UL << evalPos;
		}
		if (!doir.core.evaluation.setBelow(*evaluation, evalIdx, mask)) return false;
	}
	const targets = fp.dynarray.slice(build.tower.targets);
	if (targetIdx < targets.length)
		syncTargetPointerBits(build, towerLevels[targets[targetIdx]].root);
	return true;
}

// Evaluates and freezes every non-shared lower level (`popcount(reaches) <= 1`), routing target-level emission builtins into `build.targetEmissions[k]`.
private void evaluateNonSharedLevels(ref Build build) {
	auto evaluation = &build.semantics.evaluation;
	immutable levelCount = fp.dynarray.size(evaluation.levels);
	foreach_reverse (evalIdx; 0 .. levelCount) {
		immutable root = evaluation.levels[evalIdx];
		if (popcountMask(reachesOfRoot(build, root)) > 1) continue;
		if (doir.core.evaluation.fileOf(*evaluation, root) is null) continue;
		immutable isSubject = root == build.subject;
		if (isSubject) {
			if (!expandLanguageBlocks(build, root)) {
				evaluation.refused = true;
				return;
			}
			evaluation.pendingAt = ecrs.registry.invalidEntity;
			evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
			evaluation.sensitivitySite = ecrs.registry.invalidEntity;
		}
		immutable savedCheckTerm = evaluation.checkTerminators;
		evaluation.checkTerminators = isSubject && build.role != Role.backends;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, isSubject))(*evaluation, root);
		evaluation.checkTerminators = savedCheckTerm;
	}
	if (build.emission.bitOrder != doir.core.emission.BitOrder.undeclared) {
		foreach (ref targetEmission; fp.dynarray.slice(build.targetEmissions))
			if (targetEmission.bitOrder == doir.core.emission.BitOrder.undeclared)
				targetEmission.bitOrder = build.emission.bitOrder;
	}
	foreach_reverse (evalIdx; 0 .. levelCount) {
		immutable root = evaluation.levels[evalIdx];
		if (root == build.subject || popcountMask(reachesOfRoot(build, root)) > 1 || doir.semantics.isFrozen(build.semantics, evalIdx))
			continue;
		if (!doir.semantics.freezeLevel(build.semantics, evalIdx)) evaluation.refused = true;
	}
}

// Evaluates shared levels (`popcount(reaches) > 1`, lowest first) under the active target visibility and freezes shared lower levels.
private void evaluateSharedLevels(ref Build build, bool runChecks) {
	auto evaluation = &build.semantics.evaluation;
	immutable levelCount = fp.dynarray.size(evaluation.levels);
	foreach_reverse (evalIdx; 0 .. levelCount) {
		immutable root = evaluation.levels[evalIdx];
		if (popcountMask(reachesOfRoot(build, root)) <= 1) continue;
		if (doir.core.evaluation.fileOf(*evaluation, root) is null) continue;
		immutable isSubject = root == build.subject;
		if (isSubject) {
			if (!expandLanguageBlocks(build, root)) {
				evaluation.refused = true;
				return;
			}
			evaluation.pendingAt = ecrs.registry.invalidEntity;
			evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
			evaluation.sensitivitySite = ecrs.registry.invalidEntity;
		}
		immutable savedCheckTerm = evaluation.checkTerminators;
		evaluation.checkTerminators = isSubject && build.role != Role.backends;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, isSubject))(*evaluation, root);
		evaluation.checkTerminators = savedCheckTerm;
	}
	if (runChecks && !evaluation.refused && !reportedError(build))
		if (!runChecksForEvaluated(build, false)) evaluation.refused = true;
	foreach_reverse (evalIdx; 0 .. levelCount) {
		immutable root = evaluation.levels[evalIdx];
		if (root == build.subject || popcountMask(reachesOfRoot(build, root)) <= 1 || doir.semantics.isFrozen(build.semantics, evalIdx))
			continue;
		if (!doir.semantics.freezeLevel(build.semantics, evalIdx)) evaluation.refused = true;
	}
	if (runChecks && !evaluation.refused && !reportedError(build))
		if (!runChecksForEvaluated(build, true)) evaluation.refused = true;
}

// Switches active target visibility to `targetIdx`, evicting only target-dependent queries in shared levels (`T-Split`), and re-evaluates them.
private bool switchActiveTarget(ref Build build, size_t targetIdx) {
	auto evaluation = &build.semantics.evaluation;
	doir.comptime.invalidate(build.comptime);
	doir.core.emit.invalidateEncoders(build.emit.core);
	if (!configureTargetVisibility(build, targetIdx)) {
		evaluation.refused = true;
		return false;
	}
	ecrs.registry.EntityId[doir.core.evaluation.maxTowerLevels] sharedRoots;
	size_t sharedCount = 0;
	foreach (root; fp.dynarray.slice(evaluation.levels)) {
		if (popcountMask(reachesOfRoot(build, root)) <= 1) continue;
		doir.semantics.unfreeze(build.semantics, root);
		if (sharedCount < sharedRoots.length) sharedRoots[sharedCount++] = root;
	}
	build.targetStats.perTargetEvaluated += doir.semantics.evictTargetDependent(build.semantics, sharedRoots[0 .. sharedCount]);
	evaluateSharedLevels(build, true);
	return !evaluation.refused && !reportedError(build);
}

// Copies every artifact emitted by `source` into `destination.thinArtifacts` tagged with `sliceIndex`.
private bool copyThinArtifacts(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Emission destination, ref const doir.core.emission.Emission source, size_t sliceIndex) {
	foreach (ref item; fp.dynarray.slice(source.artifacts)) {
		const bytes = doir.core.emission.contents(source.sections[item.section]);
		if (!doir.core.emission.addThinArtifact(destination, sliceIndex, fp.string.slice(item.path), bytes)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private struct EmitPlan {
	size_t[64] order;
	size_t count = 0;
	size_t hostTargetIndex = fp.pointer.notFound;
}

// Builds target emission order: bundle slices in declaration order, or non-host targets before the host target so bridge payloads are ready.
private EmitPlan buildEmitOrder(ref const Build build) {
	EmitPlan result;
	if (build.tower.bundled) {
		foreach (sliceLevel; fp.dynarray.slice(build.tower.bundleSlices)) {
			immutable targetIndex = doir.tower.targetIndexOf(build.tower, build.tower.levels[sliceLevel].root);
			if (targetIndex != fp.pointer.notFound && result.count < result.order.length) result.order[result.count++] = targetIndex;
		}
		return result;
	}
	if (build.tower.host < fp.dynarray.size(build.tower.levels))
		result.hostTargetIndex = doir.tower.targetIndexOf(build.tower, build.tower.levels[build.tower.host].root);
	immutable targetCount = fp.dynarray.size(build.tower.targets);
	foreach (targetIndex; 0 .. targetCount)
		if (targetIndex != result.hostTargetIndex && result.count < result.order.length) result.order[result.count++] = targetIndex;
	if (result.hostTargetIndex != fp.pointer.notFound && result.count < result.order.length) result.order[result.count++] = result.hostTargetIndex;
	return result;
}

// Lowers and emits one target `targetIndex`, returning false to stop the target loop on error, refusal, or pending.
private bool emitOneTarget(ref Build build, size_t targetIndex, size_t hostTargetIndex, ref size_t activeTarget) {
	auto evaluation = &build.semantics.evaluation;
	auto engine = build.activeEngine;
	immutable isHostOrSlice = build.tower.bundled || targetIndex == hostTargetIndex;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) targetExports;
	scope(exit) fp.dynarray.free(targetExports);
	if (!doir.multitarget.exportsForTarget(build.multiTargetPlan, targetIndex, targetExports)) {
		evaluation.refused = true;
		return false;
	}
	if (!isHostOrSlice && fp.dynarray.size(targetExports) == 0) return true;
	if (targetIndex != activeTarget) {
		if (!switchActiveTarget(build, targetIndex)) return false;
		activeTarget = targetIndex;
	}
	if (!build.tower.bundled && targetIndex == hostTargetIndex) {
		foreach (peerIndex; 0 .. fp.dynarray.size(build.targetEmissions)) {
			if (peerIndex == hostTargetIndex) continue;
			if (!copyThinArtifacts(*evaluation, build.targetEmissions[targetIndex], build.targetEmissions[peerIndex], peerIndex))
				return false;
		}
	}
	build.activeEmission = &build.targetEmissions[targetIndex];
	build.emit.emission = &build.targetEmissions[targetIndex];
	build.emit.hasBaseMark = false;
	build.emit.emitProgramRoot = isHostOrSlice;
	build.emit.exportedEntries = fp.dynarray.slice(targetExports);
	auto bridgeContext = doir.multitarget.BridgeContext(&build.multiTargetPlan, engine.store, targetIndex);
	build.emit.isBridgeCall = &doir.multitarget.isBridgeCallCallback;
	build.emit.resolveBridgeHook = &doir.multitarget.resolveBridgeHookCallback;
	build.emit.bridgeContext = &bridgeContext;
	scope(exit) {
		build.emit.exportedEntries = null;
		build.emit.emitProgramRoot = true;
		build.emit.isBridgeCall = null;
		build.emit.resolveBridgeHook = null;
		build.emit.bridgeContext = null;
	}
	immutable targetRoot = build.tower.levels[build.tower.targets[targetIndex]].root;
	if (doir.query.query!LowerProgram(*engine, LowerProgram.Key([build.subject, targetRoot])) is null) {
		evaluation.refused = true;
		return false;
	}
	cast(void) doir.core.emission.finishContributions(*evaluation, build.targetEmissions[targetIndex]);
	return !evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build);
}

// Multi-target `evaluate` path (`T-Split`, `T-Live`, `T-Bridge`, `T-Order`, `O-Bundle`).
private Outcome evaluateMultiTarget(ref Build build) {
	build.activeEngine.trackDependencies = true;
	const engine = build.activeEngine;
	auto evaluation = &build.semantics.evaluation;
	immutable targetCount = fp.dynarray.size(build.tower.targets);
	build.targetStats = doir.multitarget.TargetStats(targetCount, 0, 0);
	foreach (ref oldEmission; fp.dynarray.slice(build.targetEmissions))
		doir.core.emission.free(oldEmission);
	fp.dynarray.clear(build.targetEmissions);
	foreach (slotIndex; 0 .. targetCount)
		if (!fp.dynarray.pushBack(build.targetEmissions, doir.core.emission.Emission.init)) return Outcome.refused;

	build.semantics.targetEntityHook = &isTargetSpecificEntity;
	build.semantics.targetEntityContext = &build;
	scope(exit) {
		build.semantics.targetEntityHook = null;
		build.semantics.targetEntityContext = null;
		build.activeEmission = null;
		build.emit.emission = &build.emission;
	}

	immutable emitPlan = buildEmitOrder(build);
	size_t activeTarget = (!build.tower.bundled && emitPlan.hostTargetIndex != fp.pointer.notFound)
		? emitPlan.hostTargetIndex : (emitPlan.count > 0 ? emitPlan.order[0] : 0);

	evaluateNonSharedLevels(build);
	if (!evaluation.refused && !reportedError(build)) {
		if (!configureTargetVisibility(build, activeTarget)) evaluation.refused = true;
		else evaluateSharedLevels(build, true);
	}
	foreach (root; fp.dynarray.slice(evaluation.levels))
		if (popcountMask(reachesOfRoot(build, root)) > 1)
			doir.semantics.countLevelSharing(build.semantics, root, build.targetStats.sharedEvaluatedOnce, build.targetStats.perTargetEvaluated);
	if (!evaluation.refused && !reportedError(build))
		if (!doir.multitarget.analyzeLiveness(build.multiTargetPlan, build.tower, *evaluation, build.subject)) evaluation.refused = true;
	checkFormatImports(build);
	if (!evaluation.refused && !reportedError(build))
		if (!doir.multitarget.analyzeBridges(build.multiTargetPlan, build.tower, *evaluation, build.subject)) evaluation.refused = true;

	immutable lowers = evaluation.program != ecrs.registry.invalidEntity
		&& (build.tower.bundled || build.tower.host < fp.dynarray.size(build.tower.levels));
	if (fp.dynarray.size(build.buildRequests) > 0) {
		if (!evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build))
			cast(void) executeBuildRequests(build);
	} else {
		if (lowers && !evaluation.refused && evaluation.pendingAt == ecrs.registry.invalidEntity && !reportedError(build)) {
			foreach (targetIndex; emitPlan.order[0 .. emitPlan.count])
				if (!emitOneTarget(build, targetIndex, emitPlan.hostTargetIndex, activeTarget)) break;
		}
		finalizeMultiTargetArtifacts(build, lowers, emitPlan.order[0 .. emitPlan.count]);
	}
	if (evaluation.poisoned) {
		evaluation.pendingAt = ecrs.registry.invalidEntity;
		if (!evaluation.refused && !reportedError(build))
			cast(void) doir.core.evaluation.report(*evaluation, build.subject, diagnose.Kind.error, "S-Error: cannot lower or build code containing poisoned `compiler.error_type` bindings", "resolve the earlier syntax or semantic error before generating code");
	}
	if (!gatherDiagnostics(build)) evaluation.refused = true;
	cast(void) doir.core.emission.finishContributions(*evaluation, build.emission);
	if (evaluation.refused || engine.refused) return Outcome.refused;
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return Outcome.failed;
	return evaluation.pendingAt == ecrs.registry.invalidEntity ? Outcome.built : Outcome.pending;
}

private void finalizeMultiTargetArtifacts(ref Build build, bool lowers, const(size_t)[] emitOrder) {
	auto evaluation = &build.semantics.evaluation;
	build.activeEmission = &build.emission;
	build.emit.emission = &build.emission;
	if (!lowers || evaluation.refused || evaluation.pendingAt != ecrs.registry.invalidEntity || reportedError(build))
		return;
	if (build.tower.bundled) {
		foreach (sliceIdx, targetIdx; emitOrder)
			if (!copyThinArtifacts(*evaluation, build.emission, build.targetEmissions[targetIdx], sliceIdx))
				return;
		immutable bundleRoot = build.tower.levels[build.tower.bundleLevel].root;
		cast(void) doir.emit.runWriteBundle(build.emit, *evaluation, build.subject, bundleRoot);
	} else {
		foreach (targetIdx; emitOrder)
			if (!doir.core.emission.mergeArtifacts(*evaluation, build.emission, build.targetEmissions[targetIdx]))
				return;
	}
}

private bool isAssemblerRuntimeBuiltin(const(char)[] path) {
	return path == "indicate_return" || path == "argument_count" || path == "argument"
		|| path == "assembler.register_for" || path == "assembler.return_register"
		|| path == "assembler.placed_label" || path == "assembler.label_number"
		|| path == "assembler.frame_size" || path == "assembler.frame_alignment"
		|| path == "assembler.callee_saved_count"
		|| path == "assembler.callee_saved_at" || path == "assembler.stack_offset"
		|| path == "assembler.pin_register" || path == "assembler.share_register"
		|| path == "assembler.clobber_registers";
}

private ecrs.registry.EntityId profileOwnerOf(ref const Build build, ecrs.registry.EntityId site) {
	auto store = build.activeEngine.store;
	if (const parentComp = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, site)) {
		ecrs.registry.EntityId owner = parentComp.parent;
		if (owner != ecrs.registry.invalidEntity && build.activeStrings !is null) {
			if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, owner)) {
				const ownerName = doir.core.strings.text(*build.activeStrings, named.value);
				if (ownerName == "machine" || ownerName == "registers") {
					if (const grand = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, owner))
						if (grand.parent != ecrs.registry.invalidEntity) owner = grand.parent;
				}
			}
		}
		if (owner != ecrs.registry.invalidEntity) return owner;
	}
	immutable levelIdx = towerLevelOf(build, site);
	return levelIdx < fp.dynarray.size(build.tower.levels) ? build.tower.levels[levelIdx].root : ecrs.registry.invalidEntity;
}

private doir.core.host.HookResult foldRegisterRange(ref Build build, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, doir.core.components.semantics.Comptime* result) {
	if (path == "assembler.unified_argument_slots") {
		immutable profileOwner = profileOwnerOf(build, site);
		if (!doir.core.emit.enableUnifiedArgSlots(build.emit.core, profileOwner)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 1, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (path == "assembler.alias_registers") {
		immutable profileOwner = profileOwnerOf(build, site);
		foreach (i; 0 .. given.length) {
			foreach (j; i + 1 .. given.length) {
				if (!doir.core.emit.addRegisterAlias(build.emit.core, profileOwner, cast(uint) given[i].bits, cast(uint) given[j].bits)) {
					evaluation.refused = true;
					return doir.core.host.HookResult.failed;
				}
			}
		}
		*result = given.length ? given[0] : doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	doir.core.regalloc.RegisterRangeKind rangeKind;
	if (fp.string.endsWith(path, "_register_range") && given.length == 2 && parseRegisterRangeKind(path, rangeKind)) {
		immutable profileOwner = profileOwnerOf(build, site);
		if (!doir.core.emit.addRegisterRange(build.emit.core, profileOwner, rangeKind, cast(uint) given[0].bits, cast(uint) given[1].bits)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	} else if (fp.string.endsWith(path, "_registers") && given.length >= 1 && parseRegisterRangeKind(path, rangeKind)) {
		immutable profileOwner = profileOwnerOf(build, site);
		foreach (ref entry; given) {
			immutable reg = cast(uint) entry.bits;
			if (!doir.core.emit.addRegisterRange(build.emit.core, profileOwner, rangeKind, reg, reg)) {
				evaluation.refused = true;
				return doir.core.host.HookResult.failed;
			}
		}
	}
	*result = given.length ? given[0] : doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private bool parseRegisterRangeKind(const(char)[] path, ref doir.core.regalloc.RegisterRangeKind kind) {
	const(char)[] stem = path;
	if (fp.string.endsWith(path, "_register_range")) stem = path[0 .. $ - "_register_range".length];
	else if (fp.string.endsWith(path, "_registers")) stem = path[0 .. $ - "_registers".length];
	else return false;
	if (stem == "assembler.caller_saved") { kind = doir.core.regalloc.RegisterRangeKind.callerSaved; return true; }
	if (stem == "assembler.callee_saved") { kind = doir.core.regalloc.RegisterRangeKind.calleeSaved; return true; }
	if (stem == "assembler.argument") { kind = doir.core.regalloc.RegisterRangeKind.argument; return true; }
	if (stem == "assembler.scratch") { kind = doir.core.regalloc.RegisterRangeKind.scratch; return true; }
	if (stem == "assembler.float_caller_saved") { kind = doir.core.regalloc.RegisterRangeKind.floatCallerSaved; return true; }
	if (stem == "assembler.float_callee_saved") { kind = doir.core.regalloc.RegisterRangeKind.floatCalleeSaved; return true; }
	if (stem == "assembler.float_argument") { kind = doir.core.regalloc.RegisterRangeKind.floatArgument; return true; }
	if (stem == "assembler.float_scratch") { kind = doir.core.regalloc.RegisterRangeKind.floatScratch; return true; }
	if (stem == "assembler.vector_caller_saved") { kind = doir.core.regalloc.RegisterRangeKind.vectorCallerSaved; return true; }
	if (stem == "assembler.vector_callee_saved") { kind = doir.core.regalloc.RegisterRangeKind.vectorCalleeSaved; return true; }
	if (stem == "assembler.vector_argument") { kind = doir.core.regalloc.RegisterRangeKind.vectorArgument; return true; }
	if (stem == "assembler.vector_scratch") { kind = doir.core.regalloc.RegisterRangeKind.vectorScratch; return true; }
	return false;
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

private bool writeArtifact(ref const Build build, const(char)[] directory, ref const doir.core.emission.Artifact artifact) {
	auto path = fp.io.joinPath(directory, fp.string.slice(artifact.path));
	if (path.isNull) return false;
	scope(exit) fp.string.free(path.get);
	const section = &build.emission.sections[artifact.section];
	if ((section.flags & doir.core.emission.SectionFlags.zeroFilled) == 0) return fp.io.writeFile(fp.string.slice(path.get), cast(const(char)[]) doir.core.emission.contents(*section));
	fp.dynarray.DynamicArray!ubyte zeros; // `ubyte.init` is 0, where `char.init` is 0xFF
	scope(exit) fp.dynarray.free(zeros);
	if (fp.dynarray.resize(zeros, cast(size_t) doir.core.emission.size(*section)) is null) return false;
	return fp.io.writeFile(fp.string.slice(path.get), cast(const(char)[]) fp.dynarray.slice(zeros));
}

private bool removeArtifact(const(char)[] directory, ref const doir.core.emission.Artifact artifact) {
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
		auto hint = fp.string.clone(fp.string.slice(error.hint).length ? fp.string.slice(error.hint) : "give -D one whole declaration, as in -D\"platform_linux : compiler.pointer_sized = 1\"");
		if (!message.isNull) out_.message = message.get;
		if (!hint.isNull) out_.note = hint.get;
		if (!message.isNull && !hint.isNull && diagnose.push(manager, out_) !is null) continue;
		diagnose.free(out_);
		return false;
	}
	return true;
}

// Reports that `artifact` of `build` writes the path `first` of `earlier` already does.
private bool reportShared(ref const Build build, ref const doir.core.emission.Artifact artifact, ref const Build earlier, ref const doir.core.emission.Artifact first, ref diagnose.Manager manager) {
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
	static immutable string[1] defines = ["platform_linux : compiler.pointer_sized = 1"];
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "linux : compiler.pointer_sized = platform_linux\nx : std.u8 = 1\n", Role.program, defines[]), "the program's build opens");
		assert(!build.tower.failed, "the tower is well formed");
		assert(evaluate(build) != Outcome.failed, "the program reads the flag");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "backends.doir", "named : compiler.pointer_sized = platform_linux\n", Role.backends, defines[]), "the backends file's build opens");
		assert(!build.tower.failed, "the tower is well formed");
		foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics)) assert(diagnostic.kind != diagnose.Kind.error, "the backends file reads the flag");
	}
	{
		static immutable string[1] broken = ["platform_linux : compiler.pointer_sized ="];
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
	assert(open(build, Prelude.init, "p.doir", "x : std.u64 = 5\ny : std.u64 = std.comptime_to_runtime(x)\nz : std.u64 = std.integer.add(y, y)\n_ : compiler.level = compiler.levels.set_host(targets.mizu)\n_ : _ = std.halt()\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the program builds");
	assert(build.emit.runtimeLines == 3, "its three runtime lines are lowered");
	auto artifacts = artifactsOf(build);
	assert(artifacts.length == 1, "write_object asks for one file");
	assert(fp.string.slice(artifacts[0].path) == "program.mizu", "at the backends file's path");
	const bytes = doir.core.emission.contents(build.emission.sections[artifacts[0].section]);
	assert(bytes.length == 16 + 4 * 16 + 16, "the header, two loads, the add, the halt and the terminator");
	assert(bytes[16] == 0x06, "the constant loads its low half");
	assert(bytes[32] == 0x07, "then its high half");
	assert(bytes[48] == 0x27, "then adds");
	assert(bytes[56] == 2, "into t1");
	assert(bytes[58] == 1, "t0");
	assert(bytes[60] == 1, "plus t0");
	assert(bytes[64] == 0x03, "then halts");
	immutable target = build.tower.levels[build.tower.host].root;
	assert(doir.components.lowering.retiredFor(build.engine, entry(build, 2), target).get, "lowering retired the program's declarations for the host (L-Erase)");
	assert(!doir.components.lowering.retiredFor(build.engine, target, target).get, "and nothing of the levels beneath");
}

@system unittest { // an emulated std primitive (`I-Extern` -> `standard.emulated.doir`) builds and emits its specialized body; a program with no runtime line writes nothing (L-Lower)
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "x : std.u64 = 5\ny : std.u64 = std.comptime_to_runtime(x)\nz : std.u64 = std.integer.maximum(y, y)\n_ : _ = std.halt()\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "max lowers through standard.emulated.doir via I-Extern");
		assert(artifactsOf(build).length == 1, "emits one Mizu artifact");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "x : std.u64 = 5\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "a comptime program builds");
		assert(build.emit.runtimeLines == 0, "and lowers nothing");
		assert(artifactsOf(build).length == 0, "and writes nothing");
	}
}

@system unittest { // a runtime std.if lowers to the host's branch over two labels it numbers, and a comptime one splices its block alone (B-If, B-Label, C-Splice)
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", "_ : compiler.level = compiler.levels.set_host(targets.mizu)\nc : std.u1 = 1\nr : std.u1 = std.comptime_to_runtime(c)\nb : block = {\n\t_ : _ = std.block_result(std.nothing)\n}\n"
		~ "_ : void = std.if(r, b, b)\n_ : void = std.if(c, b, b)\n_ : _ = std.halt()\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the program builds");
	assert(build.emit.emittedLabels == 2, "only the runtime if places labels");
	const bytes = doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	size_t labels = 0, branches = 0;
	for (size_t at = 16; at + 16 <= bytes.length; at += 16) {
		labels += bytes[at] == 0x01;
		branches += bytes[at] == 0x20;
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
		assert(open(build, Prelude.init, "p.doir", "f_t : type = (a: std.u64) -> std.u64\nf : f_t = {\n\t_ : _ = std.return(a)\n}\n"
			~ "c : std.u64 = 5\nr : std.u64 = std.comptime_to_runtime(c)\nx : std.u64 = f(r)\ny : std.u64 = f(x)\n_ : _ = std.halt()\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "the program builds");
		assert(build.emit.emittedFunctions == 1, "f is emitted once");
		assert(build.emit.emittedCalls == 2, "and called twice");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "_ : compiler.level = compiler.levels.set_host(targets.mizu)\nfact : (n: std.u64) -> std.u64 = {\n"
			~ "\tone_c : std.u64 = 1\n\tone : std.u64 = std.comptime_to_runtime(one_c)\n"
			~ "\tdone : std.u1 = std.integer.is_less_equal(n, one)\n"
			~ "\tbase : block = {\n\t\t_ : _ = std.return(one)\n\t}\n"
			~ "\tkeep : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.if(done, base, keep)\n"
			~ "\tprev : std.u64 = std.integer.subtract(n, one)\n"
			~ "\tsub : std.u64 = fact(prev)\n"
			~ "\tprod : std.u64 = std.integer.multiply(n, sub)\n"
			~ "\t_ : _ = std.return(prod)\n}\n"
			~ "five_c : std.u64 = 5\nfive : std.u64 = std.comptime_to_runtime(five_c)\n"
			~ "res : std.u64 = fact(five)\n"
			~ "pinned : compiler.assembler.register = 1\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, res, pinned)\n"
			~ "_ : _ = std.halt()\n"), "recursive factorial opens");
		assert(evaluate(build) == Outcome.built, "recursive factorial builds with saved registers");
		auto loaded = mizu.portable_format.fromPortable(doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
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
		assert(open(build, Prelude.init, "p.doir", "_ : compiler.level = compiler.levels.set_host(targets.mizu)\nlane_count : type = std.types.distinct_copy(std.u8)\n_ : type = std.types.always_comptime(lane_count)\n"
			~ "scale : (T: type, lanes: lane_count, v: T) -> T = {\n\tbits : T = std.numbers.widen(lanes)\n\tfactor : T = std.comptime_to_runtime(bits)\n\tproduct : T = std.integer.multiply(v, factor)\n\t_ : _ = std.return(product)\n}\n"
			~ "four : lane_count = 4\nthree : lane_count = 3\nfive_c : std.u64 = 5\nten_c : std.u64 = 10\nseven_c : std.u64 = 7\n"
			~ "five : std.u64 = std.comptime_to_runtime(five_c)\nten : std.u64 = std.comptime_to_runtime(ten_c)\nseven : std.u64 = std.comptime_to_runtime(seven_c)\n"
			~ "twenty : std.u64 = scale(std.u64, four, five)\nthirty : std.u64 = scale(std.u64, three, ten)\ntwenty_one : std.u64 = scale(std.u64, three, seven)\n"
			~ "r1 : compiler.assembler.register = 30\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, twenty, r1)\n"
			~ "r2 : compiler.assembler.register = 31\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, thirty, r2)\n"
			~ "r3 : compiler.assembler.register = 32\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, twenty_one, r3)\n"
			~ "keep : std.u64 = std.integer.add(twenty, thirty)\ntotal : std.u64 = std.integer.add(keep, twenty_one)\n_ : _ = std.halt()\n"), "the build opens");
		assert(evaluate(build) == Outcome.built, "specialized calls build (C-Specialize, C-RuntimeParam)");
		assert(build.emit.emittedFunctions == 2, "two specializations: four and three lanes");
		assert(build.emit.emittedCalls == 3, "across three calls");
		auto loaded = mizu.portable_format.fromPortable(doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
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
	enum loop(string limit) = "u64_pointer : type = std.types.pointer(std.u64)\nspin : (n: std.u64) -> std.u64 = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tlimit : std.u64 = " ~ limit ~ "\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tone : std.u64 = 1\n\t\tnext : std.u64 = std.integer.add(current, one)\n\t\t_ : std.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tresult : std.u64 = std.pointers.load(cell)\n\t_ : _ = std.return(result)\n}\n"
		~ "zero : std.u64 = 0\nr : std.u64 = spin(zero)\n";
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", loop!"40"), "the build opens");
		assert(evaluate(build) == Outcome.built, "the loop runs at comptime");
		const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
		assert(!value.isNull, "the call has a value");
		assert(value.get.bits == 40, "and counts to 40 on Mizu");
		assert(build.comptime.runs == 1, "in one run");
		foreach (ref section; fp.dynarray.slice(build.emission.sections)) assert(doir.core.emission.size(section) == 0 || fp.string.slice(section.name) == "stack", "its code is cut back out of the host's sections");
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
	enum checkedLoop(string limit) = "u64_pointer : type = std.types.pointer(std.u64)\nrun : (n: std.u64) -> std.u64 = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tlimit : std.u64 = " ~ limit ~ "\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tone : std.u64 = 1\n\t\tnext : std.u64 = std.integer.add(current, one)\n"
		~ "\t\tcap : std.u64 = 10\n\t\tok : std.u1 = std.integer.is_less_equal(next, cap)\n\t\tmsg : std.null_terminated_string = \"loop exceeded bound\"\n\t\t_ : void = std.diagnostics.assert(ok, msg)\n"
		~ "\t\t_ : std.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tcount : std.u64 = std.pointers.load(cell)\n"
		~ "\tfloor : std.u64 = 3\n\tbest : std.u64 = std.integer.maximum(count, floor)\n"
		~ "\tarr : type = std.types.array(std.u8, best)\n\tbits : std.u64 = std.types.size_bits(arr)\n"
		~ "\t_ : _ = std.return(bits)\n}\n"
		~ "zero : std.u64 = 0\nr : std.u64 = run(zero)\n";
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
		enum branchAssert(string start) = "u64_pointer : type = std.types.pointer(std.u64)\ncheck_branch : (n: std.u64) -> std.u64 = {\n"
			~ "\tcell : u64_pointer = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, n)\n"
			~ "\tv : std.u64 = std.pointers.load(cell)\n\tzero : std.u64 = 0\n\tnonzero : std.u1 = std.integer.is_not_equal(v, zero)\n"
			~ "\tbad : block = {\n\t\tno : std.u1 = 0\n\t\tmsg : std.null_terminated_string = \"branch taken\"\n\t\t_ : void = std.diagnostics.assert(no, msg)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\tgood : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.if(nonzero, bad, good)\n\t_ : _ = std.return(v)\n}\n"
			~ "input : std.u64 = " ~ start ~ "\nr : std.u64 = check_branch(input)\n";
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
	enum source = "u64_pointer : type = std.types.pointer(std.u64)\nmake_array : (n: std.u64) -> type = {\n"
		~ "\tcell : u64_pointer = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, n)\n"
		~ "\tmore : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tlimit : std.u64 = 6\n\t\tgoing : std.u1 = std.integer.is_less(current, limit)\n\t\t_ : _ = std.block_result(going)\n\t}\n"
		~ "\tstep : block = {\n\t\tcurrent : std.u64 = std.pointers.load(cell)\n\t\tone : std.u64 = 1\n\t\tnext : std.u64 = std.integer.add(current, one)\n\t\t_ : std.u64 = std.pointers.store(cell, next)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tcount : std.u64 = std.pointers.load(cell)\n"
		~ "\tarr : type = std.types.array(std.u8, count)\n\t_ : _ = std.return(arr)\n}\n"
		~ "zero : std.u64 = 0\nT : type = make_array(zero)\nbits : std.u64 = std.types.size_bits(T)\n";
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "p.doir", source), "type-returning comptime build opens");
	assert(evaluate(build) == Outcome.built, "comptime run returns constructed type");
	const value = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 4));
	assert(!value.isNull, "size_bits folds on the returned type");
	assert(value.get.bits == 48, "6 bytes is 48 bits");
	assert(build.comptime.runs == 1, "one Mizu run constructed the type");
}

@system unittest { // std.types.element_count folds; comptime_to_runtime rejects functions (C-FnType) and runtime values (C-ToRuntime); emitted constant return is C-Term
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "count : std.pointer_sized = 6\narr : type = std.types.array(std.u8, count)\nlen : std.pointer_sized = std.types.element_count(arr)\n"), "array_size build opens");
		assert(evaluate(build) == Outcome.built, "std.types.element_count folds cleanly");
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
		assert(open(build, Prelude.init, "p.doir", "msg : std.null_terminated_string = \"hello\"\nrt : std.null_terminated_string = std.comptime_to_runtime(msg)\n"), "raw string build opens");
		assert(evaluate(build) == Outcome.failed, "raw string literal rejected by comptime_to_runtime");
		assert(fp.string.startsWith(fp.string.slice(build.semantics.evaluation.diagnostics[0].message), "MEM-String:"), "reports MEM-String");
	}
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "p.doir", "msg : std.null_terminated_string = \"hello\"\nslot : std.null_terminated_string = std.static.allocate_read_only(msg)\nrt : std.null_terminated_string = std.comptime_to_runtime(slot)\n_ : _ = std.halt()\n"), "static string build opens");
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
		assert(open(build, Prelude.init, "spill.doir", "sum6 : (a: std.u64, b: std.u64, c: std.u64, d: std.u64) -> std.u64 = {\n"
			~ "\ts1 : std.u64 = std.integer.add(a, b)\n\ts2 : std.u64 = std.integer.add(c, d)\n"
			~ "\ts3 : std.u64 = std.integer.add(a, c)\n\ts4 : std.u64 = std.integer.add(b, d)\n"
			~ "\tp1 : std.u64 = std.integer.add(s1, s2)\n\tp2 : std.u64 = std.integer.add(s3, s4)\n"
			~ "\ttotal : std.u64 = std.integer.add(p1, p2)\n\t_ : _ = std.return(total)\n}\n"
			~ "c1 : std.u64 = 10\nc2 : std.u64 = 20\nc3 : std.u64 = 30\nc4 : std.u64 = 40\n"
			~ "v1 : std.u64 = std.comptime_to_runtime(c1)\nv2 : std.u64 = std.comptime_to_runtime(c2)\n"
			~ "v3 : std.u64 = std.comptime_to_runtime(c3)\nv4 : std.u64 = std.comptime_to_runtime(c4)\n"
			~ "out : std.u64 = sum6(v1, v2, v3, v4)\n"
			~ "r1 : compiler.assembler.register = 1\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, out, r1)\n"
			~ "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
			~ "_ : _ = std.halt()\n"), "spill program opens");
		immutable target = build.tower.levels[build.tower.host].root;
		// Evaluate levels first, then restrict target to 2 allocatable registers + 3 scratch registers before lowering.
		auto levels = fp.dynarray.slice(build.semantics.evaluation.levels);
		foreach_reverse (i, root; levels) {
			if (i == 0 || doir.core.evaluation.fileOf(build.semantics.evaluation, root) is null) continue;
			cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => demand(build, declaration, false))(build.semantics.evaluation, root);
		}
		auto profile = doir.core.emit.targetProfile(build.emit.core, target);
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
		auto loaded = mizu.portable_format.fromPortable(doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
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
		assert(open(build, Prelude.init, "features.doir", "u64_ptr : type = std.types.pointer(std.u64)\n"
			~ "pick : (cond: std.u1, a: std.u64, b: std.u64) -> std.u64 = {\n"
			~ "\tthen_b : block = {\n\t\t_ : _ = std.block_result(a)\n\t}\n"
			~ "\telse_b : block = {\n\t\t_ : _ = std.block_result(b)\n\t}\n"
			~ "\tjoined : std.u64 = std.if(cond, then_b, else_b)\n"
			~ "\t_ : _ = std.return(joined)\n}\n"
			~ "sum_to : (limit: std.u64) -> std.u64 = {\n"
			~ "\tacc : u64_ptr = std.stack.allocate(std.u64)\n"
			~ "\tidx : u64_ptr = std.stack.allocate(std.u64)\n"
			~ "\tz_c : std.u64 = 0\n\tz : std.u64 = std.comptime_to_runtime(z_c)\n"
			~ "\t_ : std.u64 = std.pointers.store(acc, z)\n\t_ : std.u64 = std.pointers.store(idx, z)\n"
			~ "\tmore : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\tg : std.u1 = std.integer.is_less(i, limit)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
			~ "\tstep : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\ts : std.u64 = std.pointers.load(acc)\n"
			~ "\t\tns : std.u64 = std.integer.add(s, i)\n\t\t_ : std.u64 = std.pointers.store(acc, ns)\n"
			~ "\t\to_c : std.u64 = 1\n\t\to : std.u64 = std.comptime_to_runtime(o_c)\n"
			~ "\t\tni : std.u64 = std.integer.add(i, o)\n\t\t_ : std.u64 = std.pointers.store(idx, ni)\n"
			~ "\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.while(more, step)\n\tout : std.u64 = std.pointers.load(acc)\n\t_ : _ = std.return(out)\n}\n"
			~ "yes_c : std.u1 = 1\nyes : std.u1 = std.comptime_to_runtime(yes_c)\n"
			~ "c7 : std.u64 = 7\nc9 : std.u64 = 9\nc6 : std.u64 = 6\n"
			~ "r7 : std.u64 = std.comptime_to_runtime(c7)\nr9 : std.u64 = std.comptime_to_runtime(c9)\nr6 : std.u64 = std.comptime_to_runtime(c6)\n"
			~ "picked : std.u64 = pick(yes, r7, r9)\nlooped : std.u64 = sum_to(r6)\n"
			~ "reg1 : compiler.assembler.register = 30\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, picked, reg1)\n"
			~ "reg2 : compiler.assembler.register = 31\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, looped, reg2)\n"
			~ "keep : std.u64 = std.integer.add(picked, looped)\n_ : compiler.level = compiler.levels.set_host(targets.mizu)\n_ : _ = std.halt()\n"), "features build opens");
		assert(evaluate(build) == Outcome.built, "features program builds cleanly");
		auto loaded = mizu.portable_format.fromPortable(doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]));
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
		enum versionOne = "foo : (x: std.u64) -> std.u64 = {\n\tone_c : std.u64 = 1\n\tone : std.u64 = std.comptime_to_runtime(one_c)\n\tout : std.u64 = std.integer.add(x, one)\n\t_ : _ = std.return(out)\n}\n"
			~ "bar : (x: std.u64) -> std.u64 = {\n\ttwo_c : std.u64 = 2\n\ttwo : std.u64 = std.comptime_to_runtime(two_c)\n\tout : std.u64 = std.integer.add(x, two)\n\t_ : _ = std.return(out)\n}\n";
		enum versionTwo = "foo : (x: std.u64) -> std.u64 = {\n\tthree_c : std.u64 = 3\n\tthree : std.u64 = std.comptime_to_runtime(three_c)\n\tout : std.u64 = std.integer.add(x, three)\n\t_ : _ = std.return(out)\n}\n"
			~ "bar : (x: std.u64) -> std.u64 = {\n\ttwo_c : std.u64 = 2\n\ttwo : std.u64 = std.comptime_to_runtime(two_c)\n\tout : std.u64 = std.integer.add(x, two)\n\t_ : _ = std.return(out)\n}\n";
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
		~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.mizu.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.mizu.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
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
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_inspect.machine.std_schedule)\n}\n";

	assert(fp.io.writeFile("bin/slice5_backends.doir", writerBackends), "writes temp backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice5_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice5_prog.doir", "// backends: bin/slice5_backends.doir\n"
		~ "msg : std.null_terminated_string = \"Hi!\"\n"
		~ "slot : std.null_terminated_string = std.static.allocate_read_only(msg)\n"
		~ "rt : std.null_terminated_string = std.comptime_to_runtime(slot)\n"
		~ "_ : _ = std.halt()\n"), "slice5 program opens");
	assert(evaluate(build) == Outcome.built, "slice5 program builds with writer floor queries");
	assert(artifactsOf(build).length == 1, "one summary artifact emitted");
	const bytes = doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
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
		~ "\t\t_ : compiler.assembler.register = compiler.assembler.caller_saved_register_range(r0, r7)\n"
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
		~ "\tos_path : compiler.byte_pointer = \"../reference/operating_system.doir\"\n"
		~ "\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport flat : compiler.level = compiler.levels.make(abstract_target)\n"
		~ "\tstd_sched : compiler.byte_pointer = \"inline_functions\"\n"
		~ "\tsched : compiler.byte_pointer = \"sequential(assign_registers, materialize_immediates, materialize_labels, lower_functions, place_sections, write_object)\"\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(flat, compiler.levels.builtin, sched)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, flat, std_sched)\n}\n";

	assert(fp.io.writeFile("bin/slice6_backends.doir", nonMizuBackends), "writes non-Mizu backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice6_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice6_prog.doir", "// backends: bin/slice6_backends.doir\n"
		~ "u64_ptr : type = std.types.pointer(std.u64)\n"
		~ "sum_to : (limit: std.u64) -> std.u64 = {\n"
		~ "\tacc : u64_ptr = std.stack.allocate(std.u64)\n\tidx : u64_ptr = std.stack.allocate(std.u64)\n"
		~ "\tz : std.u64 = 0\n\t_ : std.u64 = std.pointers.store(acc, z)\n\t_ : std.u64 = std.pointers.store(idx, z)\n"
		~ "\tmore : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\tg : std.u1 = std.integer.is_less(i, limit)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
		~ "\tstep : block = {\n\t\ti : std.u64 = std.pointers.load(idx)\n\t\ts : std.u64 = std.pointers.load(acc)\n"
		~ "\t\tns : std.u64 = std.integer.add(s, i)\n\t\t_ : std.u64 = std.pointers.store(acc, ns)\n"
		~ "\t\tone : std.u64 = 1\n\t\tni : std.u64 = std.integer.add(i, one)\n\t\t_ : std.u64 = std.pointers.store(idx, ni)\n"
		~ "\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(more, step)\n\tout : std.u64 = std.pointers.load(acc)\n\t_ : _ = std.return(out)\n}\n"
		~ "six : std.u64 = 6\nfolded : std.u64 = sum_to(six)\n"
		~ "_ : void = tiny.emit_marker()\n"), "non-Mizu target build opens");
	assert(evaluate(build) == Outcome.built, "comptime loop and looping write_object both run on non-Mizu target");
	const folded = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
	assert(!folded.isNull, "sum_to folded at comptime");
	assert(folded.get.bits == 15, "sum(0..5) == 15 on target-independent Mizu bridge");
	assert(artifactsOf(build).length == 1, "looping write_object emitted one artifact");
	const bytes = doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
	assert(bytes.length == 2, "looping write_object doubled the 1-byte halt marker");
	assert(bytes[0] == 0x5A, "first copied byte");
	assert(bytes[1] == 0x5A, "second copied byte");
}

version(unittest) {
	private enum x64FlatBackends = "x64_flat : namespace = {\n"
		~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.x86.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.x86_64.sysv.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\toutput_path : compiler.byte_pointer = \"x64_prog.bin\"\n"
		~ "\tformat_path : compiler.byte_pointer = \"../formats/format.flat.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport x64 : compiler.level = compiler.levels.make(x64_flat)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(x64, compiler.levels.builtin, x64_flat.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, x64, x64_flat.machine.std_schedule)\n}\n";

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
		const bytes = doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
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
	enum sourceText = "fact : (n: std.u64) -> std.u64 = {\n"
		~ "\tone : std.u64 = 1\n\tr_one : std.u64 = std.comptime_to_runtime(one)\n"
		~ "\tbase : std.u1 = std.integer.is_less_equal(n, r_one)\n"
		~ "\tt : block = {\n\t\t_ : _ = std.block_result(r_one)\n\t}\n"
		~ "\tf : block = {\n\t\tprev : std.u64 = std.integer.subtract(n, r_one)\n"
		~ "\t\tsub : std.u64 = fact(prev)\n\t\tprod : std.u64 = std.integer.multiply(n, sub)\n"
		~ "\t\t_ : _ = std.block_result(prod)\n\t}\n"
		~ "\tans : std.u64 = std.if(base, t, f)\n\t_ : _ = std.return(ans)\n}\n"
		~ "weighted8 : (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64, h: std.u64) -> std.u64 = {\n"
		~ "\t%2 : std.u64 = 2\n\t%3 : std.u64 = 3\n\t%4 : std.u64 = 4\n\t%5 : std.u64 = 5\n\t%6 : std.u64 = 6\n\t%7 : std.u64 = 7\n\t%8 : std.u64 = 8\n"
		~ "\tr2 : std.u64 = std.comptime_to_runtime(%2)\n\tr3 : std.u64 = std.comptime_to_runtime(%3)\n\tr4 : std.u64 = std.comptime_to_runtime(%4)\n"
		~ "\tr5 : std.u64 = std.comptime_to_runtime(%5)\n\tr6 : std.u64 = std.comptime_to_runtime(%6)\n\tr7 : std.u64 = std.comptime_to_runtime(%7)\n\tr8 : std.u64 = std.comptime_to_runtime(%8)\n"
		~ "\tp2 : std.u64 = std.integer.multiply(b, r2)\n\ts0 : std.u64 = std.integer.add(a, p2)\n"
		~ "\tp3 : std.u64 = std.integer.multiply(c, r3)\n\ts1 : std.u64 = std.integer.add(s0, p3)\n"
		~ "\tp4 : std.u64 = std.integer.multiply(d, r4)\n\ts2 : std.u64 = std.integer.add(s1, p4)\n"
		~ "\tp5 : std.u64 = std.integer.multiply(e, r5)\n\ts3 : std.u64 = std.integer.add(s2, p5)\n"
		~ "\tp6 : std.u64 = std.integer.multiply(f, r6)\n\ts4 : std.u64 = std.integer.add(s3, p6)\n"
		~ "\tp7 : std.u64 = std.integer.multiply(g, r7)\n\ts5 : std.u64 = std.integer.add(s4, p7)\n"
		~ "\tp8 : std.u64 = std.integer.multiply(h, r8)\n\ts6 : std.u64 = std.integer.add(s5, p8)\n"
		~ "\t_ : _ = std.return(s6)\n}\n"
		~ "odd7 : (a: std.u64, b: std.u64, c: std.u64, d: std.u64, e: std.u64, f: std.u64, g: std.u64) -> std.u64 = {\n"
		~ "\tab : std.u64 = std.integer.add(a, b)\n\tcd : std.u64 = std.integer.add(c, d)\n"
		~ "\tef : std.u64 = std.integer.add(e, f)\n\tabcd : std.u64 = std.integer.add(ab, cd)\n"
		~ "\tefg : std.u64 = std.integer.add(ef, g)\n\ts : std.u64 = std.integer.add(abcd, efg)\n"
		~ "\t_ : _ = std.return(s)\n}\n"
		~ "c1 : std.u64 = 1\nc2 : std.u64 = 2\nc3 : std.u64 = 3\nc4 : std.u64 = 4\nc5 : std.u64 = 5\nc6 : std.u64 = 6\nc7 : std.u64 = 7\nc8 : std.u64 = 8\n"
		~ "v1 : std.u64 = std.comptime_to_runtime(c1)\nv2 : std.u64 = std.comptime_to_runtime(c2)\nv3 : std.u64 = std.comptime_to_runtime(c3)\nv4 : std.u64 = std.comptime_to_runtime(c4)\n"
		~ "v5 : std.u64 = std.comptime_to_runtime(c5)\nv6 : std.u64 = std.comptime_to_runtime(c6)\nv7 : std.u64 = std.comptime_to_runtime(c7)\nv8 : std.u64 = std.comptime_to_runtime(c8)\n"
		~ "r_fact : std.u64 = fact(v5)\n"
		~ "r_w8 : std.u64 = weighted8(v1, v2, v3, v4, v5, v6, v7, v8)\n"
		~ "r_o7 : std.u64 = odd7(v1, v2, v3, v4, v5, v6, v7)\n"
		~ "neg15 : std.i64 = -15\nfour_i : std.i64 = 4\none_i : std.i64 = 1\n"
		~ "rn15 : std.i64 = std.comptime_to_runtime(neg15)\nr4i : std.i64 = std.comptime_to_runtime(four_i)\nr1i : std.i64 = std.comptime_to_runtime(one_i)\n"
		~ "q : std.i64 = std.integer.divide(rn15, r4i)\nrem : std.i64 = std.integer.remainder(rn15, r4i)\n"
		~ "sh : std.i64 = std.shift_right(rn15, r1i)\n"
		~ "qr : std.i64 = std.integer.add(q, rem)\nqrs : std.i64 = std.integer.add(qr, sh)\n"
		~ "s_neg : std.i64 = std.integer.negate(qrs)\n"
		~ "s_u : std.u64 = std.reinterpret_bits(s_neg)\n"
		~ "t1 : std.u64 = std.integer.add(r_fact, r_w8)\nt2 : std.u64 = std.integer.add(r_o7, s_u)\n"
		~ "total : std.u64 = std.integer.add(t1, t2)\n"
		~ "_ : std.u64 = std.return(total)\n";
	immutable result = buildAndRunX64(sourceText);
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			// fact(5)=120, weighted8(1..8)=204, odd7(1..7)=28, -(-3 + -3 + -8)=14 -> 366
			assert(result == 366, "native x86-64 recursion, stack args, signed div/rem/sar return 366");
		}
	}
}

@system unittest { // Slice 7b: x86_64.doir executes spills, SSE2 floats/conversions/NaN, static read_only lea, while loops, stack.allocate, and pointers natively
	enum sourceText = "id : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\n"
		~ "spill_sum : (seed: std.u64) -> std.u64 = {\n"
		~ "\tc1 : std.u64 = 1\nc2 : std.u64 = 2\nc3 : std.u64 = 3\nc4 : std.u64 = 4\nc5 : std.u64 = 5\nc6 : std.u64 = 6\nc7 : std.u64 = 7\n"
		~ "\tc8 : std.u64 = 8\nc9 : std.u64 = 9\nc10 : std.u64 = 10\nc11 : std.u64 = 11\nc12 : std.u64 = 12\nc13 : std.u64 = 13\nc14 : std.u64 = 14\n"
		~ "\tv1 : std.u64 = std.comptime_to_runtime(c1)\nv2 : std.u64 = std.comptime_to_runtime(c2)\nv3 : std.u64 = std.comptime_to_runtime(c3)\nv4 : std.u64 = std.comptime_to_runtime(c4)\n"
		~ "\tv5 : std.u64 = std.comptime_to_runtime(c5)\nv6 : std.u64 = std.comptime_to_runtime(c6)\nv7 : std.u64 = std.comptime_to_runtime(c7)\nv8 : std.u64 = std.comptime_to_runtime(c8)\n"
		~ "\tv9 : std.u64 = std.comptime_to_runtime(c9)\nv10 : std.u64 = std.comptime_to_runtime(c10)\nv11 : std.u64 = std.comptime_to_runtime(c11)\nv12 : std.u64 = std.comptime_to_runtime(c12)\n"
		~ "\tv13 : std.u64 = std.comptime_to_runtime(c13)\nv14 : std.u64 = std.comptime_to_runtime(c14)\n"
		~ "\tv1s : std.u64 = std.integer.add(v1, seed)\n"
		~ "\tping : std.u64 = id(v1s)\n"
		~ "\ta1 : std.u64 = std.integer.add(ping, v2)\n\ta2 : std.u64 = std.integer.add(v3, v4)\n\ta : std.u64 = std.integer.add(a1, a2)\n"
		~ "\tb1 : std.u64 = std.integer.add(v5, v6)\n\tb2 : std.u64 = std.integer.add(v7, v8)\n\tb : std.u64 = std.integer.add(b1, b2)\n"
		~ "\tc1s : std.u64 = std.integer.add(v9, v10)\n\tc2s : std.u64 = std.integer.add(v11, v12)\n\tc : std.u64 = std.integer.add(c1s, c2s)\n"
		~ "\td : std.u64 = std.integer.add(v13, v14)\n"
		~ "\tab : std.u64 = std.integer.add(a, b)\n\tcd : std.u64 = std.integer.add(c, d)\n\tout : std.u64 = std.integer.add(ab, cd)\n\t_ : _ = std.return(out)\n}\n"
		~ "float_check : (bias: std.u64) -> std.u64 = {\n"
		~ "\ta : std.f64 = 3.5\nb : std.f64 = 2.5\nc : std.f64 = 4.0\nd : std.f64 = 2.0\ne : std.f64 = 16.0\n"
		~ "\tra : std.f64 = std.comptime_to_runtime(a)\nrb : std.f64 = std.comptime_to_runtime(b)\n"
		~ "\trc : std.f64 = std.comptime_to_runtime(c)\nrd : std.f64 = std.comptime_to_runtime(d)\nre : std.f64 = std.comptime_to_runtime(e)\n"
		~ "\tsum : std.f64 = std.float.add(ra, rb)\n\tprod : std.f64 = std.float.multiply(sum, rc)\n"
		~ "\tquo : std.f64 = std.float.divide(prod, rd)\n\trt : std.f64 = std.square_root(re)\n"
		~ "\tcalc : std.f64 = std.float.add(quo, rt)\n"
		~ "\ts_flt : std.f32 = std.numbers.float_convert(calc)\n\tw_flt : std.f64 = std.numbers.float_convert(s_flt)\n"
		~ "\tas_u64 : std.u64 = std.numbers.float_convert(w_flt)\n\tout : std.u64 = std.integer.add(as_u64, bias)\n\t_ : _ = std.return(out)\n}\n"
		~ "msg : std.null_terminated_string = \"Hello\"\n"
		~ "ro_msg : std.null_terminated_string = std.static.allocate_read_only(msg)\n"
		~ "ptr : std.null_terminated_string = std.comptime_to_runtime(ro_msg)\n"
		~ "u64_ptr : type = std.types.pointer(std.u64)\n"
		~ "acc : u64_ptr = std.stack.allocate(std.u64)\nidx : u64_ptr = std.stack.allocate(std.u64)\n"
		~ "z : std.u64 = 0\none : std.u64 = 1\nfive : std.u64 = 5\n"
		~ "rz : std.u64 = std.comptime_to_runtime(z)\nr1 : std.u64 = std.comptime_to_runtime(one)\nr5 : std.u64 = std.comptime_to_runtime(five)\n"
		~ "_ : std.u64 = std.pointers.store(acc, rz)\n_ : std.u64 = std.pointers.store(idx, rz)\n"
		~ "more : block = {\n\ti : std.u64 = std.pointers.load(idx)\n\tg : std.u1 = std.integer.is_less(i, r5)\n\t_ : _ = std.block_result(g)\n}\n"
		~ "step : block = {\n\ti : std.u64 = std.pointers.load(idx)\n\tp : std.null_terminated_string = std.pointers.element_pointer(ptr, i)\n"
		~ "\tch : std.u8 = std.pointers.load(p)\n\tchw : std.u64 = std.numbers.widen(ch)\n"
		~ "\ts : std.u64 = std.pointers.load(acc)\n\tns : std.u64 = std.integer.add(s, chw)\n\t_ : std.u64 = std.pointers.store(acc, ns)\n"
		~ "\tni : std.u64 = std.integer.add(i, r1)\n\t_ : std.u64 = std.pointers.store(idx, ni)\n\t_ : _ = std.block_result(std.nothing)\n}\n"
		~ "_ : void = std.while(more, step)\n"
		~ "str_sum : std.u64 = std.pointers.load(acc)\n"
		~ "r_spill : std.u64 = spill_sum(rz)\n"
		~ "r_flt : std.u64 = float_check(rz)\n"
		~ "t1 : std.u64 = std.integer.add(str_sum, r_spill)\n"
		~ "total : std.u64 = std.integer.add(t1, r_flt)\n"
		~ "_ : std.u64 = std.return(total)\n";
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
		~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.x86.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.x86_64.sysv.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\toutput_path : compiler.byte_pointer = \"image.hex\"\n"
		~ "\tformat_path : compiler.byte_pointer = \"../formats/format.hex.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
		~ "\tbase_addr : compiler.pointer_sized = 0x10000\n\t_ : compiler.section = compiler.sections.set_address(object.code, base_addr)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport hex : compiler.level = compiler.levels.make(x64_hex)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(hex, compiler.levels.builtin, x64_hex.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, hex, x64_hex.machine.std_schedule)\n}\n";
	assert(fp.io.writeFile("bin/slice8_hex_backends.doir", hexBackends), "writes hex backends");
	scope(exit) cast(void) fp.io.removeFile("bin/slice8_hex_backends.doir");
	Build build;
	scope(exit) free(build);
	assert(open(build, Prelude.init, "slice8_hex.doir", "// backends: bin/slice8_hex_backends.doir\n"
		~ "msg : std.null_terminated_string = \"Hi\"\nro : std.null_terminated_string = std.static.allocate_read_only(msg)\n"
		~ "bss_t : type = std.types.pointer(std.u64)\nbss : bss_t = std.static.allocate(std.u64)\n"
		~ "ptr : std.null_terminated_string = std.comptime_to_runtime(ro)\nch : std.u8 = std.pointers.load(ptr)\n"
		~ "wide : std.u64 = std.numbers.widen(ch)\n_ : std.u64 = std.return(wide)\n"), "opens hex test program");
	assert(evaluate(build) == Outcome.built, "builds hex image cleanly");
	assert(artifactsOf(build).length == 1, "emits one hex artifact");
	const text = cast(const(char)[]) doir.core.emission.contents(build.emission.sections[artifactsOf(build)[0].section]);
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
	const freeBytes = doir.core.emission.contents(freeBuild.emission.sections[artifactsOf(freeBuild)[0].section]);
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
	const dynBytes = doir.core.emission.contents(dynBuild.emission.sections[artifactsOf(dynBuild)[0].section]);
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
	const refBackendCache = doir.module_cache.backendCachePath(cacheDir, "builtin.doir").get;
	scope(exit) fp.string.free(refBackendCache);
	const refBackendMeta = fp.string.joined(fp.string.slice(refBackendCache), ".meta").get;
	scope(exit) fp.string.free(refBackendMeta);
	cast(void) fp.io.removeFile(cacheDir ~ "/_std/standard.bin.doir");
	auto openedStd = fp.io.directory.openDirectory(cacheDir ~ "/_std");
	if (openedStd.error == fp.os.OsError.none) {
		scope(exit) cast(void) fp.io.directory.closeDirectory(openedStd.directory);
		char[256] nameBuf;
		for (;;) {
			immutable nameLen = fp.io.directory.nextEntry(openedStd.directory, nameBuf[]);
			if (nameLen <= 0 || cast(size_t) nameLen > nameBuf.length) break;
			if (auto stale = fp.string.joined(cacheDir, "/_std/", nameBuf[0 .. cast(size_t) nameLen])) {
				scope(exit) fp.string.free(stale.get);
				cast(void) fp.io.removeFile(fp.string.slice(stale.get));
			}
		}
	}
	cast(void) fp.io.removeFile(fp.string.slice(refBackendCache));
	cast(void) fp.io.removeFile(fp.string.slice(refBackendMeta));
	cast(void) fp.io.removeFile(cacheDir ~ "/leaf.bin.doir");
	cast(void) fp.io.removeFile(cacheDir ~ "/mid.bin.doir");
	scope(exit) {
		cast(void) fp.io.removeFile(leafPath);
		cast(void) fp.io.removeFile(midPath);
		cast(void) fp.io.removeFile(appPath);
		cast(void) fp.io.removeFile(cacheDir ~ "/_std/standard.bin.doir");
		auto cleanupStd = fp.io.directory.openDirectory(cacheDir ~ "/_std");
		if (cleanupStd.error == fp.os.OsError.none) {
			scope(exit) cast(void) fp.io.directory.closeDirectory(cleanupStd.directory);
			char[256] nameBuf;
			for (;;) {
				immutable nameLen = fp.io.directory.nextEntry(cleanupStd.directory, nameBuf[]);
				if (nameLen <= 0 || cast(size_t) nameLen > nameBuf.length) break;
				if (auto stale = fp.string.joined(cacheDir, "/_std/", nameBuf[0 .. cast(size_t) nameLen])) {
					scope(exit) fp.string.free(stale.get);
					cast(void) fp.io.removeFile(fp.string.slice(stale.get));
				}
			}
		}
		cast(void) fp.io.removeFile(fp.string.slice(refBackendCache));
		cast(void) fp.io.removeFile(fp.string.slice(refBackendMeta));
		cast(void) fp.io.removeFile(cacheDir ~ "/leaf.bin.doir");
		cast(void) fp.io.removeFile(cacheDir ~ "/mid.bin.doir");
	}

	enum leafV1 = "export tag : std.u64 = 7\n"
		~ "export compute : (x: std.u64) -> std.u64 = {\n"
		~ "\tc : std.u64 = 10\n"
		~ "\tr : std.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum leafV2BodyOnly = "export tag : std.u64 = 7\n"
		~ "export compute : (x: std.u64) -> std.u64 = {\n"
		~ "\t// body edit only: exported interface stays identical\n"
		~ "\tc : std.u64 = 25\n"
		~ "\tr : std.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum leafV3Interface = "export tag : std.u64 = 9\n"
		~ "export compute : (x: std.u64) -> std.u64 = {\n"
		~ "\tc : std.u64 = 25\n"
		~ "\tr : std.u64 = std.integer.add(x, c)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum midSrc = "leaf : namespace = {\n\tp : std.null_terminated_string = \"leaf.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "export combine : (x: std.u64) -> std.u64 = {\n"
		~ "\ta : std.u64 = leaf.compute(x)\n"
		~ "\tr : std.u64 = std.integer.add(a, leaf.tag)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";
	enum appSrc = "mid : namespace = {\n\tp : std.null_terminated_string = \"mid.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "in_val : std.u64 = 3\n"
		~ "export answer : std.u64 = mid.combine(in_val)\n";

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

@system unittest { // Phase 12 Slice 3: user bind_pass L-Sema checks, read-only M-Freeze enforcement, L-Bind visibility, and incremental CheckEntity memoization
	enum rulesPrefix = "rules : namespace = {\n"
		~ "\tsecret : () -> std.u64 = {\n\t\tv : std.u64 = 1\n\t\t_ : _ = std.return(v)\n\t}\n"
		~ "\tforbid_secret : (entity: std.meta.entity) -> void = {\n"
		~ "\t\tis_c : std.u1 = std.meta.builder.is_call(entity)\n"
		~ "\t\tcheck_target : block = {\n"
		~ "\t\t\tcallee : std.meta.entity = std.meta.builder.callee(entity)\n"
		~ "\t\t\tbanned : std.meta.entity = std.meta.entity_of(secret)\n"
		~ "\t\t\tmatched : std.u1 = std.integer.is_equal(callee, banned)\n"
		~ "\t\t\tfail_branch : block = {\n"
		~ "\t\t\t\tloc : std.meta.source_location.location = std.meta.source_location.get(entity)\n"
		~ "\t\t\t\tmsg : std.null_terminated_string = \"L-Sema: calls to rules.secret are forbidden\"\n"
		~ "\t\t\t\thelp : std.null_terminated_string = \"remove the call to rules.secret\"\n"
		~ "\t\t\t\t_ : void = std.diagnostics.error(msg, help, loc)\n"
		~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t}\n"
			~ "\t\t\tok_branch : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t\t_ : void = std.if(matched, fail_branch, ok_branch)\n"
		~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t}\n"
		~ "\t\tskip_branch : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t_ : void = std.if(is_c, check_target, skip_branch)\n"
		~ "\t\t_ : _ = std.return(std.nothing)\n"
		~ "\t}\n"
		~ "\tcheck_name : compiler.byte_pointer = \"forbid_secret\"\n"
		~ "\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(forbid_secret, check_name)\n"
		~ "}\n"
		~ "rules_level : compiler.level = compiler.levels.make(rules)\n"
		~ "prog_level : compiler.level = compiler.levels.this_file()\n"
		~ "empty_sched : compiler.byte_pointer = \"\"\n"
		~ "_ : compiler.level = compiler.levels.lower_to(prog_level, rules_level, empty_sched)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(rules_level, std.level, empty_sched)\n"
		~ "_ : compiler.level = compiler.levels.check(prog_level, rules.check_name)\n";

	// 1. User L-Sema check rejects a forbidden call inside a program function.
	{
		Build bad;
		scope(exit) free(bad);
		assert(open(bad, Prelude.init, "bad_check.doir", rulesPrefix
			~ "caller : () -> std.u64 = {\n\tx : std.u64 = rules.secret()\n\t_ : _ = std.return(x)\n}\n"), "opens failing L-Sema test");
		assert(evaluate(bad) == Outcome.failed, "user bind_pass check rejects forbidden call");
		bool foundDiagnostic = false;
		foreach (ref diagnostic; fp.dynarray.slice(bad.semantics.evaluation.diagnostics))
			if (fp.string.contains(fp.string.slice(diagnostic.message), "rules.secret are forbidden")) foundDiagnostic = true;
		assert(foundDiagnostic, "reported custom std.diagnostics.error from user check");
	}

	// 2. Clean program passes the same user check.
	{
		Build good;
		scope(exit) free(good);
		assert(open(good, Prelude.init, "good_check.doir", rulesPrefix
			~ "foo : () -> std.u64 = {\n\tx : std.u64 = 7\n\t_ : _ = std.return(x)\n}\n"), "opens passing L-Sema test");
		assert(evaluate(good) == Outcome.built, "clean program passes user bind_pass check");
	}

	// 3. Attempting IR mutation inside an L-Sema check fails with M-Freeze.
	{
		enum mutatingCheck = "mut_rules : namespace = {\n"
			~ "\ttarget_fn : () -> std.u64 = {\n\t\tv : std.u64 = 1\n\t\t_ : _ = std.return(v)\n\t}\n"
			~ "\tbad_mut : (entity: std.meta.entity) -> void = {\n"
			~ "\t\tis_c : std.u1 = std.meta.builder.is_call(entity)\n"
			~ "\t\ttry_mut : block = {\n"
			~ "\t\t\trepl : std.meta.entity = std.meta.entity_of(target_fn)\n"
			~ "\t\t\t_ : std.meta.entity = std.meta.builder.replace_callee(entity, repl)\n"
			~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
			~ "\t\t}\n"
			~ "\t\tskip : block = { _ : _ = std.block_result(std.nothing) ; }\n"
			~ "\t\t_ : void = std.if(is_c, try_mut, skip)\n"
			~ "\t\t_ : _ = std.return(std.nothing)\n"
			~ "\t}\n"
			~ "\tname : compiler.byte_pointer = \"bad_mut\"\n"
			~ "\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(bad_mut, name)\n"
			~ "}\n"
			~ "mut_level : compiler.level = compiler.levels.make(mut_rules)\n"
			~ "p_level : compiler.level = compiler.levels.this_file()\n"
			~ "es : compiler.byte_pointer = \"\"\n"
			~ "_ : compiler.level = compiler.levels.lower_to(p_level, mut_level, es)\n"
			~ "_ : compiler.level = compiler.levels.lower_to(mut_level, std.level, es)\n"
			~ "_ : compiler.level = compiler.levels.check(p_level, mut_rules.name)\n"
			~ "caller : () -> std.u64 = {\n\tx : std.u64 = mut_rules.target_fn()\n\t_ : _ = std.return(x)\n}\n";
		Build frozen;
		scope(exit) free(frozen);
		assert(open(frozen, Prelude.init, "frozen_check.doir", mutatingCheck), "opens M-Freeze check test");
		assert(evaluate(frozen) == Outcome.failed, "mutating IR inside L-Sema check fails");
		bool foundFreeze = false;
		foreach (ref diagnostic; fp.dynarray.slice(frozen.semantics.evaluation.diagnostics))
			if (fp.string.contains(fp.string.slice(diagnostic.message), "M-Freeze:")) foundFreeze = true;
		assert(foundFreeze, "reports M-Freeze when L-Sema check tries to mutate IR");
	}

	// 4. Incremental CheckEntity memoization: editing foo re-runs CheckEntity for foo only, never untouched bar.
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "inc_check.doir");
		enum v1 = rulesPrefix
			~ "foo : () -> std.u64 = {\n\tx : std.u64 = 1\n\t_ : _ = std.return(x)\n}\n"
			~ "bar : () -> std.u64 = {\n\ty : std.u64 = 2\n\t_ : _ = std.return(y)\n}\n";
		enum v2 = rulesPrefix
			~ "foo : () -> std.u64 = {\n\tx : std.u64 = 9\n\t_ : _ = std.return(x)\n}\n"
			~ "bar : () -> std.u64 = {\n\ty : std.u64 = 2\n\t_ : _ = std.return(y)\n}\n";
		assert(doir.source.commit(engine, strings, file, v1) == 0, "commits check v1");
		Build inc;
		scope(exit) free(inc);
		assert(openCommitted(inc, engine, strings, Prelude.init, file), "opens incremental check build");
		assert(evaluate(inc) == Outcome.built, "initial checked build succeeds");
		immutable checkSite = inc.tower.checks[0].site;
		immutable root = doir.source.rootOf(engine, file);
		const topEntries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related);
		immutable fooEntity = topEntries[$ - 2];
		immutable barEntity = topEntries[$ - 1];

		checkEntityRuns = 0;
		const fooCached = doir.query.query!CheckEntity(engine, CheckEntity.Key([checkSite, fooEntity]));
		const barCached = doir.query.query!CheckEntity(engine, CheckEntity.Key([checkSite, barEntity]));
		assert(fooCached !is null, "foo check returned a value");
		assert(*fooCached, "foo check passed");
		assert(barCached !is null, "bar check returned a value");
		assert(*barCached, "bar check passed");
		assert(checkEntityRuns == 0, "both foo and bar hit memoized CheckEntity");

		assert(doir.source.commit(engine, strings, file, v2) == 0, "commits edit to foo body only");
		const fooAfter = doir.query.query!CheckEntity(engine, CheckEntity.Key([checkSite, fooEntity]));
		const barAfter = doir.query.query!CheckEntity(engine, CheckEntity.Key([checkSite, barEntity]));
		assert(fooAfter !is null, "foo re-check returned a value");
		assert(*fooAfter, "foo re-checked cleanly");
		assert(barAfter !is null, "bar re-check returned a value");
		assert(*barAfter, "bar stayed valid");
		assert(checkEntityRuns == 1, "editing foo re-ran CheckEntity for foo only and zero times for untouched bar");
	}
}

@system unittest { // Phase 12 Slice 4: custom DSL level lowered via bind_pass + std.meta.builder.* onto Mizu and x86-64 native, until_stable convergence, and zero implicit write_object
	static import mizu.opcode;
	static import mizu.portable_format;
	enum dslHeader = "dsl : namespace = {\n"
		~ "\tadd_ten : (x: std.u64) -> std.u64\n"
		~ "\tadd_twenty : (x: std.u64) -> std.u64\n"
		~ "\tlower_step : (entity: std.meta.entity) -> void = {\n"
		~ "\t\tis_c : std.u1 = std.meta.builder.is_call(entity)\n"
		~ "\t\tcheck_call : block = {\n"
		~ "\t\t\tcallee : std.meta.entity = std.meta.builder.callee(entity)\n"
		~ "\t\t\ttarget20 : std.meta.entity = std.meta.entity_of(add_twenty)\n"
		~ "\t\t\tis20 : std.u1 = std.integer.is_equal(callee, target20)\n"
		~ "\t\t\tstep20 : block = {\n"
		~ "\t\t\t\tblk : std.meta.entity = std.meta.builder.parent(entity)\n"
		~ "\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.u64)\n"
		~ "\t\t\t\ta10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
		~ "\t\t\t\tzero_idx : std.u64 = 0\n"
		~ "\t\t\t\torig_arg : std.meta.entity = std.meta.argument(entity, zero_idx)\n"
		~ "\t\t\t\tinner : std.meta.entity = std.meta.builder.create_call(blk, entity, u64_t, a10)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.append_argument(inner, orig_arg)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.replace_callee(entity, a10)\n"
		~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.replace_argument(entity, zero_idx, inner)\n"
		~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t}\n"
		~ "\t\t\tcheck10 : block = {\n"
		~ "\t\t\t\ttarget10 : std.meta.entity = std.meta.entity_of(add_ten)\n"
		~ "\t\t\t\tis10 : std.u1 = std.integer.is_equal(callee, target10)\n"
		~ "\t\t\t\tstep10 : block = {\n"
		~ "\t\t\t\t\tblk : std.meta.entity = std.meta.builder.parent(entity)\n"
		~ "\t\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.u64)\n"
		~ "\t\t\t\t\tten_val : std.u64 = 10\n"
		~ "\t\t\t\t\tten_c : std.meta.entity = std.meta.builder.create_integer_constant(blk, entity, u64_t, ten_val)\n"
		~ "\t\t\t\t\tc2r : std.meta.entity = std.meta.entity_of(std.comptime_to_runtime)\n"
		~ "\t\t\t\t\tten_rt : std.meta.entity = std.meta.builder.create_call(blk, entity, u64_t, c2r)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.builder.append_argument(ten_rt, ten_c)\n"
		~ "\t\t\t\t\tstd_add : std.meta.entity = std.meta.entity_of(std.integer.add)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.builder.replace_callee(entity, std_add)\n"
		~ "\t\t\t\t\t_ : std.meta.entity = std.meta.builder.append_argument(entity, ten_rt)\n"
		~ "\t\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t\t}\n"
		~ "\t\t\t\tskip10 : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t\t\t_ : void = std.if(is10, step10, skip10)\n"
		~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t\t}\n"
		~ "\t\t\t_ : void = std.if(is20, step20, check10)\n"
		~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
		~ "\t\t}\n"
		~ "\t\tskip_all : block = { _ : _ = std.block_result(std.nothing) ; }\n"
		~ "\t\t_ : void = std.if(is_c, check_call, skip_all)\n"
		~ "\t\t_ : _ = std.return(std.nothing)\n"
		~ "\t}\n"
		~ "\tpass_name : compiler.byte_pointer = \"lower_dsl\"\n"
		~ "\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(lower_step, pass_name)\n"
		~ "\tsched : compiler.byte_pointer = \"until_stable(depth_first(lower_dsl))\"\n"
		~ "}\n"
		~ "dsl_level : compiler.level = compiler.levels.make(dsl)\n"
		~ "prog_level : compiler.level = compiler.levels.this_file()\n"
		~ "empty_sched : compiler.byte_pointer = \"\"\n"
		~ "_ : compiler.level = compiler.levels.lower_to(prog_level, dsl_level, dsl.sched)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(dsl_level, std.level, empty_sched)\n";

	// 1. Custom DSL two-step until_stable lowering compiles and executes on Mizu (22 + 20 = 42).
	{
		Build mizuBuild;
		scope(exit) free(mizuBuild);
		assert(open(mizuBuild, Prelude.init, "dsl_mizu.doir", dslHeader
			~ "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
			~ "seed_c : std.u64 = 22\nseed : std.u64 = std.comptime_to_runtime(seed_c)\n"
			~ "ans : std.u64 = dsl.add_twenty(seed)\n"
			~ "r1 : compiler.assembler.register = 1\n_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, ans, r1)\n"
			~ "_ : _ = std.halt()\n"), "opens Mizu DSL program");
		assert(evaluate(mizuBuild) == Outcome.built, "lowers and builds DSL program on Mizu");
		assert(artifactsOf(mizuBuild).length == 1, "emits one Mizu artifact");
		const bytes = doir.core.emission.contents(mizuBuild.emission.sections[artifactsOf(mizuBuild)[0].section]);
		auto loaded = mizu.portable_format.fromPortable(bytes);
		assert(!loaded.isNull, "Mizu binary loads cleanly");
		scope(exit) fp.dynarray.free(loaded.get.program);
		auto program = fp.dynarray.slice(loaded.get.program);
		mizu.opcode.setupEnvironment(loaded.get.environment, program);
		cast(void) mizu.opcode.startFromEnvironment(program, loaded.get.environment);
		assert(loaded.get.environment.memory[1] == 42, "Mizu executes lowered dsl.add_twenty(22) == 42");
	}

	// 2. Same DSL lowers and executes natively on x86-64 (22 + 20 = 42).
	{
		immutable nativeResult = buildAndRunX64(dslHeader
			~ "seed_c : std.u64 = 22\nseed : std.u64 = std.comptime_to_runtime(seed_c)\n"
			~ "ans : std.u64 = dsl.add_twenty(seed)\n"
			~ "_ : std.u64 = std.return(ans)\n");
		version(Posix) version(X86_64) {
			static if (fp.pointer.executableMemorySupported)
				assert(nativeResult == 42, "native x86-64 executes lowered dsl.add_twenty(22) == 42");
		}
	}

	// 3. Omitting `write_object` from a target schedule emits zero artifacts (zero implicit compiler steps).
	{
		enum noWriteBackends = "mizu_nowrite : namespace = {\n"
			~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.mizu.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.mizu.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
			~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
			~ "\tformat_path : compiler.byte_pointer = \"../formats/format.mizu.doir\"\n\toutput_path : compiler.byte_pointer = \"never.mizu\"\n"
			~ "\ttable_hash : alias = instructions.table_hash\n\tformat_version : alias = instructions.format_version\n"
			~ "\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
			~ "}\n"
			~ "export targets : namespace = {\n"
			~ "\texport mizu : compiler.level = compiler.levels.make(mizu_nowrite)\n"
			~ "\tno_write_sched : compiler.byte_pointer = \"sequential(assign_registers, materialize_immediates, materialize_labels, lower_functions, place_sections)\"\n"
			~ "\t_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, no_write_sched)\n"
			~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, mizu, mizu_nowrite.machine.std_schedule)\n"
			~ "}\n";
		assert(fp.io.writeFile("bin/slice4_nowrite_backends.doir", noWriteBackends), "writes no-write backends");
		scope(exit) cast(void) fp.io.removeFile("bin/slice4_nowrite_backends.doir");
		Build noWrite;
		scope(exit) free(noWrite);
		assert(open(noWrite, Prelude.init, "slice4_nowrite.doir", "// backends: bin/slice4_nowrite_backends.doir\n"
			~ "a : std.u64 = 1\nb : std.u64 = std.comptime_to_runtime(a)\n_ : _ = std.halt()\n"), "opens no-write program");
		assert(evaluate(noWrite) == Outcome.built, "schedule omitting write_object builds cleanly");
		assert(artifactsOf(noWrite).length == 0, "omitting write_object emits zero artifacts");
	}
}

version(unittest) {
	private extern(C) ulong testJitHostBonus(ulong input) @nogc nothrow {
		return input + 100;
	}

	private void* testJitHostResolver(void*, const(char)[], const(char)[] symbolName) @nogc nothrow {
		if (symbolName == "host_bonus") return cast(void*) &testJitHostBonus;
		return null;
	}
}

@system unittest { // Phase 12 Slice 5: backend .bin.doir caching (cold vs warm byte-for-byte ELF64 parity) and full-path native in-memory JIT via format.jit.doir + jit_load_memory
	// 1. Backend .bin.doir caching on x86-64 Linux ELF64 produces byte-for-byte identical binaries on warm hit.
	{
		enum cacheRoot = "bin/phase12_slice5_cache";
		cast(void) fp.io.directory.createDirectory(cacheRoot);
		const stdCache = doir.module_cache.standardCachePath(cacheRoot).get;
		scope(exit) fp.string.free(stdCache);
		const backendCache = doir.module_cache.backendCachePath(cacheRoot, "tests/native/backends.linux_elf.doir").get;
		scope(exit) fp.string.free(backendCache);
		const backendMeta = fp.string.joined(fp.string.slice(backendCache), ".meta").get;
		scope(exit) fp.string.free(backendMeta);
		static void clearStdDir(const(char)[] dirPath) @nogc nothrow {
			auto opened = fp.io.directory.openDirectory(dirPath);
			if (opened.error != fp.os.OsError.none) return;
			scope(exit) cast(void) fp.io.directory.closeDirectory(opened.directory);
			char[256] nameBuf;
			for (;;) {
				immutable nameLen = fp.io.directory.nextEntry(opened.directory, nameBuf[]);
				if (nameLen <= 0 || cast(size_t) nameLen > nameBuf.length) break;
				if (auto stale = fp.string.joined(dirPath, "/", nameBuf[0 .. cast(size_t) nameLen])) {
					scope(exit) fp.string.free(stale.get);
					cast(void) fp.io.removeFile(fp.string.slice(stale.get));
				}
			}
		}
		cast(void) fp.io.removeFile(fp.string.slice(stdCache));
		clearStdDir(cacheRoot ~ "/_std");
		cast(void) fp.io.removeFile(fp.string.slice(backendCache));
		cast(void) fp.io.removeFile(fp.string.slice(backendMeta));
		scope(exit) {
			cast(void) fp.io.removeFile(fp.string.slice(stdCache));
			clearStdDir(cacheRoot ~ "/_std");
			cast(void) fp.io.removeFile(fp.string.slice(backendCache));
			cast(void) fp.io.removeFile(fp.string.slice(backendMeta));
		}

		enum elfSource = "// backends: backends.linux_elf.doir\n"
			~ "code_c : std.u8 = 11\ncode : std.u8 = std.comptime_to_runtime(code_c)\n_ : void = std.os.process.exit(code)\n";
		immutable cachedPrelude = Prelude("", cacheRoot, "");

		fp.dynarray.DynamicArray!ubyte coldElf;
		scope(exit) fp.dynarray.free(coldElf);
		{
			Build cold;
			scope(exit) free(cold);
			assert(open(cold, cachedPrelude, "tests/native/slice5_cache_cold.doir", elfSource), "opens cold ELF build");
			assert(evaluate(cold) == Outcome.built, "cold ELF build succeeds");
			assert(cold.moduleCache.backendCacheMisses == 1, "cold build populates _backends/*.bin.doir");
			assert(cold.moduleCache.backendCacheHits == 0, "cold build has 0 backend cache hits");
			assert(cold.moduleCache.stdCacheMisses == 1, "cold build populates _std/standard.bin.doir");
			assert(artifactsOf(cold).length == 1, "cold build emits one ELF artifact");
			assert(fp.dynarray.concatenate(coldElf, doir.core.emission.contents(cold.emission.sections[artifactsOf(cold)[0].section])), "copies cold ELF bytes");
		}
		{
			Build warm;
			scope(exit) free(warm);
			assert(open(warm, cachedPrelude, "tests/native/slice5_cache_warm.doir", elfSource), "opens warm ELF build");
			assert(evaluate(warm) == Outcome.built, "warm ELF build succeeds");
			assert(warm.moduleCache.backendCacheHits == 1, "warm build hits _backends/*.bin.doir");
			assert(warm.moduleCache.backendCacheMisses == 0, "warm build has 0 backend misses");
			assert(warm.moduleCache.stdCacheHits == 1, "warm build hits _std/standard.bin.doir");
			assert(warm.moduleCache.stdCacheMisses == 0, "warm build has 0 std misses");
			assert(artifactsOf(warm).length == 1, "warm build emits one ELF artifact");
			const warmElf = doir.core.emission.contents(warm.emission.sections[artifactsOf(warm)[0].section]);
			assert(warmElf == fp.dynarray.slice(coldElf), "warm cached backend produces byte-for-byte identical ELF64");
		}
	}

	// 2. Full-path native in-memory JIT via architectures/architecture.x86.doir + abis/abi.x86_64.sysv.doir + formats/format.jit.doir + jit_load_memory.
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			enum jitBackends = "x64_jit : namespace = {\n"
				~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.x86.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.x86_64.sysv.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
				~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
				~ "\tformat_path : compiler.byte_pointer = \"../formats/format.jit.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
				~ "\texport host_api : namespace = {\n"
				~ "\t\thost_lib_name : compiler.byte_pointer = \"doir-host\"\n"
				~ "\t\thost_lib : compiler.library = compiler.load_library(host_lib_name)\n"
				~ "\t\tbonus_t : type = (x: machine.u64) -> machine.u64\n"
				~ "\t\t_ : type = compiler.never_comptime(bonus_t)\n"
				~ "\t\texport host_bonus : bonus_t\n"
				~ "\t\tbonus_sym : compiler.byte_pointer = \"host_bonus\"\n"
				~ "\t\t_ : _ = compiler.set_symbol_name(host_bonus, bonus_sym)\n"
				~ "\t\t_ : _ = compiler.load_from_library(host_lib, host_bonus)\n"
				~ "\t}\n"
				~ "}\n"
				~ "export targets : namespace = {\n"
				~ "\texport jit : compiler.level = compiler.levels.make(x64_jit)\n"
				~ "\t_ : compiler.level = compiler.levels.lower_to(jit, compiler.levels.builtin, x64_jit.object.jit_schedule)\n"
				~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, jit, x64_jit.machine.std_schedule)\n"
				~ "}\n";
			assert(fp.io.writeFile("bin/slice5_jit_backends.doir", jitBackends), "writes JIT backends");
			scope(exit) cast(void) fp.io.removeFile("bin/slice5_jit_backends.doir");

			enum jitProgram = "// backends: bin/slice5_jit_backends.doir\n"
				~ "dsl : namespace = {\n"
				~ "\tadd_five : (x: std.u64) -> std.u64\n"
				~ "\tlower_five : (entity: std.meta.entity) -> void = {\n"
				~ "\t\tis_c : std.u1 = std.meta.builder.is_call(entity)\n"
				~ "\t\tdo_call : block = {\n"
				~ "\t\t\tcallee : std.meta.entity = std.meta.builder.callee(entity)\n"
				~ "\t\t\ttarget : std.meta.entity = std.meta.entity_of(add_five)\n"
				~ "\t\t\tmatched : std.u1 = std.integer.is_equal(callee, target)\n"
				~ "\t\t\trewrite : block = {\n"
				~ "\t\t\t\tblk : std.meta.entity = std.meta.builder.parent(entity)\n"
				~ "\t\t\t\tu64_t : std.meta.entity = std.meta.entity_of(std.u64)\n"
				~ "\t\t\t\tfive_val : std.u64 = 5\n"
				~ "\t\t\t\tfive_c : std.meta.entity = std.meta.builder.create_integer_constant(blk, entity, u64_t, five_val)\n"
				~ "\t\t\t\tc2r : std.meta.entity = std.meta.entity_of(std.comptime_to_runtime)\n"
				~ "\t\t\t\tfive_rt : std.meta.entity = std.meta.builder.create_call(blk, entity, u64_t, c2r)\n"
				~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.append_argument(five_rt, five_c)\n"
				~ "\t\t\t\tstd_add : std.meta.entity = std.meta.entity_of(std.integer.add)\n"
				~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.replace_callee(entity, std_add)\n"
				~ "\t\t\t\t_ : std.meta.entity = std.meta.builder.append_argument(entity, five_rt)\n"
				~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
				~ "\t\t\t}\n"
				~ "\t\t\tskip_r : block = { _ : _ = std.block_result(std.nothing) ; }\n"
				~ "\t\t\t_ : void = std.if(matched, rewrite, skip_r)\n"
				~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
				~ "\t\t}\n"
				~ "\t\tskip_c : block = { _ : _ = std.block_result(std.nothing) ; }\n"
				~ "\t\t_ : void = std.if(is_c, do_call, skip_c)\n"
				~ "\t\t_ : _ = std.return(std.nothing)\n"
				~ "\t}\n"
				~ "\tpass_name : compiler.byte_pointer = \"lower_five\"\n"
				~ "\t_ : (entity: std.meta.entity) -> void = compiler.levels.bind_pass(lower_five, pass_name)\n"
				~ "\tsched : compiler.byte_pointer = \"depth_first(lower_five)\"\n"
				~ "}\n"
				~ "dsl_level : compiler.level = compiler.levels.make(dsl)\n"
				~ "prog_level : compiler.level = compiler.levels.this_file()\n"
				~ "empty_sched : compiler.byte_pointer = \"\"\n"
				~ "_ : compiler.level = compiler.levels.lower_to(prog_level, dsl_level, dsl.sched)\n"
				~ "_ : compiler.level = compiler.levels.lower_to(dsl_level, std.level, empty_sched)\n"
				~ "fact : (n: std.u64) -> std.u64 = {\n"
				~ "\tc1 : std.u64 = 1\n\tr1 : std.u64 = std.comptime_to_runtime(c1)\n"
				~ "\tcond : std.u1 = std.integer.is_less_equal(n, r1)\n"
				~ "\tbase : block = { _ : _ = std.block_result(r1) ; }\n"
				~ "\trec : block = {\n"
				~ "\t\tprev : std.u64 = std.integer.subtract(n, r1)\n"
				~ "\t\tsub : std.u64 = fact(prev)\n"
				~ "\t\tprod : std.u64 = std.integer.multiply(n, sub)\n"
				~ "\t\t_ : _ = std.block_result(prod)\n"
				~ "\t}\n"
				~ "\tout : std.u64 = std.if(cond, base, rec)\n"
				~ "\t_ : _ = std.return(out)\n"
				~ "}\n"
				~ "msg : std.null_terminated_string = \"A\"\n"
				~ "ro_msg : std.null_terminated_string = std.static.allocate_read_only(msg)\n"
				~ "u64_ptr : type = std.types.pointer(std.u64)\n"
				~ "bss_slot : u64_ptr = std.static.allocate(std.u64)\n"
				~ "five_c : std.u64 = 5\nfive : std.u64 = std.comptime_to_runtime(five_c)\n"
				~ "f5 : std.u64 = fact(five)\n"
				~ "f5_plus : std.u64 = dsl.add_five(f5)\n"
				~ "ro_p : std.null_terminated_string = std.comptime_to_runtime(ro_msg)\n"
				~ "ch : std.u8 = std.pointers.load(ro_p)\n"
				~ "ch64 : std.u64 = std.numbers.widen(ch)\n"
				~ "bss_p : u64_ptr = std.comptime_to_runtime(bss_slot)\n"
				~ "_ : std.u64 = std.pointers.store(bss_p, ch64)\n"
				~ "stored : std.u64 = std.pointers.load(bss_p)\n"
				~ "sum1 : std.u64 = std.integer.add(f5_plus, stored)\n"
				~ "f1_c : std.f64 = 9.0\nf1 : std.f64 = std.comptime_to_runtime(f1_c)\n"
				~ "root_f : std.f64 = std.square_root(f1)\n"
				~ "root_u : std.u64 = std.numbers.float_convert(root_f)\n"
				~ "sum2 : std.u64 = std.integer.add(sum1, root_u)\n"
				~ "final_val : std.u64 = host_api.host_bonus(sum2)\n"
				~ "_ : std.u64 = std.return(final_val)\n";

			Build jitBuild;
			scope(exit) free(jitBuild);
			jitBuild.jitResolver = &testJitHostResolver;
			assert(open(jitBuild, Prelude.init, "slice5_jit_prog.doir", jitProgram), "opens full-path native JIT program");
			assert(evaluate(jitBuild) == Outcome.built, "full-path native JIT build succeeds");
			assert(artifactsOf(jitBuild).length == 0, "jit_load_memory emits zero disk artifacts");
			assert(jitBuild.jitImage.ok, "LoadedImage is W^X sealed and ready");
			assert(jitBuild.jitImage.entryAddress !is null, "entry symbol mapped");
			alias EntryFn = extern(C) ulong function() @nogc nothrow;
			auto entryFn = cast(EntryFn) jitBuild.jitImage.entryAddress;
			// fact(5)=120 + dsl.add_five=5 + 'A'=65 (rodata->bss) + sqrt(9.0)=3 + host_bonus=100 => 293
			assert(entryFn() == 293, "full-path x86_64.doir + format.jit.doir + jit_load_memory executes in-process == 293");
		}
	}
}

@system unittest { // Phase 12 Option B: compiler.jit_backend(level) overrides (Mizu + custom native x86-64 comptime level) and fib(20) == 6765 parity across jit and mizu
	enum fibProgram = "fib : (n: std.u64) -> std.u64 = {\n"
		~ "\tc2 : std.u64 = 2\n\tr2 : std.u64 = std.comptime_to_runtime(c2)\n"
		~ "\tc1 : std.u64 = 1\n\tr1 : std.u64 = std.comptime_to_runtime(c1)\n"
		~ "\tbase_cond : std.u1 = std.integer.is_less(n, r2)\n"
		~ "\tbase_blk : block = { _ : _ = std.block_result(n) ; }\n"
		~ "\trec_blk : block = {\n"
		~ "\t\ta : std.u64 = std.integer.subtract(n, r1)\n"
		~ "\t\tb : std.u64 = std.integer.subtract(n, r2)\n"
		~ "\t\tfa : std.u64 = fib(a)\n"
		~ "\t\tfb : std.u64 = fib(b)\n"
		~ "\t\ts : std.u64 = std.integer.add(fa, fb)\n"
		~ "\t\t_ : _ = std.block_result(s)\n"
		~ "\t}\n"
		~ "\tans : std.u64 = std.if(base_cond, base_blk, rec_blk)\n"
		~ "\t_ : _ = std.return(ans)\n"
		~ "}\n"
		~ "n20 : std.u64 = 20\n"
		~ "fib20 : std.u64 = fib(n20)\n";

	// 1. Parity between ComptimeHost.jit (full-path DOIR-backend native JIT) and ComptimeHost.mizu (baked-in Mizu).
	static immutable doir.comptime.ComptimeHost[2] hostModes = [doir.comptime.ComptimeHost.jit, doir.comptime.ComptimeHost.mizu];
	foreach (hostMode; hostModes) {
		Build build;
		scope(exit) free(build);
		build.comptime.host = hostMode;
		assert(open(build, Prelude.init, "fib20_parity.doir", fibProgram), "opens fib(20) parity program");
		assert(evaluate(build) == Outcome.built, "evaluates fib(20) cleanly");
		const folded = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 2));
		assert(!folded.isNull, "fib20 folds to a comptime value");
		assert(folded.get.bits == 6765, "fib(20) == 6765 on both jit and mizu");
	}

	// 2. `compiler.jit_backend(targets.mizu)` redirects default comptime onto baked-in Mizu (nativeEngine stays null).
	{
		enum mizuOverride = "// backends: reference/backends.doir\n"
			~ "_ : compiler.level = compiler.jit_backend(targets.mizu)\n"
			~ fibProgram;
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "jit_backend_mizu.doir", mizuOverride), "opens compiler.jit_backend(mizu) program");
		assert(evaluate(build) == Outcome.built, "evaluates with compiler.jit_backend(mizu)");
		assert(build.comptime.nativeRunner.nativeEngine is null, "compiler.jit_backend(mizu) forces baked-in Mizu without native engine");
		const folded = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 3));
		assert(!folded.isNull, "fib20 folds under compiler.jit_backend(mizu)");
		assert(folded.get.bits == 6765, "fib(20) == 6765 under compiler.jit_backend(mizu)");
	}

	// 3. `compiler.jit_backend(targets.comptime_x64)` compiles comptime natively through an explicit DOIR backend level.
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			enum x64Override = "// backends: reference/backends.comptime_x64.doir\n" ~ fibProgram;
			Build build;
			scope(exit) free(build);
			assert(open(build, Prelude.init, "jit_backend_x64.doir", x64Override), "opens compiler.jit_backend(comptime_x64) program");
			assert(evaluate(build) == Outcome.built, "evaluates with explicit compiler.jit_backend(comptime_x64)");
			assert(build.comptime.nativeRunner.nativeEngine !is null, "compiler.jit_backend(comptime_x64) engages full-path native engine");
			assert(build.comptime.jitBackendRoot != ecrs.registry.invalidEntity, "tower recorded jitBackendRoot");
			const folded = doir.core.folding.valueOf(build.semantics.evaluation, entry(build, 2));
			assert(!folded.isNull, "fib20 folds under explicit compiler.jit_backend(comptime_x64)");
			assert(folded.get.bits == 6765, "fib(20) == 6765 under explicit compiler.jit_backend(comptime_x64)");
		}
	}
}

version(unittest) private bool hasDiagnostic(ref const Build build, const(char)[] needle) {
	foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics))
		if (fp.string.contains(diagnostic.message, needle)) return true;
	return false;
}

@system unittest { // Wave 3.5: Q-Library (compiler.levels.bind_query) memoization, incremental early cutoff, bind_pass interop, and M-Freeze read-only enforcement
	// 1. Memoization across repeated comptime calls, incremental unrelated-edit skip, early cutoff on value-preserving edit, and update on count change.
	{
		enum queryHeader = "count_calls_t : type = (blk: compiler.entity) -> compiler.pointer_sized\n"
			~ "_ : type = compiler.always_comptime(count_calls_t)\n"
			~ "_ : type = std.functions.never_inline(count_calls_t)\n"
			~ "ps_ptr : type = std.types.pointer(compiler.pointer_sized)\n"
			~ "count_calls : count_calls_t = {\n"
			~ "\tz_c : compiler.pointer_sized = 0\n\to_c : compiler.pointer_sized = 1\n"
			~ "\tz : compiler.pointer_sized = std.comptime_to_runtime(z_c)\n"
			~ "\to : compiler.pointer_sized = std.comptime_to_runtime(o_c)\n"
			~ "\tinfo : compiler.attributes.core.block = compiler.attributes.get(blk, compiler.attributes.core.id_block)\n"
			~ "\tcf : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)\n"
			~ "\ttotal : compiler.pointer_sized = compiler.field_of(info, cf)\n"
			~ "\ti_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)\n"
			~ "\tc_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)\n"
			~ "\t_ : compiler.pointer_sized = std.pointers.store(i_s, z)\n"
			~ "\t_ : compiler.pointer_sized = std.pointers.store(c_s, z)\n"
			~ "\tmore : block = {\n\t\ti : compiler.pointer_sized = std.pointers.load(i_s)\n\t\tg : std.u1 = std.integer.is_less(i, total)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
			~ "\tstep : block = {\n"
			~ "\t\ti : compiler.pointer_sized = std.pointers.load(i_s)\n"
			~ "\t\ts : compiler.entity = compiler.builder.statement_at(blk, i)\n"
			~ "\t\thas_c : std.u1 = compiler.attributes.has(s, compiler.attributes.core.id_call_information)\n"
			~ "\t\tyes_b : block = {\n\t\t\tc : compiler.pointer_sized = std.pointers.load(c_s)\n\t\t\tnc : compiler.pointer_sized = std.integer.add(c, o)\n\t\t\t_ : compiler.pointer_sized = std.pointers.store(c_s, nc)\n\t\t\t_ : _ = std.block_result(std.nothing)\n\t\t}\n"
			~ "\t\tno_b : block = { _ : _ = std.block_result(std.nothing) ; }\n"
			~ "\t\t_ : void = std.if(has_c, yes_b, no_b)\n"
			~ "\t\tni : compiler.pointer_sized = std.integer.add(i, o)\n"
			~ "\t\t_ : compiler.pointer_sized = std.pointers.store(i_s, ni)\n"
			~ "\t\t_ : _ = std.block_result(std.nothing)\n"
			~ "\t}\n"
			~ "\t_ : void = std.while(more, step)\n"
			~ "\tans : compiler.pointer_sized = std.pointers.load(c_s)\n"
			~ "\t_ : _ = std.return(ans)\n"
			~ "}\n"
			~ "q_name : compiler.byte_pointer = \"test.count_calls\"\n"
			~ "_ : count_calls_t = compiler.levels.bind_query(count_calls, q_name)\n";

		enum v1 = queryHeader
			~ "target_fn : () -> std.u64 = {\n\ta : std.u64 = 1\n\t_ : _ = std.return(a)\n}\n"
			~ "unrelated_fn : () -> std.u64 = {\n\tb : std.u64 = 2\n\t_ : _ = std.return(b)\n}\n"
			~ "t_ent : compiler.entity = compiler.entity_of(target_fn)\n"
			~ "c_first : compiler.pointer_sized = count_calls(t_ent)\n"
			~ "c_second : compiler.pointer_sized = count_calls(t_ent)\n";
		enum v2Unrelated = queryHeader
			~ "target_fn : () -> std.u64 = {\n\ta : std.u64 = 1\n\t_ : _ = std.return(a)\n}\n"
			~ "unrelated_fn : () -> std.u64 = {\n\tb : std.u64 = 99\n\t_ : _ = std.return(b)\n}\n"
			~ "t_ent : compiler.entity = compiler.entity_of(target_fn)\n"
			~ "c_first : compiler.pointer_sized = count_calls(t_ent)\n"
			~ "c_second : compiler.pointer_sized = count_calls(t_ent)\n";
		enum v3Cutoff = queryHeader
			~ "target_fn : () -> std.u64 = {\n\ta : std.u64 = 77\n\t_ : _ = std.return(a)\n}\n"
			~ "unrelated_fn : () -> std.u64 = {\n\tb : std.u64 = 99\n\t_ : _ = std.return(b)\n}\n"
			~ "t_ent : compiler.entity = compiler.entity_of(target_fn)\n"
			~ "c_first : compiler.pointer_sized = count_calls(t_ent)\n"
			~ "c_second : compiler.pointer_sized = count_calls(t_ent)\n";

		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		engine.strings = &strings;
		immutable file = doir.source.addFile(engine, strings, "q_library_inc.doir");
		assert(doir.source.commit(engine, strings, file, v1) == 0, "commits Q-Library v1");
		Build inc;
		scope(exit) free(inc);
		libraryQueryRuns = 0;
		assert(openCommitted(inc, engine, strings, Prelude.init, file), "opens Q-Library build");
		assert(evaluate(inc) == Outcome.built, "Q-Library initial build succeeds");
		immutable root = doir.source.rootOf(engine, file);
		const top = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related);
		immutable targetEntity = top[$ - 5];
		immutable firstDecl = top[$ - 2];
		immutable secondDecl = top[$ - 1];
		const vFirst = doir.core.folding.valueOf(inc.semantics.evaluation, firstDecl);
		const vSecond = doir.core.folding.valueOf(inc.semantics.evaluation, secondDecl);
		assert(!vFirst.isNull, "count_calls(target_fn) folded on first call");
		assert(vFirst.get.bits == 1, "count_calls(target_fn) == 1 on first call");
		assert(!vSecond.isNull, "count_calls(target_fn) folded on memoized second call");
		assert(vSecond.get.bits == 1, "count_calls(target_fn) == 1 on memoized second call");
		assert(libraryQueryRuns == 1, "repeated calls to identical bind_query key execute LibraryQuery only once");

		// Unrelated edit leaves LibraryQuery memoized with zero re-runs.
		LibraryQueryKey key;
		key.routine = ecrs.relation.Relation!1([inc.tower.boundQueries[0].subject]);
		key.argCount = 1;
		key.arguments[0] = doir.core.components.semantics.Comptime([targetEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
		assert(doir.source.commit(engine, strings, file, v2Unrelated) == 0, "commits unrelated edit");
		const afterUnrelated = doir.query.query!LibraryQuery(engine, key);
		assert(afterUnrelated !is null, "unrelated edit returned cached LibraryQuery entry");
		assert(afterUnrelated.outcome == doir.core.host.HookResult.done, "cached answer outcome is done");
		assert(afterUnrelated.result.bits == 1, "cached answer survives unrelated edit");
		assert(libraryQueryRuns == 1, "unrelated edit causes zero LibraryQuery re-runs");

		// Value-only edit inside target_fn re-runs LibraryQuery once and cuts off with identical count == 1.
		assert(doir.source.commit(engine, strings, file, v3Cutoff) == 0, "commits value-preserving edit inside target_fn");
		const afterCutoff = doir.query.query!LibraryQuery(engine, key);
		assert(afterCutoff !is null, "cutoff edit returned LibraryQuery entry");
		assert(afterCutoff.outcome == doir.core.host.HookResult.done, "recomputed answer outcome is done");
		assert(afterCutoff.result.bits == 1, "recomputed answer still == 1");
		assert(libraryQueryRuns == 2, "edit inside read entity re-runs LibraryQuery exactly once");
	}

	// 2. Calling a bind_query from inside a JITted bind_pass works on both ComptimeHost.jit and ComptimeHost.mizu.
	{
		enum passQueryProg = "dsl : namespace = {\n"
			~ "\tsize_of_block_t : type = (blk: compiler.entity) -> compiler.pointer_sized\n"
			~ "\t_ : type = compiler.always_comptime(size_of_block_t)\n"
			~ "\t_ : type = std.functions.never_inline(size_of_block_t)\n"
			~ "\tsize_of_block : size_of_block_t = {\n"
			~ "\t\tinfo : compiler.attributes.core.block = compiler.attributes.get(blk, compiler.attributes.core.id_block)\n"
			~ "\t\tcf : compiler.entity = compiler.entity_of(compiler.attributes.core.block.count)\n"
			~ "\t\tcnt : compiler.pointer_sized = compiler.field_of(info, cf)\n"
			~ "\t\t_ : _ = std.return(cnt)\n"
			~ "\t}\n"
			~ "\tq_name : compiler.byte_pointer = \"dsl.size_of_block\"\n"
			~ "\t_ : size_of_block_t = compiler.levels.bind_query(size_of_block, q_name)\n"
			~ "\tmarker_t : type = (x: std.u64) -> std.u64\n"
			~ "\t_ : type = std.types.never_comptime(marker_t)\n"
			~ "\tmarker : marker_t\n"
			~ "\tlower_marker : (root: compiler.entity) -> void = {\n"
			~ "\t\tcnt : compiler.pointer_sized = size_of_block(root)\n"
			~ "\t\tcnt64 : std.u64 = std.numbers.widen(cnt)\n"
			~ "\t\tz_c : compiler.pointer_sized = 0\n\t\to_c : compiler.pointer_sized = 1\n"
			~ "\t\tz : compiler.pointer_sized = std.comptime_to_runtime(z_c)\n"
			~ "\t\to : compiler.pointer_sized = std.comptime_to_runtime(o_c)\n"
			~ "\t\tm_ent : compiler.entity = compiler.entity_of(marker)\n"
			~ "\t\tu64_t : compiler.entity = compiler.entity_of(std.u64)\n"
			~ "\t\tctr_ent : compiler.entity = compiler.entity_of(std.comptime_to_runtime)\n"
			~ "\t\tps_ptr : type = std.types.pointer(compiler.pointer_sized)\n"
			~ "\t\ti_s : ps_ptr = std.stack.allocate(compiler.pointer_sized)\n"
			~ "\t\t_ : compiler.pointer_sized = std.pointers.store(i_s, z)\n"
			~ "\t\tmore : block = {\n\t\t\ti : compiler.pointer_sized = std.pointers.load(i_s)\n\t\t\tg : std.u1 = std.integer.is_less(i, cnt)\n\t\t\t_ : _ = std.block_result(g)\n\t\t}\n"
			~ "\t\tstep : block = {\n"
			~ "\t\t\ti : compiler.pointer_sized = std.pointers.load(i_s)\n"
			~ "\t\t\ts : compiler.entity = compiler.builder.statement_at(root, i)\n"
			~ "\t\t\thas_c : std.u1 = compiler.attributes.has(s, compiler.attributes.core.id_call_information)\n"
			~ "\t\t\tchk : block = {\n"
			~ "\t\t\t\tci : compiler.attributes.core.call_information = compiler.attributes.get(s, compiler.attributes.core.id_call_information)\n"
			~ "\t\t\t\tf : compiler.entity = compiler.entity_of(compiler.attributes.core.call_information.callee)\n"
			~ "\t\t\t\tcal : compiler.entity = compiler.field_of(ci, f)\n"
			~ "\t\t\t\teq : std.u1 = compiler.handle_equal(cal, m_ent)\n"
			~ "\t\t\t\trew : block = {\n"
			~ "\t\t\t\t\tc_ent : compiler.entity = compiler.builder.create_integer_constant(root, s, u64_t, cnt64)\n"
			~ "\t\t\t\t\trt : compiler.entity = compiler.builder.create_call(root, s, u64_t, ctr_ent)\n"
			~ "\t\t\t\t\t_ : compiler.entity = compiler.builder.append_argument(rt, c_ent)\n"
			~ "\t\t\t\t\t_ : compiler.pointer_sized = compiler.builder.replace_uses(s, rt)\n"
			~ "\t\t\t\t\t_ : std.u1 = compiler.builder.remove_statement(root, s)\n"
			~ "\t\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
			~ "\t\t\t\t}\n"
			~ "\t\t\t\tnop : block = { _ : _ = std.block_result(std.nothing) ; }\n"
			~ "\t\t\t\t_ : void = std.if(eq, rew, nop)\n"
			~ "\t\t\t\t_ : _ = std.block_result(std.nothing)\n"
			~ "\t\t\t}\n"
			~ "\t\t\tskip : block = { _ : _ = std.block_result(std.nothing) ; }\n"
			~ "\t\t\t_ : void = std.if(has_c, chk, skip)\n"
			~ "\t\t\tni : compiler.pointer_sized = std.integer.add(i, o)\n"
			~ "\t\t\t_ : compiler.pointer_sized = std.pointers.store(i_s, ni)\n"
			~ "\t\t\t_ : _ = std.block_result(std.nothing)\n"
			~ "\t\t}\n"
			~ "\t\t_ : void = std.while(more, step)\n"
			~ "\t\t_ : _ = std.return(std.nothing)\n"
			~ "\t}\n"
			~ "\tp_name : compiler.byte_pointer = \"dsl.lower_marker\"\n"
			~ "\t_ : (root: compiler.entity) -> void = compiler.levels.bind_pass(lower_marker, p_name)\n"
			~ "\tsched : compiler.byte_pointer = \"dsl.lower_marker\"\n"
			~ "}\n"
			~ "dsl_lvl : compiler.level = compiler.levels.make(dsl)\n"
			~ "prog_lvl : compiler.level = compiler.levels.this_file()\n"
			~ "empty_s : compiler.byte_pointer = \"\"\n"
			~ "_ : compiler.level = compiler.levels.lower_to(prog_lvl, dsl_lvl, dsl.sched)\n"
			~ "_ : compiler.level = compiler.levels.lower_to(dsl_lvl, std.level, empty_s)\n"
			~ "arg_c : std.u64 = 1\n"
			~ "arg_rt : std.u64 = std.comptime_to_runtime(arg_c)\n"
			~ "v : std.u64 = dsl.marker(arg_rt)\n"
			~ "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
			~ "_ : _ = mizu.debug_print(v)\n"
			~ "_ : _ = std.halt()\n";
		static immutable doir.comptime.ComptimeHost[2] hostModes = [doir.comptime.ComptimeHost.jit, doir.comptime.ComptimeHost.mizu];
		foreach (hostMode; hostModes) {
			Build passBuild;
			scope(exit) free(passBuild);
			passBuild.comptime.host = hostMode;
			libraryQueryRuns = 0;
			assert(open(passBuild, Prelude.init, "pass_calls_query.doir", passQueryProg), "opens bind_pass -> bind_query test");
			assert(evaluate(passBuild) == Outcome.built, "bind_pass calling bind_query builds cleanly on both jit and mizu");
			assert(libraryQueryRuns >= 1, "bind_pass invoked LibraryQuery through memoized query engine");
		}
	}

	// 3. Mutating IR inside a bind_query is rejected under M-Freeze.
	{
		enum mutatingQuery = "bad_q_t : type = (blk: compiler.entity) -> std.u1\n"
			~ "_ : type = compiler.always_comptime(bad_q_t)\n"
			~ "_ : type = std.functions.never_inline(bad_q_t)\n"
			~ "bad_q : bad_q_t = {\n"
			~ "\tz : compiler.pointer_sized = 0\n"
			~ "\ts : compiler.entity = compiler.builder.statement_at(blk, z)\n"
			~ "\tremoved : std.u1 = compiler.builder.remove_statement(blk, s)\n"
			~ "\t_ : _ = std.return(removed)\n"
			~ "}\n"
			~ "qn : compiler.byte_pointer = \"test.bad_q\"\n"
			~ "_ : bad_q_t = compiler.levels.bind_query(bad_q, qn)\n"
			~ "victim : block = {\n\tx : std.u64 = 1\n\t_ : _ = std.block_result(x)\n}\n"
			~ "ve : compiler.entity = compiler.entity_of(victim)\n"
			~ "res : std.u1 = bad_q(ve)\n";
		Build mutBuild;
		scope(exit) free(mutBuild);
		assert(open(mutBuild, Prelude.init, "bad_query_mut.doir", mutatingQuery), "opens mutating bind_query program");
		assert(evaluate(mutBuild) == Outcome.failed, "mutating IR inside bind_query fails cleanly");
		assert(hasDiagnostic(mutBuild, "M-Freeze"), "mutating bind_query reports M-Freeze diagnostic");
	}
}

@system unittest { // Wave 3.5: OPT-Block + std/optimize.doir reduces IR statements, honors EffectEdge/ExtraSuccessor, enforces sub-block M-Freeze, and works on level edges
	static import doir.core.components.lowering;
	// 1. Per-block OPT-Block (`optimize.basic`) reduces `hot_blk` statements strictly below identical unannotated `cold_blk`, while preserving `EffectEdge` and `ExtraSuccessor`.
	{
		enum optProg = "opt_path : std.null_terminated_string = \"std/optimize.doir\"\n"
			~ "_ : _ = std.import(opt_path)\n"
			~ "probe : (x: std.u64) -> std.u64 = {\n"
			~ "\thot_blk : block = {\n"
			~ "\t\tc10 : std.u64 = 10\n\t\tc32 : std.u64 = 32\n\t\tc2 : std.u64 = 2\n"
			~ "\t\tr10 : std.u64 = std.comptime_to_runtime(c10)\n"
			~ "\t\tr32 : std.u64 = std.comptime_to_runtime(c32)\n"
			~ "\t\tr2 : std.u64 = std.comptime_to_runtime(c2)\n"
			~ "\t\ts42 : std.u64 = std.integer.add(r10, r32)\n"
			~ "\t\tp84 : std.u64 = std.integer.multiply(s42, r2)\n"
			~ "\t\tcp1 : std.u64 = std.copy(x)\n"
			~ "\t\tcp2 : std.u64 = std.copy(cp1)\n"
			~ "\t\tdead1 : std.u64 = std.integer.add(cp2, r10)\n"
			~ "\t\tdead2 : std.u64 = std.integer.multiply(dead1, r2)\n"
			~ "\t\teff_keep : std.u64 = std.integer.add(cp2, r32)\n"
			~ "\t\tcond_t : std.u1 = std.integer.is_less(r10, r32)\n"
			~ "\t\tcond_f : std.u1 = std.logical_not(cond_t)\n"
			~ "\t\t_ : void = std.jump_to_if(cond_f, drop_lbl)\n"
			~ "\t\tdrop_lbl : std.label = std.place_label()\n"
			~ "\t\t_ : void = std.jump_to_if(cond_t, live_lbl)\n"
			~ "\t\tdead_after : std.u64 = std.integer.add(cp2, r2)\n"
			~ "\t\tlive_lbl : std.label = std.place_label()\n"
			~ "\t\tcatch_lbl : std.label = std.place_label()\n"
			~ "\t\tcall_with_eh : std.u64 = std.integer.add(p84, cp2)\n"
			~ "\t\tce : compiler.entity = compiler.entity_of(call_with_eh)\n"
			~ "\t\tle : compiler.entity = compiler.entity_of(catch_lbl)\n"
			~ "\t\t_ : compiler.entity = compiler.builder.add_extra_successor(ce, le)\n"
			~ "\t\t_ : _ = std.block_result(call_with_eh)\n"
			~ "\t}\n"
			~ "\t_ : block = optimize.basic(hot_blk)\n"
			~ "\tcold_blk : block = {\n"
			~ "\t\tc10 : std.u64 = 10\n\t\tc32 : std.u64 = 32\n\t\tc2 : std.u64 = 2\n"
			~ "\t\tr10 : std.u64 = std.comptime_to_runtime(c10)\n"
			~ "\t\tr32 : std.u64 = std.comptime_to_runtime(c32)\n"
			~ "\t\tr2 : std.u64 = std.comptime_to_runtime(c2)\n"
			~ "\t\ts42 : std.u64 = std.integer.add(r10, r32)\n"
			~ "\t\tp84 : std.u64 = std.integer.multiply(s42, r2)\n"
			~ "\t\tcp1 : std.u64 = std.copy(x)\n"
			~ "\t\tcp2 : std.u64 = std.copy(cp1)\n"
			~ "\t\tdead1 : std.u64 = std.integer.add(cp2, r10)\n"
			~ "\t\tdead2 : std.u64 = std.integer.multiply(dead1, r2)\n"
			~ "\t\tcond_t : std.u1 = std.integer.is_less(r10, r32)\n"
			~ "\t\tcond_f : std.u1 = std.logical_not(cond_t)\n"
			~ "\t\t_ : void = std.jump_to_if(cond_f, drop_lbl)\n"
			~ "\t\tdrop_lbl : std.label = std.place_label()\n"
			~ "\t\t_ : void = std.jump_to_if(cond_t, live_lbl)\n"
			~ "\t\tdead_after : std.u64 = std.integer.add(cp2, r2)\n"
			~ "\t\tlive_lbl : std.label = std.place_label()\n"
			~ "\t\tout : std.u64 = std.integer.add(p84, cp2)\n"
			~ "\t\t_ : _ = std.block_result(out)\n"
			~ "\t}\n"
			~ "\ta : std.u64 = std.run_block(hot_blk)\n"
			~ "\tb : std.u64 = std.run_block(cold_blk)\n"
			~ "\ts : std.u64 = std.integer.add(a, b)\n"
			~ "\t_ : _ = std.return(s)\n"
			~ "}\n"
			~ "in_c : std.u64 = 16\n"
			~ "in_v : std.u64 = std.comptime_to_runtime(in_c)\n"
			~ "res : std.u64 = probe(in_v)\n"
			~ "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
			~ "_ : _ = mizu.debug_print(res)\n"
			~ "_ : _ = std.halt()\n";
		Build optBuild;
		scope(exit) free(optBuild);
		assert(open(optBuild, Prelude.init, "opt_block_ir.doir", optProg), "opens OPT-Block IR reduction test");
		auto store = optBuild.activeEngine.store;
		immutable probeFn = entry(optBuild, 2);
		const probeBlockPre = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, probeFn);
		immutable hotBlkPre = probeBlockPre.related[0];
		ecrs.registry.EntityId effKeepEntity = ecrs.registry.invalidEntity;
		foreach (stmt; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, hotBlkPre).related)) {
			const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, stmt);
			if (nameComp !is null && doir.core.strings.text(*optBuild.activeStrings, nameComp.value) == "eff_keep")
				effKeepEntity = stmt;
		}
		assert(effKeepEntity != ecrs.registry.invalidEntity, "located eff_keep statement before evaluation");
		assert(ecrs.context.setComponent!(doir.core.components.lowering.EffectEdge)(*store, effKeepEntity, doir.core.components.lowering.EffectEdge([ecrs.registry.invalidEntity], doir.core.components.lowering.EffectKind.memoryWrite)), "stamps EffectEdge on eff_keep");
		assert(evaluate(optBuild) == Outcome.built, "OPT-Block program builds cleanly");
		const probeBlock = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, probeFn);
		immutable hotBlk = probeBlock.related[0];
		immutable coldBlk = probeBlock.related[2];
		const hotStmts = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, hotBlk).related);
		const coldStmts = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, coldBlk).related);
		assert(hotStmts.length < coldStmts.length, "optimize.basic strictly reduced hot_blk statement count compared to cold_blk");
		bool sawEffKeep = false;
		bool sawCatchLbl = false;
		bool sawDropLbl = false;
		foreach (stmt; hotStmts) {
			const nameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, stmt);
			if (nameComp is null) continue;
			const text = doir.core.strings.text(*optBuild.activeStrings, nameComp.value);
			if (text == "eff_keep") sawEffKeep = true;
			if (text == "catch_lbl") sawCatchLbl = true;
			if (text == "drop_lbl") sawDropLbl = true;
		}
		assert(sawEffKeep, "DCE preserved unused call carrying EffectEdge (MEM-Volatile)");
		assert(sawCatchLbl, "simplify_control_flow preserved label referenced by ExtraSuccessor (CFG-Edge)");
		assert(!sawDropLbl, "simplify_control_flow removed unreferenced drop_lbl after constant jump_to_if removal");
	}

	// 2. Sub-block OPT-Block pass attempting to mutate a sibling block outside its activeRoot fails with M-Freeze.
	{
		enum escapeProg = "evil_pass : (root: compiler.entity) -> void = {\n"
			~ "\tp_comp : compiler.attributes.core.parent = compiler.attributes.get(root, compiler.attributes.core.id_parent)\n"
			~ "\tbf : compiler.entity = compiler.entity_of(compiler.attributes.core.parent.block)\n"
			~ "\tparent_blk : compiler.entity = compiler.field_of(p_comp, bf)\n"
			~ "\tz : compiler.pointer_sized = 0\n"
			~ "\tfirst_stmt : compiler.entity = compiler.builder.statement_at(parent_blk, z)\n"
			~ "\t_ : std.u1 = compiler.builder.remove_statement(parent_blk, first_stmt)\n"
			~ "\t_ : _ = std.return(std.nothing)\n"
			~ "}\n"
			~ "p_name : compiler.byte_pointer = \"test.evil_escape\"\n"
			~ "_ : (root: compiler.entity) -> void = compiler.levels.bind_pass(evil_pass, p_name)\n"
			~ "fn : (x: std.u64) -> std.u64 = {\n"
			~ "\tsibling : std.u64 = 1\n"
			~ "\tsib_rt : std.u64 = std.comptime_to_runtime(sibling)\n"
			~ "\ttarget : block = {\n\t\ts : std.u64 = std.integer.add(x, sib_rt)\n\t\t_ : _ = std.block_result(s)\n\t}\n"
			~ "\tte : compiler.entity = compiler.entity_of(target)\n"
			~ "\tbp : compiler.attributes.core.block_passes = compiler.attributes.core.block_passes(p_name)\n"
			~ "\t_ : compiler.attributes.core.block_passes = compiler.attributes.set(te, compiler.attributes.core.id_block_passes, bp)\n"
			~ "\tv : std.u64 = std.run_block(target)\n"
			~ "\t_ : _ = std.return(v)\n"
			~ "}\n"
			~ "in_c : std.u64 = 5\n"
			~ "in_v : std.u64 = std.comptime_to_runtime(in_c)\n"
			~ "out : std.u64 = fn(in_v)\n"
			~ "_ : compiler.level = compiler.levels.set_host(targets.mizu)\n"
			~ "_ : _ = mizu.debug_print(out)\n"
			~ "_ : _ = std.halt()\n";
		Build escapeBuild;
		scope(exit) free(escapeBuild);
		assert(open(escapeBuild, Prelude.init, "opt_block_freeze.doir", escapeProg), "opens OPT-Block M-Freeze escape test");
		assert(evaluate(escapeBuild) == Outcome.failed, "OPT-Block pass mutating parent block outside rewriteRoot fails");
		assert(hasDiagnostic(escapeBuild, "M-Freeze"), "OPT-Block escape reports M-Freeze diagnostic");
	}
}

@system unittest { // compiler.build.module supports strict_portable and bundle_deps flags (O-Build)
	enum baseDir = "bin/build_module_flags_test";
	enum pkgDir = baseDir ~ "/pkg";
	enum peerDir = baseDir ~ "/peer";
	cast(void) fp.io.directory.createDirectory(baseDir);
	cast(void) fp.io.directory.createDirectory(pkgDir);
	cast(void) fp.io.directory.createDirectory(peerDir);
	enum peerPath = peerDir ~ "/util.doir";
	enum entryPath = pkgDir ~ "/entry.doir";
	enum nonportPath = baseDir ~ "/nonport.doir";
	scope(exit) {
		cast(void) fp.io.removeFile(peerPath);
		cast(void) fp.io.removeFile(entryPath);
		cast(void) fp.io.removeFile(nonportPath);
	}
	assert(fp.io.writeFile(peerPath, "export seven : std.u64 = 7\n"), "writes out-of-subtree peer module");
	assert(fp.io.writeFile(entryPath, "export peer : namespace = {\n\tp : std.null_terminated_string = \"../peer/util.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "export answer : std.u64 = peer.seven\n"), "writes entry module importing peer");
	assert(fp.io.writeFile(nonportPath, "ptr_t : type = std.types.pointer(std.u8)\n"
		~ "export bits : std.pointer_sized = std.types.size_bits(ptr_t)\n"), "writes non-portable module");

	// 1. strict_portable=1, bundle_deps=1 bundles the out-of-subtree peer with zero external deps and marks portable.
	{
		enum script = "src : compiler.byte_pointer = \"pkg/entry.doir\"\n"
			~ "out_path : compiler.byte_pointer = \"bundled.bin.doir\"\n"
			~ "yes : compiler.bit = 1\n"
			~ "_ : compiler.pointer_sized = compiler.build.module(src, out_path, yes, yes)\n";
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, baseDir ~ "/build_ok.doir", script), "opens bundled module build script");
		assert(evaluate(build) == Outcome.built, "portable bundled module build script succeeds");
		const arts = artifactsOf(build);
		assert(arts.length == 1, "emits one .bin.doir artifact");
		const bytes = doir.core.emission.contents(build.emission.sections[arts[0].section]);
		auto header = doir.core.modules.readHeader(bytes).get;
		scope(exit) doir.core.modules.free(header);
		assert(doir.core.modules.isUnified(header), "module header is unified");
		assert(doir.core.modules.isPortable(header), "module header is portable");
		assert(fp.dynarray.size(header.dependencies) == 0, "bundle_deps=1 folds out-of-subtree peer into module");
	}

	// 2. strict_portable=1 rejects pointer-width query with I-Import and produces zero artifacts.
	{
		enum script = "src : compiler.byte_pointer = \"nonport.doir\"\n"
			~ "out_path : compiler.byte_pointer = \"bad.bin.doir\"\n"
			~ "yes : compiler.bit = 1\n"
			~ "_ : compiler.pointer_sized = compiler.build.module(src, out_path, yes)\n";
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, baseDir ~ "/build_bad.doir", script), "opens strict-portable reject build script");
		assert(evaluate(build) == Outcome.failed, "strict_portable=1 rejects target-sensitive module");
		assert(hasDiagnostic(build, "I-Import"), "rejection reports I-Import diagnostic");
		assert(artifactsOf(build).length == 0, "rejected module build produces no artifact");
	}
}

@system unittest { // builtin.doir default host (x86_linux), lazy target pruning, optional user overlay, and builtin-target build scripts
	enum baseDir = "bin/builtin_registry_test";
	cast(void) fp.io.directory.createDirectory(baseDir);
	enum overlayHostPath = baseDir ~ "/overlay_c11.doir";
	enum overlayCustomPath = baseDir ~ "/overlay_custom.doir";
	enum appPath = baseDir ~ "/app.doir";
	scope(exit) {
		cast(void) fp.io.removeFile(overlayHostPath);
		cast(void) fp.io.removeFile(overlayCustomPath);
		cast(void) fp.io.removeFile(appPath);
	}
	enum minimalApp = "code_c : std.u8 = 0\ncode : std.u8 = std.comptime_to_runtime(code_c)\n_ : void = std.os.process.exit(code)\n";
	assert(fp.io.writeFile(appPath, minimalApp), "writes minimal test app");

	// 1. Default host from builtin.doir is x86_linux (single pruned target, emits ELF64 `program`).
	{
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, "default_host.doir", minimalApp), "opens default host program");
		assert(fp.dynarray.size(build.tower.targets) == 1, "lazy pruning keeps only the active x86_linux host target");
		assert(evaluate(build) == Outcome.built, "default host x86_linux builds cleanly");
		const arts = artifactsOf(build);
		assert(arts.length == 1, "default host emits one artifact");
		assert(fp.string.slice(arts[0].path) == "program", "default host output is ELF64 `program`");
		const bytes = doir.core.emission.contents(build.emission.sections[arts[0].section]);
		assert(bytes.length >= 4, "ELF binary is at least 4 bytes");
		assert(bytes[0] == 0x7f, "ELF magic byte 0");
		assert(bytes[1] == 'E', "ELF magic byte 1");
		assert(bytes[2] == 'L', "ELF magic byte 2");
		assert(bytes[3] == 'F', "ELF magic byte 3");
	}

	// 2. Optional user overlay overriding default host to `targets.c11` makes plain scripts emit ISO C11 (`program.c`).
	assert(fp.io.writeFile(overlayHostPath, "_ : compiler.level = compiler.levels.set_host(targets.c11)\n"), "writes host-override overlay");
	{
		Build build;
		scope(exit) free(build);
		const overlayPrelude = Prelude(null, null, null, overlayHostPath);
		assert(open(build, overlayPrelude, "overlay_c11_app.doir", minimalApp), "opens program with c11 overlay");
		assert(fp.dynarray.size(build.tower.targets) == 1, "overlay host override prunes unused targets to 1");
		assert(evaluate(build) == Outcome.built, "overlay c11 program builds cleanly");
		const arts = artifactsOf(build);
		assert(arts.length == 1, "overlay emits one artifact");
		assert(fp.string.slice(arts[0].path) == "program.c", "overlay redirects default output to program.c");
	}

	// 3. Optional user overlay registering a new custom backend in `targets` exposes it to scripts and build scripts.
	assert(fp.io.writeFile(overlayCustomPath,
		"custom_mizu_backend : namespace = {\n"
		~ "\tarch_path : compiler.byte_pointer = \"../../architectures/architecture.mizu.doir\"\n"
		~ "\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
		~ "\tabi_path : compiler.byte_pointer = \"../../abis/abi.mizu.doir\"\n"
		~ "\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
		~ "\tos_path : compiler.byte_pointer = \"../../os/os.freestanding.doir\"\n"
		~ "\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
		~ "\tformat_path : compiler.byte_pointer = \"../../formats/format.mizu.doir\"\n"
		~ "\toutput_path : compiler.byte_pointer = \"custom_overlay.mizu\"\n"
		~ "\ttable_hash : alias = instructions.table_hash\n"
		~ "\tformat_version : alias = instructions.format_version\n"
		~ "\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
		~ "}\n"
		~ "export targets : namespace = {\n"
		~ "\texport custom_mizu : compiler.level = compiler.levels.make(custom_mizu_backend)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(custom_mizu, compiler.levels.builtin, custom_mizu_backend.machine.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, custom_mizu, custom_mizu_backend.machine.std_schedule)\n"
		~ "}\n"), "writes custom-target overlay");
	{
		Build build;
		scope(exit) free(build);
		const overlayPrelude = Prelude(null, null, null, overlayCustomPath);
		assert(open(build, overlayPrelude, "use_custom.doir", "_ : compiler.level = compiler.levels.set_host(targets.custom_mizu)\n" ~ minimalApp), "opens program selecting overlay target");
		assert(fp.dynarray.size(build.tower.targets) == 1, "selecting overlay target prunes built-in targets");
		assert(evaluate(build) == Outcome.built, "overlay custom target builds cleanly");
		const arts = artifactsOf(build);
		assert(arts.length == 1, "custom overlay emits one artifact");
		assert(fp.string.slice(arts[0].path) == "custom_overlay.mizu", "custom overlay target emits custom_overlay.mizu");
	}

	// 4. Build script with zero `// backends:` comment builds for both `targets.x86_linux` and `targets.c11` from `builtin.doir`.
	{
		enum buildScript = "src : compiler.byte_pointer = \"app.doir\"\n"
			~ "elf_out : compiler.byte_pointer = \"built_elf\"\n"
			~ "c_out : compiler.byte_pointer = \"built_app.c\"\n"
			~ "_ : compiler.pointer_sized = compiler.build.executable(src, targets.x86_linux, elf_out)\n"
			~ "_ : compiler.pointer_sized = compiler.build.executable(src, targets.c11, c_out)\n";
		Build build;
		scope(exit) free(build);
		assert(open(build, Prelude.init, baseDir ~ "/build_multi.doir", buildScript), "opens builtin-targets build script");
		assert(fp.dynarray.size(build.tower.targets) == 2, "build script keeps only x86_linux and c11 (pruning mizu)");
		assert(evaluate(build) == Outcome.built, "builtin-targets build script succeeds");
		const arts = artifactsOf(build);
		assert(arts.length == 2, "emits both ELF and C11 artifacts");
		assert(fp.string.slice(arts[0].path) == "built_elf", "first artifact is ELF");
		assert(fp.string.slice(arts[1].path) == "built_app.c", "second artifact is C11");
	}
}

@system unittest { // Phase 15.6 Wave B: target-defined relocation kind >= 64 resolved inside `jit_load_memory` via pure-DOIR `compiler_impl.apply_relocation`
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			enum jitCustomBackends = "x64_jit_reloc : namespace = {\n"
				~ "\tarch_path : compiler.byte_pointer = \"../architectures/architecture.x86.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(arch_path)\n"
				~ "\tabi_path : compiler.byte_pointer = \"../abis/abi.x86_64.sysv.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(abi_path)\n"
				~ "\tos_path : compiler.byte_pointer = \"../os/os.freestanding.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(os_path)\n"
				~ "\tformat_path : compiler.byte_pointer = \"../formats/format.jit.doir\"\n\t_ : compiler.pointer_sized = compiler.paste_file(format_path)\n"
				~ "\texport host_api : namespace = {\n"
				~ "\t\thost_lib_name : compiler.byte_pointer = \"doir-host\"\n\t\tself_lib : compiler.library = compiler.load_library(host_lib_name)\n"
				~ "\t\tbonus_t : type = (v: machine.u64) -> machine.u64\n\t\t_ : type = compiler.never_comptime(bonus_t)\n"
				~ "\t\texport host_bonus : bonus_t\n"
				~ "\t\tbonus_sym : compiler.byte_pointer = \"host_bonus\"\n\t\t_ : _ = compiler.set_symbol_name(host_bonus, bonus_sym)\n"
				~ "\t\t_ : _ = compiler.load_from_library(self_lib, host_bonus)\n"
				~ "\t\tcall_bonus_custom_t : type = (target_fn: compiler.entity, v: machine.u64) -> machine.u64\n"
				~ "\t\t_ : type = compiler.never_comptime(call_bonus_custom_t)\n"
				~ "\t\texport call_bonus_custom : call_bonus_custom_t = {\n"
				~ "\t\t\tzero : compiler.pointer_sized = 0\n\t\t\top_b8 : compiler.pointer_sized = 0xB8\n\t\t\top_e8 : compiler.pointer_sized = 0xE8\n"
				~ "\t\t\tb_aa : compiler.pointer_sized = 0xAA\n\t\t\tb_bb : compiler.pointer_sized = 0xBB\n\t\t\tb_cc : compiler.pointer_sized = 0xCC\n\t\t\tb_dd : compiler.pointer_sized = 0xDD\n"
				~ "\t\t\tneg4 : compiler.pointer_sized = 0xFFFFFFFFFFFFFFFC\n"
				~ "\t\t\targ_reg : compiler.assembler.register = compiler.assembler.register_for(machine.u64, v)\n"
				~ "\t\t\tout_reg : compiler.assembler.register = compiler.assembler.return_register(machine.u64)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.mov_rr(machine.rdi, arg_reg)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.emit_byte(op_b8)\n\t\t\t_ : compiler.pointer_sized = x64.emit_u32(zero)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.emit_byte(op_e8)\n"
				~ "\t\t\tpos : compiler.pointer_sized = compiler.position(object.code)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.emit_byte(b_aa)\n\t\t\t_ : compiler.pointer_sized = x64.emit_byte(b_bb)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.emit_byte(b_cc)\n\t\t\t_ : compiler.pointer_sized = x64.emit_byte(b_dd)\n"
				~ "\t\t\t_ : compiler.pointer_sized = compiler.relocate(object.code, pos, target_fn, compiler.relocations.first_target, neg4)\n"
				~ "\t\t\t_ : compiler.pointer_sized = x64.mov_rr(out_reg, machine.rax)\n"
				~ "\t\t\t_ : machine.u64 = compiler.indicate_return(machine.u64)\n"
				~ "\t\t}\n"
				~ "\t}\n"
				~ "\texport compiler_impl : namespace = {\n"
				~ "\t\tapply_relocation_t : type = (section: compiler.section, offset: compiler.pointer_sized, kind: compiler.pointer_sized, target_addr: compiler.u64, place_addr: compiler.u64, addend: compiler.i64) -> compiler.bit\n"
				~ "\t\t_ : type = compiler.always_comptime(apply_relocation_t)\n"
				~ "\t\tapply_relocation : apply_relocation_t = {\n"
				~ "\t\t\tone_p : compiler.pointer_sized = 1\n\t\t\ttwo_p : compiler.pointer_sized = 2\n\t\t\tthree_p : compiler.pointer_sized = 3\n"
				~ "\t\t\texp_aa : compiler.byte = 0xAA\n\t\t\tbit_zero : compiler.bit = 0\n\t\t\tbit_one : compiler.bit = 1\n"
				~ "\t\t\tis_custom : machine.u1 = std.integer.is_equal(kind, compiler.relocations.first_target)\n"
				~ "\t\t\tcur0 : compiler.byte = compiler.sections.byte_at(section, offset)\n"
				~ "\t\t\tsent_ok : machine.u1 = std.integer.is_equal(cur0, exp_aa)\n"
				~ "\t\t\tdo_it : machine.u1 = std.logical_and(is_custom, sent_ok)\n"
				~ "\t\t\tpatch_blk : block = {\n"
				~ "\t\t\t\ts8 : compiler.u64 = 8\n\t\t\t\ts16 : compiler.u64 = 16\n\t\t\t\ts24 : compiler.u64 = 24\n"
				~ "\t\t\t\toff1 : compiler.pointer_sized = std.integer.add(offset, one_p)\n"
				~ "\t\t\t\toff2 : compiler.pointer_sized = std.integer.add(offset, two_p)\n"
				~ "\t\t\t\toff3 : compiler.pointer_sized = std.integer.add(offset, three_p)\n"
				~ "\t\t\t\taddend_u : compiler.u64 = std.reinterpret_bits(addend)\n"
				~ "\t\t\t\tdest : compiler.u64 = std.integer.add(target_addr, addend_u)\n"
				~ "\t\t\t\tdisp : compiler.u64 = std.integer.subtract(dest, place_addr)\n"
				~ "\t\t\t\tb0 : compiler.byte = std.numbers.truncate(disp)\n"
				~ "\t\t\t\tw1 : compiler.u64 = std.integer.shift_right(disp, s8)\n\t\t\t\tb1 : compiler.byte = std.numbers.truncate(w1)\n"
				~ "\t\t\t\tw2 : compiler.u64 = std.integer.shift_right(disp, s16)\n\t\t\t\tb2 : compiler.byte = std.numbers.truncate(w2)\n"
				~ "\t\t\t\tw3 : compiler.u64 = std.integer.shift_right(disp, s24)\n\t\t\t\tb3 : compiler.byte = std.numbers.truncate(w3)\n"
				~ "\t\t\t\t_ : compiler.byte = compiler.patch(section, offset, b0)\n"
				~ "\t\t\t\t_ : compiler.byte = compiler.patch(section, off1, b1)\n"
				~ "\t\t\t\t_ : compiler.byte = compiler.patch(section, off2, b2)\n"
				~ "\t\t\t\t_ : compiler.byte = compiler.patch(section, off3, b3)\n"
				~ "\t\t\t\t_ : _ = std.block_result(bit_one)\n"
				~ "\t\t\t}\n"
				~ "\t\t\tskip_blk : block = { _ : _ = std.block_result(bit_zero) ; }\n"
				~ "\t\t\tout_bit : compiler.bit = std.if(do_it, patch_blk, skip_blk)\n"
				~ "\t\t\t_ : _ = std.return(out_bit)\n"
				~ "\t\t}\n"
				~ "\t}\n"
				~ "}\n"
				~ "export targets : namespace = {\n"
				~ "\texport jit_reloc : compiler.level = compiler.levels.make(x64_jit_reloc)\n"
				~ "\t_ : compiler.level = compiler.levels.lower_to(jit_reloc, compiler.levels.builtin, x64_jit_reloc.object.jit_schedule)\n"
				~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, jit_reloc, x64_jit_reloc.machine.std_schedule)\n"
				~ "\t_ : compiler.level = compiler.levels.set_host(jit_reloc)\n"
				~ "}\n";
			enum jitCustomProgram = "// backends: bin/wave_b_jit_reloc_backends.doir\n"
				~ "c42 : std.u64 = 42\n"
				~ "r42 : std.u64 = std.comptime_to_runtime(c42)\n"
				~ "fn_ent : compiler.entity = std.meta.entity_of(host_api.host_bonus)\n"
				~ "dummy : std.u64 = host_api.host_bonus(r42)\n"
				~ "custom : std.u64 = host_api.call_bonus_custom(fn_ent, dummy)\n"
				~ "_ : std.u64 = std.return(custom)\n";
			assert(fp.io.writeFile("bin/wave_b_jit_reloc_backends.doir", jitCustomBackends), "writes Wave B JIT custom-reloc backend");
			scope(exit) cast(void) fp.io.removeFile("bin/wave_b_jit_reloc_backends.doir");
			Build jitBuild;
			scope(exit) free(jitBuild);
			jitBuild.jitResolver = &testJitHostResolver;
			assert(open(jitBuild, Prelude.init, "wave_b_jit_reloc_prog.doir", jitCustomProgram), "opens Wave B JIT custom-reloc program");
			assert(evaluate(jitBuild) == Outcome.built, "Wave B JIT custom-reloc build succeeds");
			assert(jitBuild.jitImage.ok, "Wave B JIT LoadedImage is W^X sealed");
			alias EntryFn = extern(C) ulong function() @nogc nothrow;
			auto entryFn = cast(EntryFn) jitBuild.jitImage.entryAddress;
			// 42 + 100 (normal host_bonus) + 100 (custom kind=64 host_bonus patched in jit_load_memory) == 242
			assert(entryFn() == 242, "JIT code patched by pure-DOIR compiler_impl.apply_relocation returns 242");
		}

		// Live in-store evaluateScratch and probeScratch reuse one openSharedBase build across calls and roll back all writes and diagnostics.
		{
			auto store = ecrs.context.create();
			scope(exit) ecrs.context.free(store);
			auto engine = doir.query.create(store);
			scope(exit) doir.query.free(engine);
			doir.core.strings.Strings strings;
			scope(exit) doir.core.strings.free(strings);
			engine.strings = &strings;
			Build base;
			scope(exit) free(base);
			assert(openSharedBase(base, engine, strings, Prelude.init), "openSharedBase succeeds for scratch evaluation");

			immutable entityCountBefore = ecrs.context.entityCount(store);
			immutable file1 = doir.source.addFile(engine, strings, "scratch_a.doir");
			enum src1 = "sq_t : type = (n : std.i64) -> std.i64\n"
				~ "_ : type = std.types.always_comptime(sq_t)\n"
				~ "sq : sq_t = {\n"
				~ "\tr : std.i64 = std.integer.multiply(n, n)\n"
				~ "\t_ : _ = std.return(r)\n"
				~ "}\n"
				~ "seven : std.i64 = 7\n"
				~ "ans : std.i64 = sq(seven)\n";
			assert(doir.source.commit(engine, strings, file1, src1) == 0, "scratch_a parses");
			immutable root1 = doir.source.rootOf(engine, file1);
			immutable ans1 = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root1).related[4];

			auto res1 = evaluateScratch(base, root1, ans1);
			scope(exit) free(res1);
			assert(res1.status == ScratchStatus.evaluated, "evaluateScratch folds comptime function call");
			assert(res1.value.kind == doir.core.components.semantics.ComptimeKind.integer, "sq(7) yields integer");
			assert(res1.value.bits == 49, "sq(7) == 49");
			assert(!ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(store, ans1), "Comptime component rolled back after evaluateScratch");
			assert(!ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(store, root1), "NameIndex rolled back after evaluateScratch");
			assert(fp.dynarray.size(base.semantics.evaluation.diagnostics) == 0, "no diagnostics leaked by evaluateScratch");

			// After one-time native comptime target prewarm, subsequent evaluateScratch calls leak zero entities.
			immutable afterWarmCount = ecrs.context.entityCount(store);
			auto res2 = evaluateScratch(base, root1, ans1);
			scope(exit) free(res2);
			assert(res2.status == ScratchStatus.evaluated, "second evaluateScratch reuses shared base");
			assert(res2.value.bits == 49, "second evaluateScratch produces 49");
			assert(ecrs.context.entityCount(store) == afterWarmCount, "no temporary entities leaked by evaluateScratch");
			assert(fp.dynarray.size(base.semantics.evaluation.diagnostics) == 0, "no diagnostics leaked by second evaluateScratch");

			immutable file2 = doir.source.addFile(engine, strings, "scratch_probe.doir");
			enum src2 = "ok_p : block = { v : std.u64 = 5 ; }\n"
				~ "bad_p : block = { v : std.u64 = missing_name ; }\n";
			assert(doir.source.commit(engine, strings, file2, src2) == 0, "scratch_probe parses");
			immutable root2 = doir.source.rootOf(engine, file2);
			const probeItems = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root2).related);
			immutable afterProbeCommitCount = ecrs.context.entityCount(store);
			assert(probeScratch(base, root2, probeItems[0]) == doir.core.compiles.ProbeResult.compiles, "valid probeScratch compiles");
			assert(probeScratch(base, root2, probeItems[1]) == doir.core.compiles.ProbeResult.fails, "invalid probeScratch fails cleanly");
			assert(ecrs.context.entityCount(store) == afterProbeCommitCount, "no temporary entities leaked by probeScratch");
			assert(fp.dynarray.size(base.semantics.evaluation.diagnostics) == 0, "no diagnostics leaked by failed probeScratch");
			assert(entityCountBefore > 0, "shared base populated store");
		}
	}
}
