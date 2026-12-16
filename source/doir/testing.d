/// Pure-DOIR unit testing driver (`roadmap.md` Phase 15.6 Wave G, `AT-Type`, `AT-Query`, `DG-Report`, `DG-Assert`, `H-Det`, `O-Build`).
/// Discovers `unit_test` entities from ECRS `AttributesLog`, executes comptime-eligible tests incrementally via memoized `RunComptimeTest` queries without aborting on failure, and implements the thin `doir test` CLI verb (building synthesized multi-target runtime runners via `std/testing.doir` and executing them outside comptime).
///
/// Examples:
/// ---
/// static import doir.query;
/// static assert(doir.query.isQuery!RunComptimeTest);
/// ---
module doir.testing;

static import diagnose;
static import doir.build;
static import doir.components.query;
static import doir.comptime;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.emission;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.imports;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.positions;
static import doir.core.std.memory;
static import doir.core.strings;
static import doir.core.types;
static import doir.mizu_runner;
static import doir.module_cache;
static import doir.query;
static import doir.query.runtime;
static import doir.semantics;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.io;
static import fp.io.directory;
static import fp.io.file;
static import fp.os;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Execution status of one discovered unit test.
enum TestStatus : ubyte {
	passed, /// Test completed with zero assertion failures (or expected trap occurred).
	failed, /// Test failed an assertion, trapped unexpectedly, or missed an expected trap.
	skipped, /// Test was not eligible for this stage (e.g., runtime-only during comptime).
}

/// Metadata discovered for one ECRS-marked `unit_test` declaration.
struct DiscoveredTest {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity; /// Function entity marked with `unit_test`.
	fp.string.String name; /// Declaration name from `Name`, or `"unnamed_test"`; owned.
	fp.string.String filePath; /// Source file path from `doir.core.locations.locate`; owned.
	fp.string.String tags; /// Optional comma-separated tags from `test_tags`; owned.
	size_t startLine = 0; /// 1-based starting source line, or `0` if unavailable.
	size_t startColumn = 0; /// 1-based starting source column, or `0` if unavailable.
	size_t startByte = 0; /// Byte offset of the test declaration within its file root.
	size_t endByte = 0; /// Exclusive byte end of the test declaration within its file root.
	ubyte stage = 0; /// `0=auto`, `1=comptime`, `2=runtime`, `3=both`.
	bool expectTrap = false; /// True when marked with `test_expect_trap != 0`.
	bool hasContextParam = false; /// True when signature takes `(ctx: testing.context_ptr) -> void`.
	bool isAlwaysComptime = false; /// True when the function or its type carries `Flags.AlwaysComptime`.
	bool isNeverComptime = false; /// True when the function or its type carries `Flags.NeverComptime`.
}

/// Memoized value returned by `RunComptimeTest` for one `unit_test` entity.
struct ComptimeTestResult {
	TestStatus status = TestStatus.skipped; /// Outcome of comptime test evaluation.
	ulong checkCount = 0; /// Number of assertions recorded in `testing.context`.
	ulong failedCount = 0; /// Number of failed assertions recorded in `testing.context`.
	bool ran = false; /// True when comptime execution actually ran the test body.
}

/// Aggregate counts from running comptime unit tests over a scope.
struct ComptimeSummary {
	size_t passed = 0; /// Number of comptime tests that passed.
	size_t failed = 0; /// Number of comptime tests that failed.
	size_t skipped = 0; /// Number of tests skipped at comptime (runtime-only).
}

/// Releases owned strings held by `test`.
///
/// Params:
///   test = Discovered test descriptor to free.
/// Examples:
/// ---
/// DiscoveredTest item;
/// free(item);
/// assert(item.stage == 0);
/// ---
void free(ref DiscoveredTest test) {
	fp.string.free(test.name);
	fp.string.free(test.filePath);
	fp.string.free(test.tags);
	test = DiscoveredTest.init;
}

/// Releases every `DiscoveredTest` entry and frees `list`.
///
/// Params:
///   list = Dynamic array of discovered tests to release.
/// Examples:
/// ---
/// static import fp.dynarray;
/// fp.dynarray.DynamicArray!DiscoveredTest items;
/// freeTests(items);
/// assert(fp.dynarray.size(items) == 0);
/// ---
void freeTests(ref fp.dynarray.DynamicArray!DiscoveredTest list) {
	foreach (ref item; fp.dynarray.slice(list)) free(item);
	fp.dynarray.free(list);
}

/// Returns true when `test` is eligible to execute at comptime (`doir check`, `doir lsp`, or `doir test` comptime stage).
///
/// Params:
///   test = Discovered test metadata.
///
/// Returns: True if comptime execution should run `test`.
/// Examples:
/// ---
/// DiscoveredTest item;
/// item.stage = 2;
/// assert(!isComptimeEligible(item));
/// item.stage = 1;
/// assert(isComptimeEligible(item));
/// ---
bool isComptimeEligible(ref const DiscoveredTest test) {
	if (test.stage == 2 || test.isNeverComptime) return false;
	return true;
}

/// Returns true when `test` is eligible to run in a synthesized runtime runner (`doir test`).
///
/// Params:
///   test = Discovered test metadata.
///
/// Returns: True if runtime runners should include `test`.
/// Examples:
/// ---
/// DiscoveredTest item;
/// item.stage = 1;
/// assert(!isRuntimeEligible(item));
/// item.stage = 2;
/// assert(isRuntimeEligible(item));
/// ---
bool isRuntimeEligible(ref const DiscoveredTest test) {
	if (test.stage == 1 || test.isAlwaysComptime) return false;
	return true;
}

/// Returns true when `test` matches optional substring `nameFilter` and tag substring `tagFilter`.
///
/// Params:
///   test = Discovered test metadata.
///   nameFilter = Required substring in `test.name`, or empty to accept all.
///   tagFilter = Required substring in `test.tags`, or empty to accept all.
///
/// Returns: True if both filters match.
/// Examples:
/// ---
/// DiscoveredTest item;
/// assert(matchesFilter(item, "", ""));
/// ---
bool matchesFilter(ref const DiscoveredTest test, const(char)[] nameFilter, const(char)[] tagFilter) {
	if (nameFilter.length > 0 && !fp.string.contains(fp.string.slice(test.name), nameFilter)) return false;
	if (tagFilter.length > 0 && !fp.string.contains(fp.string.slice(test.tags), tagFilter)) return false;
	return true;
}


// --- discovery ---------------------------------------------------------------

/// Discovers all ECRS `unit_test`-marked function declarations within `scopeRoot` (or the entire store when `scopeRoot == invalidEntity`).
///
/// Params:
///   evaluation = Evaluated store and string table.
///   scopeRoot = Enclosing block/file root to restrict discovery to, or `invalidEntity` for all tests.
///   out_ = Receives discovered test descriptors in deterministic ECRS slot order.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// fp.dynarray.DynamicArray!DiscoveredTest found;
/// scope(exit) freeTests(found);
/// assert(discoverUnitTests(evaluation, ecrs.registry.invalidEntity, found));
/// assert(fp.dynarray.size(found) == 0);
/// ---
bool discoverUnitTests(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId scopeRoot, ref fp.dynarray.DynamicArray!DiscoveredTest out_) {
	if (evaluation.store is null || evaluation.strings is null) return true;
	auto store = evaluation.store;
	immutable logId = ecrs.registry.componentId!(doir.core.components.effects.AttributesLog)();
	auto storage = logId == fp.pointer.notFound ? null : ecrs.context.getStorage(*store, logId);
	if (storage is null) return true;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		if (scopeRoot != ecrs.registry.invalidEntity && !withinScope(*store, owner, scopeRoot)) continue;
		if (!doir.core.evaluation.hasBody(*store, owner)) continue;
		DiscoveredTest item;
		if (!extractTestMetadata(evaluation, owner, item)) {
			free(item);
			if (evaluation.refused) return false;
			continue;
		}
		if (!fp.dynarray.pushBack(out_, item)) {
			free(item);
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}


// --- memoized comptime test execution ----------------------------------------

version(unittest) package(doir) size_t comptimeTestQueryRuns = 0;

/// Incremental memoized query executing one comptime-eligible `unit_test` entity without aborting other tests (`DG-Assert`, `DG-Report`).
struct RunComptimeTest {
	alias Key = ecrs.relation.Relation!1; /// The `unit_test` function entity id.
	alias Value = ComptimeTestResult; /// Cached pass/fail/skip status and check counts.

	/// Executes `key.related[0]` in comptime mode and stores any emitted diagnostics on this query entity.
	///
	/// Params:
	///   engine = Active build or LSP query engine.
	///   key = Single-entity relation holding the `unit_test` function entity.
	///
	/// Returns: `ComptimeTestResult` summarizing the run.
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!RunComptimeTest);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		version(unittest) ++comptimeTestQueryRuns;
		ComptimeTestResult result;
		immutable fnEntity = key.related[0];
		if (fnEntity == ecrs.registry.invalidEntity) return result;
		if (!recordSubtreeReads(engine, fnEntity, 0)) return result;
		auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
		if (semantics is null) return result;
		auto evaluation = &semantics.evaluation;
		auto build = cast(doir.build.Build*) evaluation.builtinContext;
		if (build is null) return result;
		DiscoveredTest meta;
		scope(exit) free(meta);
		if (!extractTestMetadata(*evaluation, fnEntity, meta)) return result;
		if (!isComptimeEligible(meta)) return result;
		return executeComptimeTest(engine, *build, *evaluation, meta);
	}
}

/// Runs all comptime-eligible `unit_test` functions within `scopeRoot` (or whole store when `invalidEntity`) via memoized `RunComptimeTest` queries.
/// Does not abort remaining tests when one test fails or traps.
///
/// Params:
///   build = Active build holding the query engine and comptime host.
///   scopeRoot = Enclosing block/file root, or `invalidEntity` for all discovered tests.
///   nameFilter = Optional name substring filter.
///   tagFilter = Optional tag substring filter.
///   summary = Optional output pointer receiving pass/fail/skip counts.
///   emitTo = Optional `diagnose.Manager` receiving replayed query diagnostics (used by `doir lsp`).
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.build;
/// static import ecrs.registry;
/// doir.build.Build build;
/// scope(exit) doir.build.free(build);
/// assert(doir.build.open(build, doir.build.Prelude.init, "a.doir", "x : std.u8 = 1\n"));
/// assert(doir.build.evaluate(build) == doir.build.Outcome.built);
/// ComptimeSummary summary;
/// assert(runComptimeTests(build, build.subject, null, null, &summary));
/// assert(summary.failed == 0);
/// ---
bool runComptimeTests(ref doir.build.Build build, ecrs.registry.EntityId scopeRoot, const(char)[] nameFilter = null, const(char)[] tagFilter = null, ComptimeSummary* summary = null, diagnose.Manager* emitTo = null) {
	auto evaluation = &build.semantics.evaluation;
	auto engine = build.activeEngine;
	if (engine is null) return true;
	fp.dynarray.DynamicArray!DiscoveredTest tests;
	scope(exit) freeTests(tests);
	if (!discoverUnitTests(*evaluation, scopeRoot, tests)) return false;

	diagnose.Manager* savedDiag;
	savedDiag = engine.diagnostics;
	engine.diagnostics = null;
	scope(exit) engine.diagnostics = savedDiag;

	foreach (ref item; fp.dynarray.slice(tests)) {
		if (!matchesFilter(item, nameFilter, tagFilter)) continue;
		if (!isComptimeEligible(item)) {
			if (summary !is null) ++summary.skipped;
			continue;
		}
		immutable key = RunComptimeTest.Key([item.entity]);
		const outcome = doir.query.query!RunComptimeTest(*engine, key);
		if (outcome is null) return false;
		if (summary !is null) {
			if (outcome.status == TestStatus.passed) ++summary.passed;
			else if (outcome.status == TestStatus.failed) ++summary.failed;
			else ++summary.skipped;
		}
		if (emitTo !is null) {
			engine.diagnostics = emitTo;
			immutable okEmit = doir.query.runtime.emitQueryDiagnostics(*engine, doir.query.find!RunComptimeTest(*engine, key));
			engine.diagnostics = null;
			if (!okEmit) return false;
		}
	}
	return true;
}


// --- `doir test` CLI verb ----------------------------------------------------

private enum ReportFormat : ubyte { human, tap, json }

private struct TestCliOptions {
	fp.dynarray.DynamicArray!(fp.string.String) inputs;
	fp.dynarray.DynamicArray!(const(char)[]) defines;
	const(char)[] filter = null;
	const(char)[] tag = null;
	const(char)[] target = null;
	const(char)[] moduleRoot = null;
	double comptimeTimeout = 0;
	doir.comptime.ComptimeHost comptimeHost = doir.comptime.ComptimeHost.auto_;
	ulong jobs = 1;
	ReportFormat format = ReportFormat.human;
	bool comptimeOnly = false;
	bool runtimeOnly = false;
	bool verifyPasses = false;
}

private void freeCliOptions(ref TestCliOptions opts) {
	foreach (ref item; fp.dynarray.slice(opts.inputs)) fp.string.free(item);
	fp.dynarray.free(opts.inputs);
	fp.dynarray.free(opts.defines);
}

/// Runs the `doir test` command-line mode (`roadmap.md` Phase 15.6 Wave G): discovers `*_test.doir`/`*_test.doirp` files or tests named files, injects `-D"doir_test : compiler.bit = 1"`, runs comptime `unit_test`s, builds synthesized runtime runners for `--target`, and executes them outside comptime (`H-Det`).
///
/// Params:
///   argc = Process argument count.
///   argv = Process argument vector (`argv[1] == "test"`).
///   prelude = Default compiler prelude (`builtin.doir`, `std/`, `reference/`).
///
/// Returns: `0` when all tests pass, `1` on failure or invalid options.
/// Examples:
/// ---
/// assert(defaultRuntimeTarget().length > 0);
/// ---
int runTestCommand(int argc, char** argv, doir.build.Prelude prelude) {
	TestCliOptions opts;
	scope(exit) freeCliOptions(opts);
	if (!parseTestCli(opts, argc, argv)) return 1;
	prelude.moduleRoot = opts.moduleRoot;
	if (!ensureDoirTestDefine(opts.defines)) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory\n");
		return 1;
	}

	fp.dynarray.DynamicArray!(fp.string.String) files;
	scope(exit) {
		foreach (ref path; fp.dynarray.slice(files)) fp.string.free(path);
		fp.dynarray.free(files);
	}
	if (!collectTestFiles(opts, files)) return 1;
	if (fp.dynarray.size(files) == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: no test files found (pass files/directories or name files `*_test.doir` / `*_test.doirp`)\n");
		return 1;
	}
	sortPaths(fp.dynarray.slice(files));

	bool allPassed = true;
	ComptimeSummary totalComptime;
	fp.dynarray.DynamicArray!(fp.string.String) runtimeFiles;
	scope(exit) {
		foreach (ref path; fp.dynarray.slice(runtimeFiles)) fp.string.free(path);
		fp.dynarray.free(runtimeFiles);
	}

	foreach (ref pathStr; fp.dynarray.slice(files)) {
		const path = fp.string.slice(pathStr);
		bool hasRuntimeTests;
		hasRuntimeTests = false;
		immutable fileOk = evaluateTestSourceFile(path, opts, prelude, hasRuntimeTests, totalComptime);
		allPassed &= fileOk;
		if (hasRuntimeTests && !opts.comptimeOnly) {
			const copied = fp.string.clone(path);
			if (copied.isNull || !fp.dynarray.pushBack(runtimeFiles, cast(fp.string.String) copied.get)) {
				cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory\n");
				return 1;
			}
		}
	}

	if (!opts.comptimeOnly && fp.dynarray.size(runtimeFiles) > 0) {
		immutable runtimeOk = buildAndRunRuntimeSuite(fp.dynarray.slice(runtimeFiles), opts, prelude);
		allPassed &= runtimeOk;
	} else if (totalComptime.passed + totalComptime.failed > 0) {
		printComptimeSummary(totalComptime, opts.format);
	}
	return allPassed ? 0 : 1;
}

/// Returns the default runtime test target name for this host (`"x86_linux"` on Linux x86-64, else `"mizu"`).
///
/// Returns: Default target identifier string.
/// Examples:
/// ---
/// assert(defaultRuntimeTarget() == "x86_linux" || defaultRuntimeTarget() == "mizu");
/// ---
string defaultRuntimeTarget() {
	version(linux) {
		version(X86_64) return "x86_linux";
		else return "mizu";
	} else {
		return "mizu";
	}
}


// --- internal: discovery and metadata extraction -----------------------------

private bool withinScope(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId scopeRoot) {
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (cursor == scopeRoot) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
	}
	return false;
}

private const(char)[] entityNameSlice(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId cursor = entity;
	foreach (hop; 0 .. 4) {
		if (cursor == ecrs.registry.invalidEntity) return null;
		if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, cursor))
			return doir.core.strings.text(strings, named.value);
		const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(store, cursor);
		if (made is null || made.declaration == cursor) return null;
		cursor = made.declaration;
	}
	return null;
}

private bool populateTestLocation(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId owner, ref DiscoveredTest out_) {
	auto store = evaluation.store;
	const span = doir.core.locations.rootRange(*store, owner);
	if (!span.isNull) {
		out_.startByte = span.get.start;
		out_.endByte = span.get.end;
	}
	const(char)[] fileSlice = null;
	const(char)[] textSlice = null;
	if (!span.isNull) {
		if (const ownerFile = doir.core.evaluation.fileOf(evaluation, span.get.root)) {
			fileSlice = fp.string.slice(ownerFile.path);
			textSlice = fp.string.slice(ownerFile.text);
		}
	}
	const located = doir.core.locations.locationOf(*store, owner, fileSlice, textSlice);
	if (located.isNull) return true;
	const lc = located.get.lineColumn;
	out_.startLine = lc.start.line;
	out_.startColumn = lc.start.column;
	if (lc.file.length == 0) return true;
	const clonedFile = fp.string.clone(lc.file);
	if (clonedFile.isNull) {
		evaluation.refused = true;
		return false;
	}
	out_.filePath = cast(fp.string.String) clonedFile.get;
	return true;
}

private bool extractTestMetadata(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId owner, ref DiscoveredTest out_) {
	auto store = evaluation.store;
	auto strings = evaluation.strings;
	const log = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*store, owner);
	if (log is null) return false;

	bool isTest = false;
	ubyte stage = 0;
	bool expectTrap = false;
	const(char)[] tagsSlice = null;
	foreach (ref entry; fp.dynarray.slice(log.entries)) {
		immutable attrType = entry.effect.related[0];
		immutable attrVal = entry.effect.related[1];
		const attrName = entityNameSlice(*store, *strings, attrType);
		if (attrName == "unit_test") {
			isTest = true;
		} else if (attrName == "test_stage" && attrVal != ecrs.registry.invalidEntity) {
			if (const cv = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, attrVal))
				if (cv.kind == doir.core.components.semantics.ComptimeKind.integer) stage = cast(ubyte) cv.bits;
		} else if (attrName == "test_expect_trap" && attrVal != ecrs.registry.invalidEntity) {
			if (const cv = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, attrVal))
				if (cv.kind == doir.core.components.semantics.ComptimeKind.integer) expectTrap = cv.bits != 0;
		} else if (attrName == "test_tags" && attrVal != ecrs.registry.invalidEntity) {
			if (const cv = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, attrVal))
				if (cv.kind == doir.core.components.semantics.ComptimeKind.bytes)
					tagsSlice = doir.core.strings.text(*strings, doir.core.strings.StringId(cast(uint) cv.bits));
		}
	}
	if (!isTest) return false;

	out_.entity = owner;
	out_.stage = stage;
	out_.expectTrap = expectTrap;
	const rawName = entityNameSlice(*store, *strings, owner);
	const clonedName = fp.string.clone(rawName.length > 0 ? rawName : "unnamed_test");
	if (clonedName.isNull) {
		evaluation.refused = true;
		return false;
	}
	out_.name = cast(fp.string.String) clonedName.get;
	if (tagsSlice.length > 0) {
		const clonedTags = fp.string.clone(tagsSlice);
		if (clonedTags.isNull) {
			evaluation.refused = true;
			return false;
		}
		out_.tags = cast(fp.string.String) clonedTags.get;
	}
	if (!populateTestLocation(evaluation, owner, out_)) return false;
	inspectSignatureAndFlags(evaluation, owner, out_);
	return true;
}

private void inspectSignatureAndFlags(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId owner, ref DiscoveredTest out_) {
	auto store = evaluation.store;
	if (const fl = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, owner)) {
		if ((fl.flags & doir.core.components.ast.Flags.AlwaysComptime) != 0) out_.isAlwaysComptime = true;
		if ((fl.flags & doir.core.components.ast.Flags.NeverComptime) != 0) out_.isNeverComptime = true;
	}
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, owner);
	if (typeOf is null) return;
	immutable fnType = doir.core.types.through(*store, typeOf.type);
	immutable typeFlags = doir.core.types.flagsAt(evaluation, fnType, doir.core.positions.end);
	if ((typeFlags & doir.core.components.ast.Flags.AlwaysComptime) != 0) out_.isAlwaysComptime = true;
	if ((typeFlags & doir.core.components.ast.Flags.NeverComptime) != 0) out_.isNeverComptime = true;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType))
		out_.hasContextParam = fp.dynarray.size(inputs.related) == 1;
}


// --- internal: comptime test execution ---------------------------------------

// bounded: `doir.core.limits.maxNesting + 2`, checked on entry
private bool recordSubtreeReads(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity, size_t depth) {
	if (!doir.query.read(engine, entity)) return false;
	if (depth >= doir.core.limits.maxNesting + 2) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, entity);
	if (block is null) return true;
	foreach (child; fp.dynarray.slice(block.related))
		if (!recordSubtreeReads(engine, child, depth + 1)) return false;
	return true;
}

private void dropDiagnosticsFrom(ref doir.core.evaluation.Evaluation evaluation, size_t startIndex) {
	auto items = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref diagnostic; items[startIndex .. $])
		doir.core.diagnostics.free(diagnostic);
	cast(void) fp.dynarray.resize(evaluation.diagnostics, startIndex);
}

private void transferTestDiagnostics(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, size_t before) {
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

private bool hasNewErrorDiagnostic(ref const doir.core.evaluation.Evaluation evaluation, size_t before) {
	const items = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref diagnostic; items[before .. $])
		if (diagnostic.kind == diagnose.Kind.error) return true;
	return false;
}

private ecrs.registry.EntityId contextParamTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId fnEntity) {
	auto store = evaluation.store;
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, fnEntity);
	if (typeOf is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.through(*store, typeOf.type);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	if (inputs is null || fp.dynarray.size(inputs.related) != 1) return ecrs.registry.invalidEntity;
	const pType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, inputs.related[0]);
	return pType is null ? ecrs.registry.invalidEntity : doir.core.types.through(*store, pType.type);
}

private ComptimeTestResult executeComptimeTest(ref doir.query.QueryEngine engine, ref doir.build.Build build, ref doir.core.evaluation.Evaluation evaluation, ref const DiscoveredTest meta) @trusted {
	ComptimeTestResult outcome;
	immutable beforeDiag = fp.dynarray.size(evaluation.diagnostics);
	immutable savedPendingAt = evaluation.pendingAt;
	const savedPendingReason = evaluation.pendingReason;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	scope(exit) {
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedPendingReason;
	}

	ubyte* ctxMem = null;
	doir.core.components.semantics.Comptime[1] argBuf;
	const(doir.core.components.semantics.Comptime)[] callArguments = null;
	if (meta.hasContextParam) {
		immutable paramType = contextParamTypeOf(evaluation, meta.entity);
		size_t ctxBytes = 32;
		size_t ctxAlign = 8;
		if (paramType != ecrs.registry.invalidEntity) {
			if (const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, paramType)) {
				const layout = doir.core.types.layoutOf(evaluation, doir.core.types.through(*evaluation.store, ptrInfo.pointee));
				if (!layout.isNull) {
					if (layout.get.size >= 8) ctxBytes = cast(size_t) ((layout.get.size + 7) / 8);
					if (layout.get.alignment >= 8) ctxAlign = cast(size_t) ((layout.get.alignment + 7) / 8);
				}
			}
		}
		if (ctxBytes < 32) ctxBytes = 32;
		if (ctxAlign < 8) ctxAlign = 8;
		ctxMem = doir.core.std.memory.heapAllocate(evaluation.comptimeMemory, ctxBytes, ctxAlign);
		if (ctxMem is null) {
			evaluation.refused = true;
			doir.query.fail(engine);
			return outcome;
		}
		argBuf[0] = doir.core.components.semantics.Comptime([paramType], cast(ulong) cast(size_t) ctxMem, doir.core.components.semantics.ComptimeKind.pointer);
		callArguments = argBuf[];
	}
	scope(exit) if (ctxMem !is null) cast(void) doir.core.std.memory.heapFree(evaluation.comptimeMemory, ctxMem);

	immutable policy = (meta.stage == 0 && !meta.isAlwaysComptime)
		? doir.comptime.FailurePolicy.softenToPending
		: doir.comptime.FailurePolicy.reportErrors;
	doir.core.components.semantics.Comptime retVal;
	immutable hookRes = doir.comptime.evaluate(build.comptime, evaluation, meta.entity, meta.entity, callArguments, retVal, policy);

	if (ctxMem !is null) {
		ulong checks;
		ulong fails;
		checks = 0;
		fails = 0;
		if (doir.core.std.memory.checkedLoadScalar(evaluation.comptimeMemory, ctxMem, 8, checks))
			outcome.checkCount = checks;
		if (doir.core.std.memory.checkedLoadScalar(evaluation.comptimeMemory, ctxMem + 8, 8, fails))
			outcome.failedCount = fails;
	}

	if (evaluation.refused) {
		evaluation.refused = false;
		dropDiagnosticsFrom(evaluation, beforeDiag);
		doir.query.fail(engine);
		return outcome;
	}
	return finalizeComptimeTest(engine, evaluation, meta, hookRes, beforeDiag, outcome);
}

private ComptimeTestResult finalizeComptimeTest(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, ref const DiscoveredTest meta, doir.core.host.HookResult hookRes, size_t beforeDiag, ComptimeTestResult outcome) {
	if (hookRes == doir.core.host.HookResult.pending) {
		if (meta.stage == 0 && !meta.isAlwaysComptime) {
			dropDiagnosticsFrom(evaluation, beforeDiag);
			outcome.status = TestStatus.skipped;
			outcome.ran = false;
			return outcome;
		}
		outcome.ran = true;
		outcome.status = TestStatus.failed;
		if (!hasNewErrorDiagnostic(evaluation, beforeDiag)) {
			const reason = evaluation.pendingReason.length > 0 ? evaluation.pendingReason : "comptime unit test could not be evaluated at comptime";
			cast(void) doir.core.evaluation.report(evaluation, meta.entity, diagnose.Kind.error, reason, "mark runtime-only tests with `testing.stages.runtime`");
		}
		transferTestDiagnostics(engine, evaluation, beforeDiag);
		return outcome;
	}

	outcome.ran = true;
	if (meta.expectTrap) {
		if (hookRes == doir.core.host.HookResult.failed) {
			dropDiagnosticsFrom(evaluation, beforeDiag);
			outcome.status = TestStatus.passed;
			return outcome;
		}
		outcome.status = TestStatus.failed;
		cast(void) doir.core.evaluation.report(evaluation, meta.entity, diagnose.Kind.error, "unit test expected a comptime trap, but completed without trapping", "ensure this `expect_trap` test triggers `std.diagnostics.assert`, overflow, or a checked trap");
		transferTestDiagnostics(engine, evaluation, beforeDiag);
		return outcome;
	}

	immutable hasErr = hasNewErrorDiagnostic(evaluation, beforeDiag);
	if (hookRes == doir.core.host.HookResult.failed || outcome.failedCount > 0 || hasErr) {
		outcome.status = TestStatus.failed;
		if (!hasErr)
			cast(void) doir.core.evaluation.report(evaluation, meta.entity, diagnose.Kind.error, "unit test failed", "inspect failing `testing.expect` checks in this test");
		transferTestDiagnostics(engine, evaluation, beforeDiag);
		return outcome;
	}
	outcome.status = TestStatus.passed;
	transferTestDiagnostics(engine, evaluation, beforeDiag);
	return outcome;
}


// --- internal: CLI parsing and file discovery --------------------------------

private bool parseTestCli(ref TestCliOptions opts, int argc, char** argv) {
	for (int i = 2; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (!fp.string.startsWith(argument, "-")) {
			const cloned = fp.string.clone(argument);
			if (cloned.isNull || !fp.dynarray.pushBack(opts.inputs, cast(fp.string.String) cloned.get)) return false;
			continue;
		}
		if (!parseTestFlag(opts, argument, argc, argv, i)) return false;
	}
	if (opts.target.length == 0) opts.target = defaultRuntimeTarget();
	return true;
}

private bool parseValueOption(const(char)[] argument, const(char)[] flagName, const(char)[] prefix, int argc, char** argv, ref int i, ref const(char)[] value) {
	if (fp.string.startsWith(argument, prefix)) {
		value = argument[prefix.length .. $];
		return true;
	}
	if (argument == flagName && i + 1 < argc) {
		value = fp.string.slice(argv[++i]);
		return true;
	}
	return false;
}

private bool parseSimpleTestFlag(ref TestCliOptions opts, const(char)[] argument) {
	if (argument == "--tap") { opts.format = ReportFormat.tap; return true; }
	if (argument == "--json") { opts.format = ReportFormat.json; return true; }
	if (argument == "--comptime-only") { opts.comptimeOnly = true; return true; }
	if (argument == "--runtime-only") { opts.runtimeOnly = true; return true; }
	if (argument == "--verify-passes") { opts.verifyPasses = true; return true; }
	return false;
}

private bool parseTestFlag(ref TestCliOptions opts, const(char)[] argument, int argc, char** argv, ref int i) {
	if (parseSimpleTestFlag(opts, argument)) return true;
	const(char)[] raw = null;
	if (parseValueOption(argument, "--filter", "--filter=", argc, argv, i, opts.filter)) return true;
	if (parseValueOption(argument, "--tag", "--tag=", argc, argv, i, opts.tag)) return true;
	if (parseValueOption(argument, "--target", "--target=", argc, argv, i, opts.target)) return true;
	if (parseValueOption(argument, "--module-root", "--module-root=", argc, argv, i, opts.moduleRoot)) return true;
	if (parseValueOption(argument, "--jobs", "--jobs=", argc, argv, i, raw)) {
		const parsed = fp.string.numbers.parseUnsigned(raw, 10);
		if (parsed.isNull || parsed.get.value == 0) {
			cast(void) fp.io.print(fp.io.Console.error, "doir test: --jobs requires a positive integer\n");
			return false;
		}
		opts.jobs = parsed.get.value;
		return true;
	}
	if (parseValueOption(argument, "--comptime-host", "--comptime-host=", argc, argv, i, raw)) {
		if (!doir.comptime.parseComptimeHost(raw, opts.comptimeHost)) {
			cast(void) fp.io.print(fp.io.Console.error, "doir test: invalid --comptime-host `", raw, "`\n");
			return false;
		}
		return true;
	}
	if (parseValueOption(argument, "--comptime-timeout", "--comptime-timeout=", argc, argv, i, raw)) {
		const parsed = fp.string.numbers.parseFloat(raw);
		if (parsed.isNull || parsed.get.value <= 0) {
			cast(void) fp.io.print(fp.io.Console.error, "doir test: invalid --comptime-timeout `", raw, "`\n");
			return false;
		}
		opts.comptimeTimeout = parsed.get.value;
		return true;
	}
	if (argument == "-D" && i + 1 < argc) return fp.dynarray.pushBack(opts.defines, fp.string.slice(argv[++i]));
	if (fp.string.startsWith(argument, "-D") && argument.length > 2) return fp.dynarray.pushBack(opts.defines, argument[2 .. $]);
	cast(void) fp.io.print(fp.io.Console.error, "doir test: unknown option `", argument, "`\n");
	return false;
}

private bool ensureDoirTestDefine(ref fp.dynarray.DynamicArray!(const(char)[]) defines) {
	foreach (item; fp.dynarray.slice(defines))
		if (fp.string.startsWith(item, "doir_test ") || fp.string.startsWith(item, "doir_test:")) return true;
	return fp.dynarray.pushBack(defines, "doir_test : compiler.bit = 1");
}

private bool isTestFileName(const(char)[] name) {
	return fp.string.endsWith(name, "_test.doir") || fp.string.endsWith(name, "_test.doirp");
}

private bool collectTestFiles(ref const TestCliOptions opts, ref fp.dynarray.DynamicArray!(fp.string.String) out_) {
	if (fp.dynarray.size(opts.inputs) == 0)
		return scanDirectoryForTests(".", out_, 0);
	foreach (ref item; fp.dynarray.slice(opts.inputs)) {
		const path = fp.string.slice(item);
		auto opened = fp.io.directory.openDirectory(path);
		if (opened.error == fp.os.OsError.none) {
			cast(void) fp.io.directory.closeDirectory(opened.directory);
			if (!scanDirectoryForTests(path, out_, 0)) return false;
		} else {
			const cloned = fp.string.clone(path);
			if (cloned.isNull || !fp.dynarray.pushBack(out_, cast(fp.string.String) cloned.get)) return false;
		}
	}
	return true;
}

// bounded: max directory recursion depth 16
private bool scanDirectoryForTests(const(char)[] dir, ref fp.dynarray.DynamicArray!(fp.string.String) out_, size_t depth) {
	if (depth >= 16) return true;
	auto opened = fp.io.directory.openDirectory(dir);
	if (opened.error != fp.os.OsError.none) return true;
	scope(exit) cast(void) fp.io.directory.closeDirectory(opened.directory);
	char[512] nameBuf;
	for (;;) {
		immutable entrySize = fp.io.directory.nextEntry(opened.directory, nameBuf[]);
		if (entrySize <= 0) break;
		const entryName = nameBuf[0 .. cast(size_t) entrySize < nameBuf.length ? cast(size_t) entrySize : nameBuf.length];
		if (entryName.length == 0 || entryName[0] == '.') continue;
		fp.string.String child;
		scope(exit) fp.string.free(child);
		const separator = (dir.length > 0 && dir[$ - 1] == '/') ? "" : "/";
		if (!fp.string.append(child, dir, separator, entryName)) return false;
		const childSlice = fp.string.slice(child);
		auto sub = fp.io.directory.openDirectory(childSlice);
		if (sub.error == fp.os.OsError.none) {
			cast(void) fp.io.directory.closeDirectory(sub.directory);
			if (!scanDirectoryForTests(childSlice, out_, depth + 1)) return false;
		} else if (isTestFileName(entryName)) {
			const cloned = fp.string.clone(childSlice);
			if (cloned.isNull || !fp.dynarray.pushBack(out_, cast(fp.string.String) cloned.get)) return false;
		}
	}
	return true;
}

private void sortPaths(fp.string.String[] paths) {
	foreach (i; 1 .. paths.length) {
		for (size_t j = i; j > 0; --j) {
			if (fp.string.slice(paths[j - 1]) <= fp.string.slice(paths[j])) break;
			fp.string.String saved;
			saved = paths[j - 1];
			paths[j - 1] = paths[j];
			paths[j] = saved;
		}
	}
}


// --- internal: per-file evaluation & build-script execution ------------------

private void printComptimeSummary(ref const ComptimeSummary summary, ReportFormat reportFormat) {
	if (reportFormat == ReportFormat.tap) {
		cast(void) fp.io.print("TAP version 13\n1..", summary.passed + summary.failed, '\n');
		foreach (i; 0 .. summary.passed) cast(void) fp.io.print("ok ", i + 1, " - comptime_test\n");
		foreach (i; 0 .. summary.failed) cast(void) fp.io.print("not ok ", summary.passed + i + 1, " - comptime_test\n");
	} else if (reportFormat == ReportFormat.json) {
		cast(void) fp.io.print("{\"stage\":\"comptime\",\"passed\":", summary.passed, ",\"failed\":", summary.failed, ",\"skipped\":", summary.skipped, "}\n");
	} else {
		cast(void) fp.io.print("comptime: ", summary.passed, " passed, ", summary.failed, " failed, ", summary.skipped, " skipped\n");
	}
}

private void reportBuildDiagnostics(ref doir.build.Build build) {
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (build.activeEngine !is null) {
		foreach (file; fp.dynarray.slice(build.committedFiles))
			cast(void) doir.source.reportSyntaxErrors(*build.activeEngine, file, manager);
	}
	cast(void) doir.build.report(build, manager);
	if (fp.dynarray.size(manager.diagnostics) > 0)
		cast(void) diagnose.printAll(manager, fp.io.Console.error);
}

private bool evaluateTestSourceFile(const(char)[] path, ref const TestCliOptions opts, const doir.build.Prelude prelude, ref bool hasRuntimeTests, ref ComptimeSummary comptimeSummary) {
	const readOpt = fp.io.readFile(path);
	if (readOpt.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: cannot read `", path, "`\n");
		return false;
	}
	auto text = cast(fp.string.String) readOpt.get;
	scope(exit) fp.string.free(text);
	const textSlice = fp.string.slice(text);

	if (fp.string.contains(textSlice, "compiler.build."))
		return runBuildScriptTests(path, textSlice, opts, prelude);

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, path, textSlice, doir.build.Role.library, fp.dynarray.slice(opts.defines))) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory opening `", path, "`\n");
		return false;
	}
	build.comptime.timeout = opts.comptimeTimeout > 0.0 ? opts.comptimeTimeout : 30.0;
	build.comptime.host = opts.comptimeHost;
	build.runUnitTests = false;
	if (opts.verifyPasses) build.semantics.evaluation.verifyPasses = true;

	immutable outcome = doir.build.evaluate(build);
	bool ok = outcome == doir.build.Outcome.built || outcome == doir.build.Outcome.pending;
	if (ok) build.semantics.evaluation.pendingAt = ecrs.registry.invalidEntity;
	if (ok && !opts.runtimeOnly) {
		ComptimeSummary fileSummary;
		if (!runComptimeTests(build, build.subject, opts.filter, opts.tag, &fileSummary)) {
			ok = false;
		} else {
			comptimeSummary.passed += fileSummary.passed;
			comptimeSummary.failed += fileSummary.failed;
			comptimeSummary.skipped += fileSummary.skipped;
			if (fileSummary.failed > 0) ok = false;
			cast(void) doir.build.gatherDiagnostics(build);
		}
	}
	reportBuildDiagnostics(build);
	if (!ok) return false;

	fp.dynarray.DynamicArray!DiscoveredTest discovered;
	scope(exit) freeTests(discovered);
	if (!discoverUnitTests(build.semantics.evaluation, build.subject, discovered)) return false;
	foreach (ref item; fp.dynarray.slice(discovered)) {
		if (!matchesFilter(item, opts.filter, opts.tag)) continue;
		if (isRuntimeEligible(item)) hasRuntimeTests = true;
	}
	return true;
}

private bool runBuildScriptTests(const(char)[] path, const(char)[] text, ref const TestCliOptions opts, const doir.build.Prelude prelude) {
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, path, text, doir.build.Role.program, fp.dynarray.slice(opts.defines))) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory opening build script `", path, "`\n");
		return false;
	}
	build.comptime.timeout = opts.comptimeTimeout > 0.0 ? opts.comptimeTimeout : 30.0;
	build.comptime.host = opts.comptimeHost;
	build.runUnitTests = !opts.runtimeOnly;
	build.testNameFilter = opts.filter;
	build.testTagFilter = opts.tag;
	if (opts.verifyPasses) build.semantics.evaluation.verifyPasses = true;

	immutable outcome = doir.build.evaluate(build);
	reportBuildDiagnostics(build);
	if (outcome != doir.build.Outcome.built) return false;
	if (opts.comptimeOnly) return true;

	const artifacts = doir.build.artifactsOf(build);
	if (artifacts.length == 0) return true;
	return executeBuiltArtifacts(build, artifacts, opts);
}


// --- internal: synthesized runtime runner build & execution ------------------

private bool appendEscapedString(ref fp.string.String out_, const(char)[] text) {
	foreach (character; text) {
		if (character == '\\' || character == '"') {
			if (!fp.string.append(out_, '\\', character)) return false;
		} else if (character == '\n') {
			if (!fp.string.append(out_, "\\n")) return false;
		} else {
			if (!fp.string.append(out_, character)) return false;
		}
	}
	return true;
}

private bool resolveAbsolutePath(const(char)[] path, ref fp.string.String out_) {
	if (path.length > 0 && (path[0] == '/' || path[0] == '\\')) {
		const norm = doir.core.imports.normalizePath("", path);
		if (norm.isNull) return false;
		out_ = cast(fp.string.String) norm.get;
		return true;
	}
	char[1024] cwdBuf;
	immutable cwdLen = fp.io.directory.currentDirectory(cwdBuf[]);
	if (cwdLen <= 0 || cast(size_t) cwdLen >= cwdBuf.length) {
		const cloned = fp.string.clone(path);
		if (cloned.isNull) return false;
		out_ = cast(fp.string.String) cloned.get;
		return true;
	}
	fp.string.String baseFile;
	scope(exit) fp.string.free(baseFile);
	if (!fp.string.append(baseFile, cwdBuf[0 .. cast(size_t) cwdLen], "/_")) return false;
	const norm = doir.core.imports.normalizePath(fp.string.slice(baseFile), path);
	if (norm.isNull) return false;
	out_ = cast(fp.string.String) norm.get;
	return true;
}

private bool appendImportLine(ref fp.string.String out_, const(char)[] variableName, const(char)[] rawPath) {
	fp.string.String absPath;
	scope(exit) fp.string.free(absPath);
	if (!resolveAbsolutePath(rawPath, absPath)) return false;
	return fp.string.append(out_, variableName, " : std.c_string = \"")
		&& appendEscapedString(out_, fp.string.slice(absPath))
		&& fp.string.append(out_, "\"\n_ : std.pointer_sized = std.import(", variableName, ")\n");
}

private bool appendHarnessImports(const(fp.string.String)[] testFiles, const doir.build.Prelude prelude, bool isPosixX64, ref fp.string.String out_) {
	fp.string.String rawTesting;
	scope(exit) fp.string.free(rawTesting);
	if (!fp.string.append(rawTesting, prelude.directory, "std/testing.doir")
		|| !appendImportLine(out_, "__doir_t_path", fp.string.slice(rawTesting))) return false;
	if (isPosixX64) {
		fp.string.String rawPosix;
		scope(exit) fp.string.free(rawPosix);
		if (!fp.string.append(rawPosix, prelude.directory, "std/testing.posix.doir")
			|| !appendImportLine(out_, "__doir_tp_path", fp.string.slice(rawPosix))) return false;
	}
	foreach (index, ref filePath; testFiles) {
		fp.string.String varName;
		scope(exit) fp.string.free(varName);
		if (!fp.string.append(varName, "__doir_u_", index)
			|| !appendImportLine(out_, fp.string.slice(varName), fp.string.slice(filePath))) return false;
	}
	return true;
}

private bool buildHarnessSource(const(fp.string.String)[] testFiles, ref const TestCliOptions opts, const doir.build.Prelude prelude, ref fp.string.String out_) {
	immutable isPosixX64 = opts.target == "x86_linux";
	if (!fp.string.append(out_, "_ : compiler.level = compiler.levels.set_host(targets.", opts.target, ")\n")) return false;
	if (!appendHarnessImports(testFiles, prelude, isPosixX64, out_)) return false;
	const entryBody = isPosixX64
		? "\t__tr_ct : testing.trap_runner_ptr = std.functions.address(testing_posix.run_isolated)\n"
			~ "\t__tr_rt : testing.trap_runner_ptr = std.comptime_to_runtime(__tr_ct)\n"
			~ "\t__failed : std.numbers.u64 = testing.run_discovered_tests_with_trap(__tr_rt)\n"
			~ "\t_ : _ = std.return(__failed)\n}\n"
		: "\t__failed : std.numbers.u64 = testing.run_discovered_tests()\n"
			~ "\t_ : _ = std.return(__failed)\n}\n";
	if (!fp.string.append(out_, "__doir_test_entry_t : type = () -> std.numbers.u64\n"
		~ "_ : type = std.types.never_comptime(__doir_test_entry_t)\n"
		~ "__doir_test_entry : __doir_test_entry_t = {\n", entryBody)) return false;
	if (!fp.string.append(out_, "__doir_flt : compiler.byte_pointer = \"") || !appendEscapedString(out_, opts.filter)) return false;
	if (!fp.string.append(out_, "\"\n__doir_tag : compiler.byte_pointer = \"") || !appendEscapedString(out_, opts.tag)) return false;
	return fp.string.append(out_, "\"\n__doir_entry_e : compiler.entity = compiler.entity_of(__doir_test_entry)\n"
		~ "_ : void = testing.synthesize_runner_filtered(__doir_entry_e, __doir_flt, __doir_tag)\n"
		~ "__doir_failed : std.numbers.u64 = __doir_test_entry()\n"
		~ "__doir_z64 : std.numbers.u64 = 0\n"
		~ "__doir_z64_rt : std.numbers.u64 = std.comptime_to_runtime(__doir_z64)\n"
		~ "__doir_bad : std.u1 = std.integer.is_not_equal(__doir_failed, __doir_z64_rt)\n"
		~ "__doir_c0 : std.numbers.u8 = 0\n__doir_c1 : std.numbers.u8 = 1\n"
		~ "__doir_r0 : std.numbers.u8 = std.comptime_to_runtime(__doir_c0)\n"
		~ "__doir_r1 : std.numbers.u8 = std.comptime_to_runtime(__doir_c1)\n"
		~ "__doir_b1 : block = { _ : _ = std.block_result(__doir_r1) ; }\n"
		~ "__doir_b0 : block = { _ : _ = std.block_result(__doir_r0) ; }\n"
		~ "__doir_code : std.numbers.u8 = std.if(__doir_bad, __doir_b1, __doir_b0)\n"
		~ "_ : void = std.os.process.exit(__doir_code)\n");
}

private bool buildAndRunRuntimeSuite(const(fp.string.String)[] testFiles, ref const TestCliOptions opts, const doir.build.Prelude prelude) {
	if (opts.target != "x86_linux" && opts.target != "mizu" && opts.target != "c11") {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: unsupported --target `", opts.target, "` (expected x86_linux, mizu, or c11)\n");
		return false;
	}
	fp.string.String harness;
	scope(exit) fp.string.free(harness);
	if (!buildHarnessSource(testFiles, opts, prelude, harness)) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory building test harness\n");
		return false;
	}

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, "__doir_test_runner.doir", fp.string.slice(harness), doir.build.Role.program, fp.dynarray.slice(opts.defines))) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: out of memory opening runtime runner build\n");
		return false;
	}
	build.comptime.timeout = opts.comptimeTimeout > 0.0 ? opts.comptimeTimeout : 30.0;
	build.comptime.host = opts.comptimeHost;
	build.runUnitTests = false;
	if (opts.verifyPasses) build.semantics.evaluation.verifyPasses = true;

	immutable outcome = doir.build.evaluate(build);
	reportBuildDiagnostics(build);
	if (outcome != doir.build.Outcome.built) return false;

	const artifacts = doir.build.artifactsOf(build);
	if (artifacts.length == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: runtime runner produced no output artifact\n");
		return false;
	}
	return executeBuiltArtifacts(build, artifacts, opts);
}


// --- internal: executing built artifacts outside comptime (`H-Det`) ----------

private bool executeBuiltArtifacts(ref const doir.build.Build build, const(doir.core.emission.Artifact)[] artifacts, ref const TestCliOptions opts) {
	bool allOk = true;
	foreach (ref artifact; artifacts) {
		const bytes = doir.core.emission.contents(build.emission.sections[artifact.section]);
		if (doir.mizu_runner.isPortableMizuBytes(bytes)) {
			allOk &= executeMizuRunner(bytes, opts);
		} else if (fp.string.endsWith(artifact.path, ".c")) {
			allOk &= executeC11Runner(bytes, opts);
		} else if (isElfExecutableBytes(bytes)) {
			allOk &= executeNativeBinary(bytes, opts);
		}
	}
	return allOk;
}

private bool isElfExecutableBytes(const(ubyte)[] bytes) {
	return bytes.length >= 20 && bytes[0] == 0x7F && bytes[1] == 'E' && bytes[2] == 'L' && bytes[3] == 'F'
		&& (bytes[16] == 2 || bytes[16] == 3);
}

private bool executeMizuRunner(const(ubyte)[] bytes, ref const TestCliOptions opts) {
	const ran = doir.mizu_runner.runPortableBytes(bytes);
	immutable ok = ran.ok && ran.returnValue == 0;
	if (opts.format == ReportFormat.tap) {
		cast(void) fp.io.print("TAP version 13\n1..1\n", ok ? "ok 1 - mizu_suite\n" : "not ok 1 - mizu_suite\n");
	} else if (opts.format == ReportFormat.json) {
		cast(void) fp.io.print("{\"target\":\"mizu\",\"status\":\"", ok ? "passed" : "failed", "\",\"passed\":", ok ? 1 : 0, ",\"failed\":", ok ? 0 : 1, "}\n");
	} else if (ok) {
		cast(void) fp.io.print("ok mizu_suite\nsummary: 1 passed, 0 failed, 0 skipped\n");
	} else {
		cast(void) fp.io.print(fp.io.Console.error, "FAIL mizu_suite: ", ran.ok ? "one or more tests failed" : ran.errorMessage, "\n");
	}
	return ok;
}

private bool makeScratchDir(ref fp.string.String out_) {
	static ulong counter = 0;
	++counter;
	if (!fp.string.append(out_, "/tmp/doir_test_", fp.os.processId(), "_", counter)) return false;
	return fp.io.directory.createDirectory(fp.string.slice(out_)) == fp.os.OsError.none;
}

private void removeFileAndDir(const(char)[] fileA, const(char)[] fileB, const(char)[] dir) {
	if (fileA.length > 0) cast(void) fp.io.file.removeFile(fileA);
	if (fileB.length > 0) cast(void) fp.io.file.removeFile(fileB);
	if (dir.length > 0) cast(void) fp.io.directory.removeDirectory(dir);
}

private bool appendRunnerFlags(ref const TestCliOptions opts, ref fp.dynarray.DynamicArray!(fp.string.String) commandArguments) {
	if (opts.filter.length > 0) {
		fp.string.String flagText;
		if (!fp.string.append(flagText, "--filter=", opts.filter) || !fp.dynarray.pushBack(commandArguments, flagText)) { fp.string.free(flagText); return false; }
	}
	if (opts.tag.length > 0) {
		fp.string.String flagText;
		if (!fp.string.append(flagText, "--tag=", opts.tag) || !fp.dynarray.pushBack(commandArguments, flagText)) { fp.string.free(flagText); return false; }
	}
	if (opts.jobs > 1) {
		fp.string.String flagText;
		if (!fp.string.append(flagText, "--jobs=", opts.jobs) || !fp.dynarray.pushBack(commandArguments, flagText)) { fp.string.free(flagText); return false; }
	}
	if (opts.format == ReportFormat.tap) {
		const flagText = fp.string.clone("--tap");
		if (flagText.isNull || !fp.dynarray.pushBack(commandArguments, cast(fp.string.String) flagText.get)) return false;
	} else if (opts.format == ReportFormat.json) {
		const flagText = fp.string.clone("--json");
		if (flagText.isNull || !fp.dynarray.pushBack(commandArguments, cast(fp.string.String) flagText.get)) return false;
	}
	return true;
}

private bool executeNativeBinary(const(ubyte)[] bytes, ref const TestCliOptions opts) {
	fp.string.String dir;
	scope(exit) fp.string.free(dir);
	if (!makeScratchDir(dir)) return false;
	fp.string.String binPath;
	scope(exit) fp.string.free(binPath);
	if (!fp.string.append(binPath, fp.string.slice(dir), "/runner")) return false;
	const binSlice = fp.string.slice(binPath);
	scope(exit) removeFileAndDir(binSlice, null, fp.string.slice(dir));
	if (!doir.module_cache.writeFileAtomic(binSlice, bytes)) return false;
	cast(void) fp.io.file.setFilePermissions(binSlice, 0x1ED);
	fp.dynarray.DynamicArray!(fp.string.String) extra;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(extra)) fp.string.free(item);
		fp.dynarray.free(extra);
	}
	if (!appendRunnerFlags(opts, extra)) return false;
	fp.dynarray.DynamicArray!(const(char)[]) argv;
	scope(exit) fp.dynarray.free(argv);
	if (!fp.dynarray.pushBack(argv, binSlice)) return false;
	foreach (ref item; fp.dynarray.slice(extra))
		if (!fp.dynarray.pushBack(argv, fp.string.slice(item))) return false;
	return fp.os.runProcess(fp.dynarray.slice(argv)) == 0;
}

private bool executeC11Runner(const(ubyte)[] bytes, ref const TestCliOptions opts) {
	fp.string.String dir;
	scope(exit) fp.string.free(dir);
	if (!makeScratchDir(dir)) return false;
	fp.string.String cPath;
	scope(exit) fp.string.free(cPath);
	fp.string.String binPath;
	scope(exit) fp.string.free(binPath);
	if (!fp.string.append(cPath, fp.string.slice(dir), "/runner.c")
		|| !fp.string.append(binPath, fp.string.slice(dir), "/runner")) return false;
	const cSlice = fp.string.slice(cPath);
	const binSlice = fp.string.slice(binPath);
	scope(exit) removeFileAndDir(cSlice, binSlice, fp.string.slice(dir));
	if (!doir.module_cache.writeFileAtomic(cSlice, bytes)) return false;

	static immutable string[3] compilers = ["cc", "gcc", "clang"];
	int ccExit = 127;
	foreach (compiler; compilers) {
		const(char)[][12] ccArgv = [compiler, "-std=c11", "-O2", "-Wall", "-Wextra", "-Wno-unused-parameter", "-Wno-uninitialized", cSlice, "-o", binSlice, "-lm", "-lpthread"];
		ccExit = fp.os.runProcess(ccArgv[]);
		if (ccExit != 127) break;
	}
	if (ccExit != 0) {
		cast(void) fp.io.print(fp.io.Console.error, "doir test: ISO C11 compilation of test runner failed (exit ", ccExit, ")\n");
		return false;
	}

	fp.dynarray.DynamicArray!(fp.string.String) extra;
	scope(exit) {
		foreach (ref item; fp.dynarray.slice(extra)) fp.string.free(item);
		fp.dynarray.free(extra);
	}
	if (!appendRunnerFlags(opts, extra)) return false;
	fp.dynarray.DynamicArray!(const(char)[]) argv;
	scope(exit) fp.dynarray.free(argv);
	if (!fp.dynarray.pushBack(argv, binSlice)) return false;
	foreach (ref item; fp.dynarray.slice(extra))
		if (!fp.dynarray.pushBack(argv, fp.string.slice(item))) return false;
	return fp.os.runProcess(fp.dynarray.slice(argv)) == 0;
}


// --- unit tests --------------------------------------------------------------

@system unittest { // discovers unit_test entities, runs comptime tests without aborting on failure, honors expect_trap, and memoizes RunComptimeTest
	enum sourceText = "%8_a : compiler.pointer_sized = 8\n"
		~ "%64_a : compiler.pointer_sized = 64\n"
		~ "tag_b : type = compiler.base_type(%8_a, %8_a)\n"
		~ "unit_test : type = {}\n"
		~ "test_stage : type = compiler.base_type(%64_a, %64_a)\n"
		~ "test_expect_trap : type = compiler.base_type(%64_a, %64_a)\n"
		~ "test_tags : type = compiler.pointer(tag_b)\n"
		~ "e_ut : compiler.entity = compiler.entity_of(unit_test)\n"
		~ "id_ut : compiler.pointer_sized = compiler.attributes.id_of_type(e_ut)\n"
		~ "e_st : compiler.entity = compiler.entity_of(test_stage)\n"
		~ "id_st : compiler.pointer_sized = compiler.attributes.id_of_type(e_st)\n"
		~ "e_tr : compiler.entity = compiler.entity_of(test_expect_trap)\n"
		~ "id_tr : compiler.pointer_sized = compiler.attributes.id_of_type(e_tr)\n"
		~ "e_tg : compiler.entity = compiler.entity_of(test_tags)\n"
		~ "id_tg : compiler.pointer_sized = compiler.attributes.id_of_type(e_tg)\n"
		~ "t_pass : () -> void = {\n"
		~ "\tc1 : std.u1 = std.true\n"
		~ "\tm : std.c_string = \"ok\"\n"
		~ "\t_ : void = std.diagnostics.assert(c1, m)\n"
		~ "\t_ : _ = std.return(std.nothing)\n"
		~ "}\n"
		~ "e_pass : compiler.entity = compiler.entity_of(t_pass)\n"
		~ "_ : compiler.entity = compiler.attributes.mark(e_pass, id_ut)\n"
		~ "stage_ct : compiler.pointer_sized = 1\n"
		~ "_ : compiler.pointer_sized = compiler.attributes.set(e_pass, id_st, stage_ct)\n"
		~ "tags_fast : compiler.byte_pointer = \"fast,math\"\n"
		~ "_ : compiler.byte_pointer = compiler.attributes.set(e_pass, id_tg, tags_fast)\n"
		~ "t_fail_one : () -> void = {\n"
		~ "\tc0 : std.u1 = std.false\n"
		~ "\tm : std.c_string = \"first failure\"\n"
		~ "\t_ : void = std.diagnostics.assert(c0, m)\n"
		~ "\t_ : _ = std.return(std.nothing)\n"
		~ "}\n"
		~ "e_fail_one : compiler.entity = compiler.entity_of(t_fail_one)\n"
		~ "_ : compiler.entity = compiler.attributes.mark(e_fail_one, id_ut)\n"
		~ "t_fail_two : () -> void = {\n"
		~ "\tc0 : std.u1 = std.false\n"
		~ "\tm : std.c_string = \"second failure\"\n"
		~ "\t_ : void = std.diagnostics.assert(c0, m)\n"
		~ "\t_ : _ = std.return(std.nothing)\n"
		~ "}\n"
		~ "e_fail_two : compiler.entity = compiler.entity_of(t_fail_two)\n"
		~ "_ : compiler.entity = compiler.attributes.mark(e_fail_two, id_ut)\n"
		~ "t_trap : () -> void = {\n"
		~ "\tc0 : std.u1 = std.false\n"
		~ "\tm : std.c_string = \"expected trap\"\n"
		~ "\t_ : void = std.diagnostics.assert(c0, m)\n"
		~ "\t_ : _ = std.return(std.nothing)\n"
		~ "}\n"
		~ "e_trap : compiler.entity = compiler.entity_of(t_trap)\n"
		~ "_ : compiler.entity = compiler.attributes.mark(e_trap, id_ut)\n"
		~ "one_ps : compiler.pointer_sized = 1\n"
		~ "_ : compiler.pointer_sized = compiler.attributes.set(e_trap, id_tr, one_ps)\n";

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	assert(doir.build.open(build, doir.build.Prelude.init, "sample_test.doir", sourceText, doir.build.Role.library), "opens test build");
	immutable outcome = doir.build.evaluate(build);
	assert(outcome != doir.build.Outcome.failed, "test definitions evaluate without errors");
	assert(outcome != doir.build.Outcome.refused, "test definitions are not refused");

	fp.dynarray.DynamicArray!DiscoveredTest found;
	scope(exit) freeTests(found);
	assert(discoverUnitTests(build.semantics.evaluation, build.subject, found), "discovers unit tests");
	assert(fp.dynarray.size(found) == 4, "found all 4 unit_test functions");
	assert(found[0].stage == 1, "test_stage resolved through MadeFor");
	assert(fp.string.slice(found[0].tags) == "fast,math", "test_tags resolved through MadeFor");
	assert(matchesFilter(found[0], null, "fast"), "tag filter matches first comma-separated tag");
	assert(matchesFilter(found[0], null, "math"), "tag filter matches second comma-separated tag");
	assert(!matchesFilter(found[0], null, "slow"), "tag filter rejects unmatched tag");
	assert(found[3].expectTrap, "test_expect_trap resolved through MadeFor");

	ComptimeSummary summary;
	immutable beforeRuns = comptimeTestQueryRuns;
	assert(runComptimeTests(build, build.subject, null, null, &summary), "runs all comptime tests");
	assert(summary.passed == 2, "t_pass and t_trap passed");
	assert(summary.failed == 2, "both t_fail_one and t_fail_two ran and failed without aborting each other");
	assert(comptimeTestQueryRuns - beforeRuns == 4, "executed 4 RunComptimeTest queries");

	// Re-running without edits hits the query memo cache with zero re-executions.
	ComptimeSummary cachedSummary;
	immutable beforeCached = comptimeTestQueryRuns;
	assert(runComptimeTests(build, build.subject, null, null, &cachedSummary), "cached rerun succeeds");
	assert(cachedSummary.passed == 2, "cached summary preserves pass count");
	assert(cachedSummary.failed == 2, "cached summary preserves fail count");
	assert(comptimeTestQueryRuns == beforeCached, "unchanged comptime tests hit ecrs.query memo cache");
}
