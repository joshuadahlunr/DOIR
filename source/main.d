/// The `doir` executable: a mode, then files.
/// Each file is committed into the store (`doir.source`) and checked, then built as a program of its own (`doir.build`), and its diagnostics are printed through libdiagnose.
/// What a build needs configured belongs in its DOIR source, its backends file or the script that explains how to compile, not on the command line; the one input from outside is a declaration given with `-D`, which every level sees, such as a platform flag the backends file reads.
///
///     doir [-D"declaration"]... [--module-root dir] [--comptime-timeout seconds] file.doir...
///                                   check and build each file, writing the files the builds ask for, relative to the working directory, only if every build succeeds (`O-Artifact`); exit 1 if any file has an error
///     doir check [-D"declaration"]... [--module-root dir] [--comptime-timeout seconds] file.doir...
///                                   check and evaluate each file as a build would, running discovered comptime `unit_test`s, writing nothing
///     doir test [options] [files_or_dirs...]
///                                   run comptime and synthesized runtime `unit_test` suites (`--filter`, `--tag`, `--target`, `--tap`, `--json`, `--jobs`)
///     doir --humanize [--interface-only] [-o out.doir] file.bin.doir
///                                   convert a `.bin.doir` module back into human-readable formatted `.doir` source
///     doir --debug-print [-D"declaration"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...
///                                   evaluate each file without writing artifacts and print its IR with ECRS debugging annotations (`doir.printer.printDebug`)
///     doir --emit-ir [symbol] [-D"declaration"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...
///                                   evaluate and lower each file without writing artifacts and print readable post-comptime, post-specialization, post-lowering IR (optionally filtered to `symbol`)
///     doir lsp [--module-root dir]  serve the Language Server Protocol on stdin and stdout (`doir.lsp.server`)
///
/// A `-D` declaration is one line of DOIR, `-D"platform_linux : compiler.pointer_sized = 1"` or `-D "..."`, appended to the builtin block (`doir.core.paste.appendText`), so it names only what that declares.
/// `--comptime-timeout` gives the seconds, such as `2.5`, one comptime evaluation may run on Mizu before it is stopped (`IL-Steps`, `doir.comptime`), in place of the limit guessed from each program's size.
///
/// The test tools use modes the usage text leaves out:
///
///     doir --corpus [--build] [-g grammar] file.doir... [-p program.doir...]
///                                   check each file, printing `path: ok` or `path: FAIL` and its diagnostics, as `tests/doir_check.py` does (`tests/conformance.py --checker`); after `--build`, build each file that passes too, writing nothing, and print `path: pending` for one the compiler cannot decide yet
///     doir --corpus --build --tags
///                                   print the rule tags a build decides in full, one per line
///     doir --syntax file.doir... print each file's first syntax error, as `tests/parse_diff.py` compares with `doir.peg`
///     doir --print file.doir...  parse, report, and print each file's program back as DOIR source (`doir.printer`)
///     doir --bench file.doir [n] time n one-line edits to the file (200 by default), committed whole and as edits, and the checks before and after them (`roadmap.md` Phases 2-3)
module main;

static import bc.threadpool;
static import diagnose;
static import doir.bench;
static import doir.build;
static import doir.comptime;
static import doir.core.emission;
static import doir.core.strings;
static import doir.lsp.server;
static import doir.mizu_runner;
static import doir.module_cache;
static import doir.modules;
static import doir.parser;
static import doir.printer;
static import doir.query;
static import doir.source;
static import doir.testing;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.schedules;
static import fp.dynarray;
static import fp.io;
static import fp.os;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import std.typecons;

@nogc nothrow:

// Prints `path: ok` or `path: line L:C: message` for the first syntax error, as `tests/parse_diff.py` reads.
private bool syntaxOnly(const(char)* path) {
	const read = fp.io.readFile(fp.string.slice(path));
	if (read.isNull) return false;
	auto text = read.get;
	scope(exit) fp.string.free(text);
	auto source = fp.string.slice(text);
	doir.parser.ParsedSyntax syntax;
	scope(exit) doir.parser.free(syntax);
	if (!doir.parser.skim(source, syntax)) return false;
	foreach (ref error; fp.dynarray.slice(syntax.errors)) {
		if (!error.syntaxOrNesting) continue;
		immutable at = diagnose.lineColumn(source, error.at);
		return !fp.io.print(path, ": line ", at.line, ':', at.column, ": ", fp.string.slice(error.message), '\n').isNull;
	}
	return !fp.io.print(path, ": ok\n").isNull;
}

// Checks one file, as library or program, in its own store, printing its report as `tests/doir_check.py` does.
// False if it fails or cannot be read.
private bool checkFile(const(char)* path, bool program, doir.build.Prelude prelude, doir.comptime.ComptimeHost comptimeHost) {
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.diagnostics = &manager;
	engine.edgesMissing = true; // nothing is edited, so no change needs pushing
	engine.trackDependencies = false;
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;
	const read = fp.io.readFile(fp.string.slice(path));
	if (read.isNull) {
		cast(void) fp.io.print(path, ": FAIL\n  cannot read the file; check that the path names a readable file\n"); // failing either way
		return false;
	}
	auto text = read.get;
	scope(exit) fp.string.free(text);
	immutable file = doir.source.addFile(engine, strings, fp.string.slice(path));
	if (file == ecrs.registry.invalidEntity || !ecrs.schedules.sequential(engine, doir.source.committing(strings, file, fp.string.slice(text)))) {
		cast(void) fp.io.print(path, ": FAIL\n  out of memory checking the file\n"); // failing either way
		return false;
	}
	immutable count = fp.dynarray.size(manager.diagnostics);
	if (count == 0) return checkBuild(engine, strings, file, path, program ? doir.build.Role.program : roleOf(fp.string.slice(path), fp.string.slice(text)), prelude, comptimeHost);
	bool printed = !fp.io.print(path, count ? ": FAIL\n" : ": ok\n").isNull;
	foreach (ref diagnostic; fp.dynarray.slice(manager.diagnostics)) {
		auto hint = fp.dynarray.size(diagnostic.annotations) ? fp.string.slice(diagnostic.annotations[0].message) : fp.string.slice(diagnostic.note);
		printed &= !fp.io.print("  ", diagnostic.message, " at line ", diagnostic.location.lineColumn.start.line, "; ", hint, '\n').isNull;
	}
	return printed && count == 0;
}

// Prints `  message at line L; hint`, the line left out when `where` is null and its file named when it is not `checked`.
private bool printLine(const(char)[] indent, const(char)[] message, std.typecons.Nullable!(diagnose.Location) where, const(char)[] hint, const(char)[] checked = null) {
	bool printed = !fp.io.print(indent, message).isNull;
	if (!where.isNull && checked !is null && where.get.lineColumn.file != checked) printed &= !fp.io.print(" at ", where.get.lineColumn.file, " line ", where.get.lineColumn.start.line).isNull;
	else if (!where.isNull) printed &= !fp.io.print(" at line ", where.get.lineColumn.start.line).isNull;
	if (hint.length) printed &= !fp.io.print("; ", hint).isNull;
	return printed && !fp.io.print('\n').isNull;
}

// A non-program file's role: backends if its case name says so or it lowers a level onto builtin, else a library.
private doir.build.Role roleOf(const(char)[] path, const(char)[] text) {
	size_t start = path.length;
	while (start > 0 && path[start - 1] != '/' && path[start - 1] != '\\') --start;
	const name = path[start .. $];
	size_t dot = 0;
	while (dot < name.length && name[dot] != '.') ++dot;
	if (fp.string.startsWith(name[dot == name.length ? dot : dot + 1 .. $], "backends")) return doir.build.Role.backends;
	return fp.string.contains(text, ", compiler.levels.builtin,") ? doir.build.Role.backends : doir.build.Role.library;
}

// Builds committed `file` in `engine` without writing artifacts, printing `ok`, `FAIL`, or `pending`; false on failure.
private bool checkBuild(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId file, const(char)* path, doir.build.Role role, doir.build.Prelude prelude, doir.comptime.ComptimeHost comptimeHost) {
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.openCommitted(build, engine, strings, prelude, file, role)) {
		cast(void) fp.io.print(path, ": FAIL\n  out of memory building the file\n"); // failing either way
		return false;
	}
	build.comptime.host = comptimeHost;
	build.semantics.evaluation.verifyPasses = true;
	build.semantics.evaluation.requireEntryTerminator = role == doir.build.Role.program;
	final switch (doir.build.evaluate(build)) {
		case doir.build.Outcome.built: return !fp.io.print(path, ": ok\n").isNull;
		case doir.build.Outcome.pending:
			cast(void) fp.io.print(path, ": pending\n"); // best effort
			cast(void) printLine("  ", build.semantics.evaluation.pendingReason, doir.build.locate(build, build.semantics.evaluation.pendingAt), doir.build.pendingHint); // best effort
			return true;
		case doir.build.Outcome.refused:
			cast(void) fp.io.print(path, ": FAIL\n  out of memory building the file\n"); // failing either way
			return false;
		case doir.build.Outcome.failed: break;
	}
	cast(void) fp.io.print(path, ": FAIL\n"); // failing either way
	foreach (ref diagnostic; fp.dynarray.slice(build.semantics.evaluation.diagnostics)) {
		cast(void) printLine("  ", fp.string.slice(diagnostic.message), doir.build.locate(build, diagnostic.subject), fp.string.slice(diagnostic.hint), fp.string.slice(path)); // best effort
		foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations)) cast(void) printLine("    ", fp.string.slice(annotation.message), doir.build.locate(build, annotation.target), null, fp.string.slice(path)); // best effort
	}
	return false;
}

// `--corpus`: checks each file, a program after `-p` (L-Entry), building it semantically; `--tags` lists the rules builds decide.
private int checkFiles(int argc, char** argv, doir.build.Prelude prelude) {
	doir.comptime.ComptimeHost comptimeHost = doir.comptime.ComptimeHost.auto_;
	const(char)[] explicitCache = null;
	bool noCache = false;
	for (int i = 2; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (fp.string.startsWith(argument, "--comptime-host=")) {
			if (!doir.comptime.parseComptimeHost(argument[16 .. $], comptimeHost)) return 1;
		} else if (argument == "--comptime-host" && i + 1 < argc) {
			if (!doir.comptime.parseComptimeHost(fp.string.slice(argv[++i]), comptimeHost)) return 1;
		} else if (argument == "--no-cache") {
			noCache = true;
		} else if (fp.string.startsWith(argument, "--module-root=")) {
			explicitCache = argument["--module-root=".length .. $];
		} else if (argument == "--module-root" && i + 1 < argc) {
			explicitCache = fp.string.slice(argv[++i]);
		}
	}
	for (int i = 2; i < argc; ++i) {
		if (fp.string.slice(argv[i]) != "--tags") continue;
		foreach (tag; doir.build.decidedTags) cast(void) fp.io.print(tag, '\n'); // best effort
		return 0;
	}
	fp.string.String defaultCache;
	scope(exit) fp.string.free(defaultCache);
	prelude.moduleRoot = resolveModuleRoot(explicitCache, noCache, defaultCache);
	bool program = false, passed = true;
	for (int i = 2; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (argument == "-g" || argument == "--comptime-host" || argument == "--module-root") ++i;
		else if (argument == "-p") program = true;
		else if (argument != "--build" && argument != "--no-cache" && !fp.string.startsWith(argument, "--comptime-host=") && !fp.string.startsWith(argument, "--module-root="))
			passed &= checkFile(argv[i], program, prelude, comptimeHost);
	}
	return passed ? 0 : 1;
}

// `doir --bench file.doir [rounds]`: runs `doir.bench.bench`, 200 rounds unless told otherwise. 1 if the arguments are wrong.
private int benchFile(int argc, char** argv) {
	if (argc != 3 && argc != 4) return 1;
	ulong rounds = 200;
	if (argc == 4) {
		const parsed = fp.string.numbers.parseUnsigned(fp.string.slice(argv[3]), 10);
		rounds = parsed.isNull ? 0 : parsed.get.value;
	}
	if (rounds == 0 || rounds > uint.max) {
		cast(void) fp.io.print(fp.io.Console.error, "doir: --bench takes a positive whole number of rounds, as in `doir --bench file.doir 200`\n"); // failing either way
		return 1;
	}
	return doir.bench.bench(argv[2], cast(size_t) rounds);
}

// Reports to `manager` that the file at `path` cannot be read.
// False if that report was refused.
private bool reportUnreadable(ref diagnose.Manager manager, const(char)* path) {
	diagnose.Diagnostic diagnostic;
	diagnostic.kind = diagnose.Kind.error;
	diagnostic.message = fp.string.joined("cannot read ", path).get(fp.string.String.init);
	diagnostic.note = fp.string.clone("check that the path names a readable file, not a directory").get(fp.string.String.init);
	if (!diagnostic.message.isNull && !diagnostic.note.isNull && diagnose.push(manager, diagnostic) !is null) return true;
	diagnose.free(diagnostic);
	return false;
}

private bool printFiles(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const(ecrs.registry.EntityId)[] files) {
	foreach (file; files) {
		const printed = doir.printer.print(*engine.store, strings, doir.source.rootOf(engine, file));
		if (printed.isNull) {
			cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory printing\n"); // failing either way
			return false;
		}
		auto program = printed.get;
		scope(exit) fp.string.free(program);
		if (!fp.io.writeAll(fp.io.Console.output, fp.string.slice(program))) return false;
	}
	return true;
}

// The files a mode names, the declarations `-D` gives, optional `--module-root`, and the comptime time limit, 0 to guess it.
private struct Inputs {
	fp.dynarray.DynamicArray!(const(char)*) paths;
	fp.dynarray.DynamicArray!(const(char)[]) defines;
	const(char)[] moduleRoot = null;
	double comptimeTimeout = 0;
	doir.comptime.ComptimeHost comptimeHost = doir.comptime.ComptimeHost.auto_;
	bool verifyPasses = false;
	bool traceComptime = false;
	bool noCache = false;
	const(char)[] symbolFilter = null;
}

private bool parseInputOption(ref Inputs inputs, const(char)[] argument, int argc, char** argv, ref int index) {
	if (fp.string.startsWith(argument, "--module-root=")) {
		const dir = argument["--module-root=".length .. $];
		if (dir.length > 0) { inputs.moduleRoot = dir; return true; }
		cast(void) fp.io.print(fp.io.Console.error, "doir: --module-root needs a directory path, as in --module-root .doir-cache\n");
		return false;
	}
	if (argument == "--module-root") {
		if (++index < argc && fp.string.slice(argv[index]).length > 0) { inputs.moduleRoot = fp.string.slice(argv[index]); return true; }
		cast(void) fp.io.print(fp.io.Console.error, "doir: --module-root needs a directory path, as in --module-root .doir-cache\n");
		return false;
	}
	if (fp.string.startsWith(argument, "--comptime-host=")) {
		if (doir.comptime.parseComptimeHost(argument[16 .. $], inputs.comptimeHost)) return true;
		cast(void) fp.io.print(fp.io.Console.error, "doir: --comptime-host expects jit, mizu, or auto\n"); // failing either way
		return false;
	}
	if (argument == "--comptime-host") {
		if (++index < argc && doir.comptime.parseComptimeHost(fp.string.slice(argv[index]), inputs.comptimeHost)) return true;
		cast(void) fp.io.print(fp.io.Console.error, "doir: --comptime-host expects jit, mizu, or auto\n"); // failing either way
		return false;
	}
	if (argument == "--comptime-timeout") {
		const seconds = ++index < argc ? fp.string.numbers.parseFloat(fp.string.slice(argv[index])) : typeof(fp.string.numbers.parseFloat("")).init;
		// Written as a negation, so NaN is refused too.
		if (!seconds.isNull && !(seconds.get.value <= 0) && seconds.get.value < 1e9) { inputs.comptimeTimeout = seconds.get.value; return true; }
		cast(void) fp.io.print(fp.io.Console.error, "doir: --comptime-timeout needs a number of seconds above zero, as in --comptime-timeout 2.5\n"); // failing either way
		return false;
	}
	if (fp.string.startsWith(argument, "--symbol=")) {
		inputs.symbolFilter = argument["--symbol=".length .. $];
		return true;
	}
	if (argument == "--symbol") {
		if (++index < argc && fp.string.slice(argv[index]).length > 0) { inputs.symbolFilter = fp.string.slice(argv[index]); return true; }
		cast(void) fp.io.print(fp.io.Console.error, "doir: --symbol needs a symbol name\n");
		return false;
	}
	if (!fp.string.startsWith(argument, "-D")) {
		cast(void) fp.io.print(fp.io.Console.error, "doir: `", argument, "` is not an option; configure the build in its DOIR source, or give a declaration with -D\"name : type = value\"\n"); // failing either way
		return false;
	}
	const(char)[] declaration = argument[2 .. $];
	if (declaration.length == 0 && ++index < argc) declaration = fp.string.slice(argv[index]);
	if (declaration.length == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "doir: -D needs a declaration, as in -D\"platform_linux : compiler.pointer_sized = 1\"\n"); // failing either way
		return false;
	}
	if (fp.dynarray.pushBack(inputs.defines, declaration)) return true;
	cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory reading the arguments\n"); // failing either way
	return false;
}

// Reads arguments from `first` on into `inputs`, with `-D`, `--module-root`, `--comptime-timeout`, `--comptime-host`, and `--trace-comptime`.
// False, printed, on refusal or an invalid option.
private bool readInputs(ref Inputs inputs, int argc, char** argv, int first) {
	for (int i = first; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (!fp.string.startsWith(argument, "-")) {
			if (fp.dynarray.pushBack(inputs.paths, cast(const(char)*) argv[i])) continue;
			cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory reading the arguments\n"); // failing either way
			return false;
		}
		if (argument == "--verify-passes") { inputs.verifyPasses = true; continue; }
		if (argument == "--trace-comptime") { inputs.traceComptime = true; continue; }
		if (argument == "--no-cache") { inputs.noCache = true; continue; }
		if (!parseInputOption(inputs, argument, argc, argv, i)) return false;
	}
	return true;
}

// Reads `paths`, commits them in one `commitFiles` batch, and reports syntax errors; false only on refusal.
private bool commitInputFiles(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ref diagnose.Manager manager, const(char*)[] paths, ref fp.dynarray.DynamicArray!(fp.string.String) texts, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) files) {
	fp.dynarray.DynamicArray!(doir.source.FileCommit) commits;
	scope(exit) fp.dynarray.free(commits);
	foreach (path; paths) {
		auto read = fp.io.readFile(fp.string.slice(path));
		if (read.isNull) {
			if (!reportUnreadable(manager, path)) return false;
			continue;
		}
		auto text = read.get;
		read.nullify();
		if (!fp.dynarray.pushBack(texts, text)) {
			fp.string.free(text);
			return false;
		}
		immutable file = doir.source.addFile(engine, strings, fp.string.slice(path));
		if (file == ecrs.registry.invalidEntity || !diagnose.addSource(manager, fp.string.slice(path), fp.string.slice(text))
			|| !fp.dynarray.pushBack(files, file) || !fp.dynarray.pushBack(commits, doir.source.FileCommit(file, fp.string.slice(text))))
			return false;
	}
	if (doir.source.commitFiles(engine, strings, fp.dynarray.slice(commits), doir.parser.LanguageMode.record) == fp.pointer.allocationRefused) return false;
	foreach (file; fp.dynarray.slice(files))
		if (!doir.source.reportSyntaxErrors(engine, file, manager)) return false;
	return true;
}

// Reports `T-Split` comptime query-sharing statistics to `stderr` for multi-target builds (`roadmap.md` Phase 14).
private void reportTargetStats(ref const doir.build.Build build) {
	if (build.targetStats.targetCount > 1)
		cast(void) fp.io.print(fp.io.Console.error, "doir: multi-target (", build.targetStats.targetCount, " targets): ", build.targetStats.sharedEvaluatedOnce, " shared comptime queries evaluated once, ", build.targetStats.perTargetEvaluated, " per-target\n");
}

// Builds a single committed file directly in `engine`'s store; writes if `writing`, prints diagnostics, and returns exit status.
private int buildSingle(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId file, ref const Inputs inputs, bool writing, doir.build.Prelude prelude, ref diagnose.Manager manager) {
	version(DoirPhaseProfile) {
		static import bc.thread;
		immutable t0 = bc.thread.monotonicNanoseconds();
	}
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.openCommitted(build, engine, strings, prelude, file, doir.build.Role.program, fp.dynarray.slice(inputs.defines))) return outOfMemory();
	version(DoirPhaseProfile) immutable t1 = bc.thread.monotonicNanoseconds();
	build.comptime.timeout = inputs.comptimeTimeout;
	build.comptime.host = inputs.comptimeHost;
	build.runUnitTests = !writing;
	build.emit.skipWriteObject = !writing;
	if (inputs.verifyPasses) build.semantics.evaluation.verifyPasses = true;
	if (inputs.traceComptime) build.semantics.evaluation.traceComptime = true;
	immutable outcome = doir.build.evaluate(build);
	version(DoirPhaseProfile) immutable t2 = bc.thread.monotonicNanoseconds();
	if (outcome == doir.build.Outcome.refused || !doir.build.report(build, manager)) return outOfMemory();
	if (outcome == doir.build.Outcome.built) reportTargetStats(build);
	doir.build.Build*[1] one = [&build];
	if (outcome == doir.build.Outcome.built && writing && !writeAll(one[], manager)) return outOfMemory();
	version(DoirPhaseProfile) {
		immutable t3 = bc.thread.monotonicNanoseconds();
		cast(void) fp.io.print(fp.io.Console.error, "[PROF] main: openCommitted=", (t1 - t0) / 1_000_000, "ms evaluate=", (t2 - t1) / 1_000_000, "ms write=", (t3 - t2) / 1_000_000, "ms total=", (t3 - t0) / 1_000_000, "ms\n");
	}
	return printAll(manager);
}

// bounded: the files named on the command line
// Builds each file from `at` on, a stack frame each, since the heap cannot align a build; writes and prints in the last (O-Artifact).
private int buildAll(size_t at, bool built, doir.build.Build*[] builds, const(char*)[] paths, const(fp.string.String)[] texts, ref const Inputs inputs, bool writing, doir.build.Prelude prelude, bc.threadpool.ThreadPool* workers, ref diagnose.Manager manager) {
	assert(builds.length == paths.length, "one build per file");
	assert(texts.length == paths.length, "every file was read");

	if (at < builds.length) {
		doir.build.Build build;
		scope(exit) doir.build.free(build);
		builds[at] = &build;
		if (!doir.build.open(build, prelude, fp.string.slice(paths[at]), fp.string.slice(texts[at]), doir.build.Role.program, fp.dynarray.slice(inputs.defines), workers)) return outOfMemory();
		build.comptime.timeout = inputs.comptimeTimeout;
		build.comptime.host = inputs.comptimeHost;
		build.emit.skipWriteObject = !writing;
		if (inputs.verifyPasses) build.semantics.evaluation.verifyPasses = true;
		if (inputs.traceComptime) build.semantics.evaluation.traceComptime = true;
		immutable outcome = doir.build.evaluate(build);
		if (outcome == doir.build.Outcome.refused || !doir.build.report(build, manager)) return outOfMemory();
		if (outcome == doir.build.Outcome.built) reportTargetStats(build);
		return buildAll(at + 1, built && outcome == doir.build.Outcome.built, builds, paths, texts, inputs, writing, prelude, workers, manager);
	}
	if (built && writing && !writeAll(builds, manager)) return outOfMemory();
	return printAll(manager);
}

// Writes every build's files, removing them all if one cannot be written; false only on refusal.
private bool writeAll(const(doir.build.Build*)[] builds, ref diagnose.Manager manager) {
	if (!doir.build.reportSharedPaths(builds, manager)) return diagnose.hasErrors(manager);
	foreach (i, build; builds) {
		immutable written = doir.build.writeArtifacts(*build, ".");
		if (written.failed == fp.pointer.notFound) continue;
		foreach (earlier; builds[0 .. i]) cast(void) doir.build.removeArtifacts(*earlier, "."); // best effort; the build already failed
		return reportUnwritable(manager, ".", doir.build.artifactsOf(*build)[written.failed]);
	}
	return true;
}

// Says that building ran out of memory; the exit code.
private int outOfMemory() {
	cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory building\n"); // failing either way
	return 1;
}

// Prints every diagnostic; the exit code, 1 if one is an error or printing failed.
private int printAll(ref diagnose.Manager manager) {
	immutable printed = diagnose.printAll(manager, fp.io.Console.error);
	if (printed && !diagnose.hasErrors(manager)) return 0;
	return 1;
}

// Reports that `artifact` cannot be written under `output`; false if that report was refused.
private bool reportUnwritable(ref diagnose.Manager manager, const(char)[] output, ref const doir.core.emission.Artifact artifact) {
	diagnose.Diagnostic diagnostic;
	diagnostic.kind = diagnose.Kind.error;
	diagnostic.code = "O-Artifact";
	diagnostic.message = fp.string.joined("O-Artifact: cannot write `", artifact.path, "` under `", output, "`, so no file of the build is written").get(fp.string.String.init);
	diagnostic.note = fp.string.clone("check that the output directory and the path's directories under it exist and are writable").get(fp.string.String.init);
	if (!diagnostic.message.isNull && !diagnostic.note.isNull && diagnose.push(manager, diagnostic) !is null) return true;
	diagnose.free(diagnostic);
	return false;
}

// The checkout holding `bin/doir`, one directory above the executable's, where `builtin.doir`, `std/standard.doir` and `reference/` are; an owned fp string, null on refusal.
private fp.string.String preludeOf(const(char)[] executable) {
	size_t end = executable.length;
	while (end > 0 && executable[end - 1] != '/' && executable[end - 1] != '\\') --end;
	fp.string.String directory;
	if (fp.string.concatenate(directory, executable[0 .. end]) && fp.string.concatenate(directory, "../")) return directory;
	fp.string.free(directory);
	return fp.string.String.init;
}

private fp.string.String readEnvironmentVar(const(char)[] name) {
	char[512] small;
	immutable needed = fp.os.copyEnvironment(name, small[]);
	if (needed <= 0) return fp.string.String.init;
	if (cast(size_t) needed <= small.length) return fp.string.clone(small[0 .. cast(size_t) needed]).get(fp.string.String.init);
	auto buffer = fp.pointer.allocate!char(cast(size_t) needed);
	if (buffer is null) return fp.string.String.init;
	scope(exit) fp.pointer.free(buffer);
	immutable copied = fp.os.copyEnvironment(name, buffer[0 .. cast(size_t) needed]);
	if (copied <= 0) return fp.string.String.init;
	return fp.string.clone(buffer[0 .. cast(size_t) copied]).get(fp.string.String.init);
}

private fp.string.String defaultCacheDir() {
	auto envOverride = readEnvironmentVar("DOIR_CACHE_DIR");
	if (fp.string.size(envOverride) > 0) {
		const slice = fp.string.slice(envOverride);
		if (slice == "none" || slice == "0") {
			fp.string.free(envOverride);
			return fp.string.String.init;
		}
		return envOverride;
	}
	fp.string.free(envOverride);
	auto xdg = readEnvironmentVar("XDG_CACHE_HOME");
	scope(exit) fp.string.free(xdg);
	if (fp.string.size(xdg) > 0)
		return fp.string.joined(fp.string.slice(xdg), "/doir").get(fp.string.String.init);
	auto home = readEnvironmentVar("HOME");
	scope(exit) fp.string.free(home);
	if (fp.string.size(home) == 0) return fp.string.String.init;
	return fp.string.joined(fp.string.slice(home), "/.cache/doir").get(fp.string.String.init);
}

private const(char)[] resolveModuleRoot(const(char)[] explicitRoot, bool noCache, ref fp.string.String ownedDefault) {
	if (noCache) return null;
	if (explicitRoot.length > 0) return explicitRoot;
	ownedDefault = defaultCacheDir();
	return fp.string.slice(ownedDefault);
}

private fp.string.String defaultOverlayPath() {
	auto xdg = readEnvironmentVar("XDG_CONFIG_HOME");
	scope(exit) fp.string.free(xdg);
	if (fp.string.size(xdg) > 0)
		return fp.string.joined(fp.string.slice(xdg), "/doir/builtin.doir").get(fp.string.String.init);
	auto home = readEnvironmentVar("HOME");
	scope(exit) fp.string.free(home);
	if (fp.string.size(home) == 0) return fp.string.String.init;
	return fp.string.joined(fp.string.slice(home), "/.config/doir/builtin.doir").get(fp.string.String.init);
}

// Discovers the optional user `builtin.doir` overlay: `$DOIR_BUILTIN` (`"none"` disables), else `$XDG_CONFIG_HOME/doir/builtin.doir`, else `$HOME/.config/doir/builtin.doir` when present.
private fp.string.String findBuiltinOverlay() {
	auto explicit = readEnvironmentVar("DOIR_BUILTIN");
	if (fp.string.size(explicit) > 0) {
		if (fp.string.slice(explicit) == "none") {
			fp.string.free(explicit);
			return fp.string.String.init;
		}
		return explicit;
	}
	fp.string.free(explicit);
	auto candidate = defaultOverlayPath();
	if (candidate.isNull) return fp.string.String.init;
	const probe = fp.io.readFile(fp.string.slice(candidate));
	if (probe.isNull) {
		fp.string.free(candidate);
		return fp.string.String.init;
	}
	auto probeOwned = cast(fp.string.String) probe.get;
	fp.string.free(probeOwned);
	return candidate;
}

// Parsed arguments for `doir --humanize`.
private struct HumanizeArgs {
	const(char)[] inputPath;
	const(char)[] outputPath;
	bool interfaceOnly = false;
}

private bool parseHumanizeArgs(ref HumanizeArgs parsed, int argc, char** argv) {
	for (int index = 2; index < argc; ++index) {
		const argument = fp.string.slice(argv[index]);
		if (argument == "--interface-only") { parsed.interfaceOnly = true; continue; }
		if (argument == "-o" || argument == "--output") {
			if (++index < argc && fp.string.slice(argv[index]).length > 0) { parsed.outputPath = fp.string.slice(argv[index]); continue; }
			cast(void) fp.io.print(fp.io.Console.error, "doir --humanize: -o requires an output file path\n");
			return false;
		}
		if (fp.string.startsWith(argument, "--output=")) {
			parsed.outputPath = argument["--output=".length .. $];
			if (parsed.outputPath.length > 0) continue;
			cast(void) fp.io.print(fp.io.Console.error, "doir --humanize: --output= requires a non-empty file path\n");
			return false;
		}
		if (!fp.string.startsWith(argument, "-")) {
			if (parsed.inputPath.length == 0) { parsed.inputPath = argument; continue; }
			cast(void) fp.io.print(fp.io.Console.error, "doir --humanize: expected a single `.bin.doir` input file, got extra `", argument, "`\n");
			return false;
		}
		cast(void) fp.io.print(fp.io.Console.error, "doir --humanize: unknown option `", argument, "`\n");
		return false;
	}
	if (parsed.inputPath.length == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "usage: doir --humanize [--interface-only] [-o out.doir] file.bin.doir\n");
		return false;
	}
	return true;
}

private int runHumanizeCommand(int argc, char** argv, const(char)[] preludeDir) {
	HumanizeArgs parsed;
	if (!parseHumanizeArgs(parsed, argc, argv)) return 1;
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	fp.string.String text;
	scope(exit) fp.string.free(text);
	immutable view = parsed.interfaceOnly ? doir.printer.HumanizeView.interfaceOnly : doir.printer.HumanizeView.full;
	if (!doir.modules.humanizeModule(parsed.inputPath, preludeDir, view, text, manager)) return printAll(manager);
	const bytes = fp.string.slice(text);
	if (parsed.outputPath.length > 0) {
		if (!doir.module_cache.writeFileAtomic(parsed.outputPath, cast(const(ubyte)[]) bytes)) {
			cast(void) fp.io.print(fp.io.Console.error, "doir --humanize: cannot write `", parsed.outputPath, "`\n");
			return 1;
		}
		return 0;
	}
	return fp.io.writeAll(fp.io.Console.output, bytes) ? 0 : 1;
}

private bool debugPrintOneFile(const(char)* path, ref const Inputs inputs, doir.build.Prelude prelude) {
	const pathSlice = fp.string.slice(path);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	const read = fp.io.readFile(pathSlice);
	if (read.isNull) {
		if (!reportUnreadable(manager, path)) { cast(void) outOfMemory(); return false; }
		cast(void) printAll(manager);
		return false;
	}
	auto text = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(text);

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, pathSlice, fp.string.slice(text), doir.build.Role.program, fp.dynarray.slice(inputs.defines))) {
		cast(void) outOfMemory();
		return false;
	}
	build.ignoreBuildRequests = true;
	build.comptime.timeout = inputs.comptimeTimeout;
	build.comptime.host = inputs.comptimeHost;
	if (inputs.verifyPasses) build.semantics.evaluation.verifyPasses = true;
	if (inputs.traceComptime) build.semantics.evaluation.traceComptime = true;
	immutable outcome = doir.build.evaluate(build);
	if (outcome == doir.build.Outcome.refused) {
		cast(void) outOfMemory();
		return false;
	}
	if (build.subject != ecrs.registry.invalidEntity) {
		const printedOpt = doir.printer.printDebug(*build.activeEngine.store, *build.activeStrings, build.subject, pathSlice, build.emit.lastPlaced);
		if (printedOpt.isNull) {
			cast(void) outOfMemory();
			return false;
		}
		auto printed = cast(fp.string.String) printedOpt.get;
		scope(exit) fp.string.free(printed);
		if (!fp.io.writeAll(fp.io.Console.output, fp.string.slice(printed))) return false;
	}
	if (!doir.build.report(build, manager)) {
		cast(void) outOfMemory();
		return false;
	}
	return printAll(manager) == 0 && outcome != doir.build.Outcome.failed;
}

private int runDebugPrintCommand(int argc, char** argv, doir.build.Prelude prelude) {
	Inputs inputs;
	scope(exit) {
		fp.dynarray.free(inputs.paths);
		fp.dynarray.free(inputs.defines);
	}
	if (!readInputs(inputs, argc, argv, 2) || fp.dynarray.size(inputs.paths) == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "usage: doir --debug-print [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] file.doir...\n");
		return 1;
	}
	fp.string.String defaultCache;
	scope(exit) fp.string.free(defaultCache);
	prelude.moduleRoot = resolveModuleRoot(inputs.moduleRoot, inputs.noCache, defaultCache);
	bool allOk = true;
	foreach (path; fp.dynarray.slice(inputs.paths))
		allOk &= debugPrintOneFile(path, inputs, prelude);
	return allOk ? 0 : 1;
}

private bool emitIrOneFile(const(char)* path, const(char)[] symbolFilter, ref const Inputs inputs, doir.build.Prelude prelude) {
	const pathSlice = fp.string.slice(path);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	const read = fp.io.readFile(pathSlice);
	if (read.isNull) {
		if (!reportUnreadable(manager, path)) { cast(void) outOfMemory(); return false; }
		cast(void) printAll(manager);
		return false;
	}
	auto text = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(text);
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, pathSlice, fp.string.slice(text), doir.build.Role.program, fp.dynarray.slice(inputs.defines))) {
		cast(void) outOfMemory();
		return false;
	}
	build.ignoreBuildRequests = true;
	build.emit.skipWriteObject = true;
	build.comptime.timeout = inputs.comptimeTimeout;
	build.comptime.host = inputs.comptimeHost;
	if (inputs.verifyPasses) build.semantics.evaluation.verifyPasses = true;
	if (inputs.traceComptime) build.semantics.evaluation.traceComptime = true;
	immutable outcome = doir.build.evaluate(build);
	if (outcome == doir.build.Outcome.refused) { cast(void) outOfMemory(); return false; }
	if (!doir.build.report(build, manager)) { cast(void) outOfMemory(); return false; }
	if (printAll(manager) != 0 || outcome != doir.build.Outcome.built) return false;
	if (build.emit.lastPlaced is null) {
		cast(void) fp.io.print(fp.io.Console.error, "doir --emit-ir: `", pathSlice, "` produced no lowered runtime IR\n");
		return false;
	}
	size_t matched = 0;
	const printedOpt = doir.printer.printEmittedIr(*build.activeEngine.store, *build.activeStrings, *build.emit.lastPlaced, symbolFilter, &matched);
	if (printedOpt.isNull) { cast(void) outOfMemory(); return false; }
	auto printed = cast(fp.string.String) printedOpt.get;
	scope(exit) fp.string.free(printed);
	if (symbolFilter.length > 0 && matched == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "doir --emit-ir: no lowered symbol matching `", symbolFilter, "` in `", pathSlice, "`\n");
		return false;
	}
	return fp.io.writeAll(fp.io.Console.output, fp.string.slice(printed));
}

private int runEmitIrCommand(int argc, char** argv, const(char)[] inlineFilter, doir.build.Prelude prelude) {
	Inputs inputs;
	scope(exit) {
		fp.dynarray.free(inputs.paths);
		fp.dynarray.free(inputs.defines);
	}
	inputs.symbolFilter = inlineFilter;
	if (!readInputs(inputs, argc, argv, 2) || fp.dynarray.size(inputs.paths) == 0) {
		cast(void) fp.io.print(fp.io.Console.error, "usage: doir --emit-ir [symbol] [-D\"declaration\"]... [--module-root dir] [--trace-comptime] file.doir...\n");
		return 1;
	}
	const(char*)[] filePaths = fp.dynarray.slice(inputs.paths);
	const(char)[] symbolFilter = inputs.symbolFilter;
	if (symbolFilter.length == 0 && filePaths.length >= 2) {
		const probe = fp.io.readFile(fp.string.slice(filePaths[0]));
		if (probe.isNull) {
			symbolFilter = fp.string.slice(filePaths[0]);
			filePaths = filePaths[1 .. $];
		} else {
			auto ownedProbe = cast(fp.string.String) probe.get;
			fp.string.free(ownedProbe);
		}
	}
	fp.string.String defaultCache;
	scope(exit) fp.string.free(defaultCache);
	prelude.moduleRoot = resolveModuleRoot(inputs.moduleRoot, inputs.noCache, defaultCache);
	bool allOk = true;
	foreach (path; filePaths)
		allOk &= emitIrOneFile(path, symbolFilter, inputs, prelude);
	return allOk ? 0 : 1;
}

private int runTargetCommand(int argc, char** argv, doir.build.Prelude prelude) {
	Inputs inputs;
	scope(exit) {
		fp.dynarray.free(inputs.paths);
		fp.dynarray.free(inputs.defines);
	}
	if (!readInputs(inputs, argc, argv, 2) || fp.dynarray.size(inputs.paths) != 1) {
		cast(void) fp.io.print(fp.io.Console.error, "usage: doir run [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] file.mizu|file.doir\n");
		return 1;
	}
	const targetPath = fp.string.slice(inputs.paths[0]);
	const rawOpt = fp.io.readFile(targetPath);
	if (rawOpt.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "doir run: cannot read `", targetPath, "`\n");
		return 1;
	}
	auto raw = cast(fp.string.String) rawOpt.get;
	scope(exit) fp.string.free(raw);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(raw);
	if (doir.mizu_runner.isPortableMizuBytes(rawBytes)) {
		const ran = doir.mizu_runner.runPortableBytes(rawBytes);
		if (ran.ok) return 0;
		cast(void) fp.io.print(fp.io.Console.error, "doir run: ", ran.errorMessage, "\n");
		return 1;
	}
	fp.string.String defaultCache;
	scope(exit) fp.string.free(defaultCache);
	prelude.moduleRoot = resolveModuleRoot(inputs.moduleRoot, inputs.noCache, defaultCache);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, targetPath, fp.string.slice(raw), doir.build.Role.program, fp.dynarray.slice(inputs.defines)))
		return outOfMemory();
	build.comptime.timeout = inputs.comptimeTimeout;
	build.comptime.host = inputs.comptimeHost;
	if (inputs.verifyPasses) build.semantics.evaluation.verifyPasses = true;
	if (inputs.traceComptime) build.semantics.evaluation.traceComptime = true;
	immutable outcome = doir.build.evaluate(build);
	if (outcome == doir.build.Outcome.refused || !doir.build.report(build, manager)) return outOfMemory();
	if (printAll(manager) != 0 || outcome != doir.build.Outcome.built) return 1;
	if (build.jitImage.ok && build.jitImage.entryAddress !is null) {
		alias EntryFn = extern(C) int function() @nogc nothrow;
		auto entryFn = cast(EntryFn) build.jitImage.entryAddress;
		cast(void) entryFn();
		return 0;
	}
	foreach (ref artifact; doir.build.artifactsOf(build)) {
		const bytes = doir.core.emission.contents(build.emission.sections[artifact.section]);
		if (doir.mizu_runner.isPortableMizuBytes(bytes)) {
			const ran = doir.mizu_runner.runPortableBytes(bytes);
			if (ran.ok) return 0;
			cast(void) fp.io.print(fp.io.Console.error, "doir run: ", ran.errorMessage, "\n");
			return 1;
		}
	}
	cast(void) fp.io.print(fp.io.Console.error, "doir run: build produced no runnable Mizu or in-memory JIT image\n");
	return 1;
}

/// Parses the files named on the command line; see the module documentation for the modes.
/// Returns 1 if a file cannot be read or has an error, 0 otherwise.
/// An unreadable file is reported as a diagnostic, and the other files are still parsed.
///
/// Params:
///   argc = Input `argc`.
///   argv = Input `argv`.
///
/// Returns: Result of the operation.
extern(C) int main(int argc, char** argv) {
	if (argc < 2) {
		cast(void) fp.io.print(fp.io.Console.error,
			"usage: doir [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...\n"
			~ "       doir check [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...\n"
			~ "       doir test [--filter=s] [--tag=t] [--target=x86_linux|mizu|c11] [--tap|--json] [--jobs=N] [files_or_dirs...]\n"
			~ "       doir --humanize [--interface-only] [-o out.doir] file.bin.doir\n"
			~ "       doir --debug-print [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...\n"
			~ "       doir --emit-ir [symbol] [-D\"declaration\"]... [--module-root dir] [--comptime-timeout seconds] [--trace-comptime] file.doir...\n"
			~ "       doir lsp [--module-root dir]\n"); // failing either way
		return 1;
	}
	const mode = fp.string.slice(argv[1]);
	auto prelude = preludeOf(fp.string.slice(argv[0]));
	scope(exit) fp.string.free(prelude);
	if (prelude.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory finding standard.doir\n"); // failing either way
		return 1;
	}
	auto overlay = findBuiltinOverlay();
	scope(exit) fp.string.free(overlay);
	const userPrelude = doir.build.Prelude(fp.string.slice(prelude), null, null, fp.string.slice(overlay));
	if (mode == "--humanize") return runHumanizeCommand(argc, argv, fp.string.slice(prelude));
	if (mode == "--debug-print") return runDebugPrintCommand(argc, argv, userPrelude);
	if (mode == "--emit-ir") return runEmitIrCommand(argc, argv, null, userPrelude);
	if (fp.string.startsWith(mode, "--emit-ir=")) return runEmitIrCommand(argc, argv, mode["--emit-ir=".length .. $], userPrelude);
	if (mode == "test") return doir.testing.runTestCommand(argc, argv, userPrelude);
	if (mode == "run") return runTargetCommand(argc, argv, userPrelude);
	if (mode == "lsp") {
		const(char)[] lspModuleRoot = null;
		bool lspNoCache = false;
		for (int i = 2; i < argc; ++i) {
			const argument = fp.string.slice(argv[i]);
			if (argument == "--no-cache") lspNoCache = true;
			else if (fp.string.startsWith(argument, "--module-root=")) lspModuleRoot = argument["--module-root=".length .. $];
			else if (argument == "--module-root" && i + 1 < argc) lspModuleRoot = fp.string.slice(argv[++i]);
		}
		fp.string.String lspDefaultCache;
		scope(exit) fp.string.free(lspDefaultCache);
		const resolvedRoot = resolveModuleRoot(lspModuleRoot, lspNoCache, lspDefaultCache);
		return doir.lsp.server.run(fp.io.Descriptor(0), fp.io.Descriptor(1), fp.string.slice(prelude), resolvedRoot, fp.string.slice(overlay));
	}
	if (mode == "--corpus") return checkFiles(argc, argv, doir.build.Prelude(fp.string.slice(prelude)));
	if (mode == "--syntax") {
		foreach (i; 2 .. argc)
			if (!syntaxOnly(argv[i])) return 1;
		return 0;
	}
	if (mode == "--bench") return benchFile(argc, argv);
	immutable printing = mode == "--print";
	immutable checking = mode == "check";
	immutable named = printing || checking;
	return compile(argc, argv, named ? 2 : 1, printing, !checking, userPrelude);
}

// Commits, checks and builds the files named from `first` on, printing them after `printing`, writing after `writing`; the exit status.
private int compile(int argc, char** argv, int first, bool printing, bool writing, doir.build.Prelude prelude) {
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.diagnostics = &manager;
	engine.edgesMissing = true; // nothing is edited, so no change needs pushing
	engine.trackDependencies = false;
	// Without a pool the commit skims on this thread.
	engine.workers = bc.threadpool.create();
	scope(exit) bc.threadpool.free(engine.workers);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;
	// libdiagnose borrows each text it prints from, so they live until the end.
	fp.dynarray.DynamicArray!(fp.string.String) texts;
	scope(exit) {
		foreach (ref text; fp.dynarray.slice(texts)) fp.string.free(text);
		fp.dynarray.free(texts);
	}
	Inputs inputs;
	scope(exit) {
		fp.dynarray.free(inputs.paths);
		fp.dynarray.free(inputs.defines);
	}
	if (!readInputs(inputs, argc, argv, first)) return 1;
	fp.string.String defaultCache;
	scope(exit) fp.string.free(defaultCache);
	prelude.moduleRoot = resolveModuleRoot(inputs.moduleRoot, inputs.noCache, defaultCache);

	bool hasForeignInput = false;
	foreach (path; fp.dynarray.slice(inputs.paths))
		if (doir.build.isForeignSourcePath(fp.string.slice(path))) hasForeignInput = true;
	if (!printing && hasForeignInput) {
		foreach (path; fp.dynarray.slice(inputs.paths)) {
			auto read = fp.io.readFile(fp.string.slice(path));
			if (read.isNull) {
				if (!reportUnreadable(manager, path)) return outOfMemory();
				continue;
			}
			auto text = read.get;
			read.nullify();
			if (!fp.dynarray.pushBack(texts, text)) {
				fp.string.free(text);
				return outOfMemory();
			}
		}
		if (diagnose.hasErrors(manager) || fp.dynarray.size(inputs.paths) == 0) return printAll(manager);
		auto builds = fp.pointer.allocate!(doir.build.Build*)(fp.dynarray.size(inputs.paths));
		scope(exit) fp.pointer.free(builds);
		if (builds is null) return outOfMemory();
		return buildAll(0, true, fp.pointer.slice(builds), fp.dynarray.slice(inputs.paths), fp.dynarray.slice(texts), inputs, writing, prelude, engine.workers, manager);
	}

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) files;
	scope(exit) fp.dynarray.free(files);
	if (!commitInputFiles(engine, strings, manager, fp.dynarray.slice(inputs.paths), texts, files)) {
		cast(void) fp.io.print(fp.io.Console.error, "doir: out of memory reading inputs\n"); // failing either way
		return 1;
	}
	if (printing && !printFiles(engine, strings, fp.dynarray.slice(files))) return 1;
	if (printing || diagnose.hasErrors(manager) || fp.dynarray.size(inputs.paths) == 0) return printAll(manager);
	if (fp.dynarray.size(files) == 1) return buildSingle(engine, strings, files[0], inputs, writing, prelude, manager);
	auto builds = fp.pointer.allocate!(doir.build.Build*)(fp.dynarray.size(inputs.paths));
	scope(exit) fp.pointer.free(builds);
	if (builds is null) return outOfMemory();
	return buildAll(0, true, fp.pointer.slice(builds), fp.dynarray.slice(inputs.paths), fp.dynarray.slice(texts), inputs, writing, prelude, engine.workers, manager);
}
