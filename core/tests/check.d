/// The core's check driver (`roadmap.md` Phase 5 and Phase 10), built by the `check` configuration as `bin/doir-core`: test tooling, not library API.
/// It checks each file as the core profile would, printing `path: ok`, `path: FAIL` and its diagnostics, or `path: pending` and why it cannot decide yet, as `tests/conformance.py --checker` reads.
/// Each file is checked in a store of its own, after the prelude read from disk (`reference/compiler.doir`, `doir.core.machine`, and `std/standard.doir` pasting `standard.emulated.doir` and `standard.os.doir`), running non-foldable comptime functions on `doir.core.comptime` (`x64` JIT by default on x86-64, or `mizu` via `--comptime-host=mizu`).
///
///     doir-core [--prelude directory] [--comptime-host=jit|mizu|auto] [--comptime-timeout seconds] [-g grammar] file.doir... [-p program.doir...]
///     doir-core [--comptime-host=jit|mizu|auto] --tags        print the rule tags the core decides in full, one per line
///
/// Only the file is evaluated in lexical order; the prelude is evaluated where the file reaches into it.
module check;

static import diagnose;
static import doir.core.backends.mizu;
static import doir.core.backends.x64;
static import doir.core.components.source;
static import doir.core.comptime;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.locations;
static import doir.core.machine;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.semantics;
static import doir.core.strings;
static import ecrs.context;
static import fp.dynarray;
static import fp.io;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:

// Where an entity's text starts: a path and a 1-based line, 0 when it has no text.
private struct Where {
	const(char)[] path;
	size_t line;
}

private size_t lineOf(const(char)[] text, size_t at) {
	assert(at <= text.length, "offset past the text");
	size_t line = 1;
	foreach (character; text[0 .. at]) line += character == '\n';
	return line;
}

private Where whereOf(ref const doir.core.evaluation.Evaluation evaluation, ecrs.context.EntityId entity) {
	if (entity == ecrs.context.invalidEntity) return Where.init;
	auto found = doir.core.locations.rootRange(*evaluation.store, entity);
	if (found.isNull) return Where.init;
	auto file = doir.core.evaluation.fileOf(evaluation, found.get.root);
	return file is null ? Where.init : Where(fp.string.slice(file.path), lineOf(fp.string.slice(file.text), found.get.start));
}

// Prints `  message at line L; hint`, naming the file when it is not the one checked.
private bool printLine(const(char)[] indent, const(char)[] message, Where where, const(char)[] checked, const(char)[] hint) {
	bool printed = !fp.io.print(indent, message).isNull;
	if (where.line) printed &= !(where.path == checked ? fp.io.print(" at line ", where.line) : fp.io.print(" at ", where.path, " line ", where.line)).isNull;
	if (hint.length) printed &= !fp.io.print("; ", hint).isNull;
	return printed && !fp.io.print('\n').isNull;
}

// Prints each syntax error kept on the root of `file`; how many there were.
private size_t printSyntaxErrors(ref ecrs.context.Context store, ref const doir.core.evaluation.File file, const(char)[] checked) {
	auto errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(store, file.root);
	if (errors is null) return 0;
	foreach (ref error; fp.dynarray.slice(errors.errors)) {
		// `tests/conformance.py` recognises a syntax error by those words, which the parser's messages begin with.
		const message = fp.string.slice(error.message);
		immutable prefix = fp.string.startsWith(message, "syntax error") ? "" : "syntax error: ";
		cast(void) fp.io.print("  ", prefix); // best effort
		cast(void) printLine("", message, Where(fp.string.slice(file.path), lineOf(fp.string.slice(file.text), error.at)), checked, fp.string.slice(error.hint)); // best effort
	}
	return fp.dynarray.size(errors.errors);
}

private void printDiagnostics(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] checked) {
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics)) {
		cast(void) printLine("  ", fp.string.slice(item.message), whereOf(evaluation, item.subject), checked, fp.string.slice(item.hint)); // best effort
		foreach (ref annotation; fp.dynarray.slice(item.annotations)) cast(void) printLine("    ", fp.string.slice(annotation.message), whereOf(evaluation, annotation.target), checked, null); // best effort
	}
}

// Parses owned `text` as `path`, adds it as the next level, and pastes files; frees `text` on refusal.
private ecrs.context.EntityId addLevel(ref doir.core.evaluation.Evaluation evaluation, const(char)[] path, fp.string.String text) {
	auto parsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, fp.string.slice(text));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, path, text)) {
		fp.string.free(text);
		return ecrs.context.invalidEntity;
	}
	if (!doir.core.evaluation.addLevel(evaluation, parsed.get.root) || !doir.core.paste.pasteFiles(evaluation, parsed.get.root)) return ecrs.context.invalidEntity;
	return parsed.get.root;
}

// The files of the prelude, each an owned fp string: the builtin block, the machine and `std`, the lowest first.
private struct Prelude {
	fp.string.String compilerPath;
	fp.string.String standardPath;
}

private struct Options {
	const(char)[] preludeDir = null;
	doir.core.comptime.ComptimeHost comptimeHost = doir.core.comptime.ComptimeHost.auto_;
	double comptimeTimeout = 0;
	bool printTags = false;
}

// Adds the levels below the program: `std`, the machine and the builtin block, in that order below it; false on refusal or an unreadable file.
private bool addPrelude(ref doir.core.evaluation.Evaluation evaluation, ref const Prelude prelude) {
	auto standard = fp.io.readFile(fp.string.slice(prelude.standardPath));
	auto compiler = fp.io.readFile(fp.string.slice(prelude.compilerPath));
	auto machine = fp.string.clone(doir.core.machine.source);
	if (standard.isNull || compiler.isNull || machine.isNull) {
		if (!standard.isNull) fp.string.free(standard.get);
		if (!compiler.isNull) fp.string.free(compiler.get);
		if (!machine.isNull) fp.string.free(machine.get);
		return false;
	}
	return addLevel(evaluation, fp.string.slice(prelude.standardPath), standard.get) != ecrs.context.invalidEntity
		&& addLevel(evaluation, "machine (T-Intrinsic)", machine.get) != ecrs.context.invalidEntity
		&& addLevel(evaluation, fp.string.slice(prelude.compilerPath), compiler.get) != ecrs.context.invalidEntity;
}

// Checks one file after the prelude, printing its report; false if it fails.
private bool checkFile(const(char)[] path, bool program, ref const Prelude prelude, ref const Options options) {
	auto read = fp.io.readFile(path);
	if (read.isNull) {
		cast(void) fp.io.print(path, ": FAIL\n  cannot read the file; check that the path names a readable file\n"); // failing either way
		return false;
	}
	immutable sourceBytes = fp.string.slice(read.get).length;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);

	doir.core.comptime.ComptimeRunner runner;
	scope(exit) doir.core.comptime.free(runner);
	cast(void) doir.core.comptime.registerBackend(runner, doir.core.backends.x64.x64BackendPlugin());
	cast(void) doir.core.comptime.registerBackend(runner, doir.core.backends.mizu.mizuBackendPlugin());
	runner.host = options.comptimeHost;
	runner.timeout = options.comptimeTimeout;
	runner.programBytes = sourceBytes;
	doir.core.comptime.installComptimeHook(evaluation, runner);

	immutable root = addLevel(evaluation, path, read.get);
	if (root == ecrs.context.invalidEntity || !addPrelude(evaluation, prelude)) {
		cast(void) fp.io.print(path, ": FAIL\n  cannot read or parse the file or the prelude; pass --prelude with the directory holding std/standard.doir and reference/compiler.doir\n"); // failing either way
		return false;
	}
	if (program) evaluation.program = root;
	bool syntaxErrors = false;
	foreach (ref file; fp.dynarray.slice(evaluation.files)) syntaxErrors |= ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(store, file.root);
	// The levels below the program are evaluated first, the lowest first (L-Stage); what they leave pending is not the program's.
	bool evaluated = syntaxErrors;
	if (!syntaxErrors) {
		auto levels = fp.dynarray.slice(evaluation.levels);
		foreach_reverse (level; levels[1 .. $]) evaluated = doir.core.evaluation.evaluateFile!((ref entity, diagnostic) => doir.core.semantics.evaluate(entity, diagnostic, null))(evaluation, level) || evaluated;
		evaluation.pendingAt = ecrs.context.invalidEntity;
		evaluated = doir.core.evaluation.evaluateFile!((ref entity, diagnostic) => doir.core.semantics.evaluate(entity, diagnostic, null))(evaluation, root);
	}
	bool errors = syntaxErrors;
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics)) errors |= diagnostic.kind == diagnose.Kind.error;
	if (!evaluated && !errors) {
		cast(void) fp.io.print(path, ": FAIL\n  out of memory evaluating the file\n"); // failing either way
		return false;
	}
	if (errors) {
		cast(void) fp.io.print(path, ": FAIL\n"); // best effort
		foreach (ref file; fp.dynarray.slice(evaluation.files)) cast(void) printSyntaxErrors(store, file, path);
		printDiagnostics(evaluation, path);
		return false;
	}
	if (evaluation.pendingAt != ecrs.context.invalidEntity) {
		cast(void) fp.io.print(path, ": pending\n"); // best effort
		cast(void) printLine("  ", evaluation.pendingReason, whereOf(evaluation, evaluation.pendingAt), path, "the core profile decides it once this is implemented"); // best effort
		return true;
	}
	return !fp.io.print(path, ": ok\n").isNull;
}

// Resolves `name` two directories above `argv0` (or in `directory`); returns an owned string, or null on refusal.
private fp.string.String preludeFile(const(char)[] argv0, const(char)[] directory, const(char)[] name) {
	fp.string.String path;
	if (directory !is null) {
		if (fp.string.concatenate(path, directory) && (directory.length == 0 || directory[$ - 1] == '/' || fp.string.concatenate(path, "/")) && fp.string.concatenate(path, name)) return path;
	} else {
		size_t end = argv0.length;
		while (end > 0 && argv0[end - 1] != '/' && argv0[end - 1] != '\\') --end;
		if (fp.string.concatenate(path, argv0[0 .. end]) && fp.string.concatenate(path, "../../") && fp.string.concatenate(path, name)) return path;
	}
	fp.string.free(path);
	return fp.string.String.init;
}

private bool parseOption(int argc, char** argv, ref int index, ref Options options) {
	const argument = fp.string.slice(argv[index]);
	if (argument == "--tags") {
		options.printTags = true;
		return true;
	}
	if (argument == "--prelude" && index + 1 < argc) {
		options.preludeDir = fp.string.slice(argv[++index]);
		return true;
	}
	if (argument == "-g" && index + 1 < argc) {
		++index;
		return true;
	}
	if (fp.string.startsWith(argument, "--comptime-host=")) {
		if (!doir.core.comptime.parseComptimeHost(argument[16 .. $], options.comptimeHost)) {
			cast(void) fp.io.print(fp.io.Console.error, "doir-core: unknown --comptime-host value; use jit, mizu, or auto\n"); // failing either way
			return false;
		}
		return true;
	}
	if (argument == "--comptime-host" && index + 1 < argc) {
		if (!doir.core.comptime.parseComptimeHost(fp.string.slice(argv[++index]), options.comptimeHost)) {
			cast(void) fp.io.print(fp.io.Console.error, "doir-core: unknown --comptime-host value; use jit, mizu, or auto\n"); // failing either way
			return false;
		}
		return true;
	}
	if (argument == "--comptime-timeout" && index + 1 < argc) {
		const parsed = fp.string.numbers.parseFloat(fp.string.slice(argv[++index]));
		if (parsed.isNull || parsed.get.value <= 0 || parsed.get.value >= 1e9) {
			cast(void) fp.io.print(fp.io.Console.error, "doir-core: --comptime-timeout needs a positive number of seconds\n"); // failing either way
			return false;
		}
		options.comptimeTimeout = parsed.get.value;
		return true;
	}
	return true;
}

extern(C) int main(int argc, char** argv) {
	Options options;
	for (int i = 1; i < argc; ++i)
		if (!parseOption(argc, argv, i, options)) return 2;
	if (options.printTags) {
		foreach (tag; doir.core.semantics.decidedTags) cast(void) fp.io.print(tag, '\n'); // best effort
		return 0;
	}
	Prelude prelude = Prelude(preludeFile(fp.string.slice(argv[0]), options.preludeDir, "reference/compiler.doir"), preludeFile(fp.string.slice(argv[0]), options.preludeDir, "std/standard.doir"));
	scope(exit) {
		fp.string.free(prelude.compilerPath);
		fp.string.free(prelude.standardPath);
	}
	if (prelude.compilerPath.isNull || prelude.standardPath.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "doir-core: out of memory finding the prelude\n"); // failing either way
		return 2;
	}
	bool program = false, passed = true;
	for (int i = 1; i < argc; ++i) {
		const argument = fp.string.slice(argv[i]);
		if (argument == "-g" || argument == "--prelude" || argument == "--comptime-host" || argument == "--comptime-timeout") ++i;
		else if (fp.string.startsWith(argument, "--comptime-host=") || argument == "--tags") continue;
		else if (argument == "-p") program = true;
		else passed &= checkFile(argument, program, prelude, options);
	}
	return passed ? 0 : 1;
}
