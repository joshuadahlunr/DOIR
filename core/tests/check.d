/// The core's check driver (`roadmap.md` Phase 5), built by the `check` configuration as `bin/doir-core`: test tooling, not library API.
/// It checks each file as the core profile would, printing `path: ok`, `path: FAIL` and its diagnostics, or `path: pending` and why it cannot decide yet, as `tests/conformance.py --checker` reads.
/// Each file is checked in a store of its own, after the prelude, `standard.doir` parsed from source until Phase 10 builds `std` in (`doir.spec.md` Part III, `P-Core`).
///
///     doir-core [--prelude standard.doir] [-g grammar] file.doir... [-p program.doir...]
///     doir-core --tags        print the rule tags the core decides in full, one per line
///
/// The prelude defaults to the `standard.doir` two directories above the executable; a `-g` grammar is ignored, and the files after `-p` are programs (`L-Entry`).
module check;

static import fp.dynarray;
static import fp.io;
static import fp.string;

static import diagnose;
static import ecrs.context;

static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.locations;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.semantics;
static import doir.core.strings;
static import doir.core.components.source;

@nogc nothrow:

// A parsed file: its root block, the path it was read from and its text.
private struct Source {
	ecrs.context.EntityId root = ecrs.context.invalidEntity;
	const(char)[] path;
	const(char)[] text;
}

// Where an entity's text starts: a path and a 1-based line, 0 when it has no text.
private struct Where {
	const(char)[] path;
	size_t line;
}

private size_t lineOf(const(char)[] text, size_t at) {
	assert(at <= text.length, "check: an offset past the text");
	size_t line = 1;
	foreach (c; text[0 .. at]) line += c == '\n';
	return line;
}

private Where whereOf(ref ecrs.context.Context store, const(Source)[] sources, ecrs.context.EntityId e) {
	if (e == ecrs.context.invalidEntity) return Where.init;
	auto found = doir.core.locations.rootRange(store, e);
	if (found.isNull) return Where.init;
	foreach (ref source; sources)
		if (source.root == found.get.root) return Where(source.path, lineOf(source.text, found.get.start));
	return Where.init;
}

// Prints `  message at line L; hint`, naming the file when it is not the one checked.
private bool printLine(const(char)[] indent, const(char)[] message, Where where, const(char)[] checked, const(char)[] hint) {
	bool printed = fp.io.print(indent, message);
	if (where.line) printed &= where.path == checked ? fp.io.print(" at line ", where.line) : fp.io.print(" at ", where.path, " line ", where.line);
	if (hint.length) printed &= fp.io.print("; ", hint);
	return printed && fp.io.print('\n');
}

// Prints each syntax error kept on `source`'s root; how many there were.
private size_t printSyntaxErrors(ref ecrs.context.Context store, ref const Source source, const(char)[] checked) {
	auto errors = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(store, source.root);
	if (errors is null) return 0;
	foreach (ref error; fp.dynarray.slice(errors.errors)) {
		// `tests/conformance.py` recognises a syntax error by those words, which the parser's messages begin with.
		const message = fp.string.slice(error.message);
		immutable prefix = fp.string.startsWith(message, "syntax error") ? "" : "syntax error: ";
		cast(void) fp.io.print("  ", prefix); // best effort
		cast(void) printLine("", message, Where(source.path, lineOf(source.text, error.at)), checked, fp.string.slice(error.hint)); // best effort
	}
	return fp.dynarray.length(errors.errors);
}

private void printDiagnostics(ref ecrs.context.Context store, ref const doir.core.evaluation.Evaluation evaluation, const(Source)[] sources, const(char)[] checked) {
	foreach (ref d; fp.dynarray.slice(evaluation.diagnostics)) {
		cast(void) printLine("  ", fp.string.slice(d.message), whereOf(store, sources, d.subject), checked, fp.string.slice(d.hint)); // best effort
		foreach (ref a; fp.dynarray.slice(d.annotations)) cast(void) printLine("    ", fp.string.slice(a.message), whereOf(store, sources, a.target), checked, null); // best effort
	}
}

// Parses `text` into `store` as the file `path`; its root is invalid if the parse was refused.
private Source parseFile(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions, const(char)[] path, const(char)[] text) {
	auto parsed = doir.core.parse.parse(store, strings, positions, text);
	return Source(parsed.isNull ? ecrs.context.invalidEntity : parsed.get.root, path, text);
}

// Checks one file after the prelude, printing its report; false if it fails.
private bool checkFile(const(char)[] path, bool program, const(char)[] preludePath, const(char)[] prelude) {
	auto read = fp.io.readFile(path);
	if (read.isNull) {
		cast(void) fp.io.print(path, ": FAIL\n  cannot read the file; check that the path names a readable file\n"); // failing either way
		return false;
	}
	auto text = read.get;
	scope(exit) fp.string.free(text);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	Source[2] sources = [parseFile(store, strings, positions, preludePath, prelude), parseFile(store, strings, positions, path, fp.string.slice(text))];
	if (sources[0].root == ecrs.context.invalidEntity || sources[1].root == ecrs.context.invalidEntity) {
		cast(void) fp.io.print(path, ": FAIL\n  out of memory parsing the file or the prelude\n"); // failing either way
		return false;
	}

	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	immutable syntaxErrors = ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(store, sources[0].root) || ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(store, sources[1].root);
	immutable evaluated = syntaxErrors || (doir.core.evaluation.evaluateFile!((ref e, d) => doir.core.semantics.evaluate(e, d, null))(evaluation, sources[0].root)
		&& doir.core.evaluation.evaluateFile!((ref e, d) => doir.core.semantics.evaluate(e, d, null))(evaluation, sources[1].root));
	bool errors = syntaxErrors;
	foreach (ref d; fp.dynarray.slice(evaluation.diagnostics)) errors |= d.kind == diagnose.Kind.error;
	if (!evaluated && !errors) {
		cast(void) fp.io.print(path, ": FAIL\n  out of memory evaluating the file\n"); // failing either way
		return false;
	}
	if (errors) {
		cast(void) fp.io.print(path, ": FAIL\n"); // best effort
		foreach (ref source; sources) cast(void) printSyntaxErrors(store, source, path);
		printDiagnostics(store, evaluation, sources[], path);
		return false;
	}
	if (evaluation.pendingAt != ecrs.context.invalidEntity) {
		cast(void) fp.io.print(path, ": pending\n"); // best effort
		cast(void) printLine("  ", evaluation.pendingReason, whereOf(store, sources[], evaluation.pendingAt), path, "the core profile decides it once this is implemented"); // best effort
		return true;
	}
	return fp.io.print(path, ": ok\n");
}

// The prelude two directories above the directory of the executable `argv0` names: `DOIR/standard.doir` for `DOIR/core/bin/doir-core`; an owned fp string, null on refusal.
private char* defaultPrelude(const(char)[] argv0) {
	size_t end = argv0.length;
	while (end > 0 && argv0[end - 1] != '/' && argv0[end - 1] != '\\') --end;
	char* path = null;
	if (fp.string.concatenate(path, argv0[0 .. end]) && fp.string.concatenate(path, "../../standard.doir")) return path;
	fp.string.free(path);
	return null;
}

extern(C) int main(int argc, char** argv) {
	if (argc == 2 && fp.string.slice(argv[1]) == "--tags") {
		foreach (tag; doir.core.semantics.decidedTags) cast(void) fp.io.print(tag, '\n'); // best effort
		return 0;
	}
	char* preludePath = defaultPrelude(fp.string.slice(argv[0]));
	scope(exit) fp.string.free(preludePath);
	for (int i = 1; i + 1 < argc; ++i)
		if (fp.string.slice(argv[i]) == "--prelude") {
			fp.string.free(preludePath);
			preludePath = fp.string.clone(fp.string.slice(argv[i + 1])).get(null);
		}
	auto prelude = preludePath is null ? typeof(fp.io.readFile("")).init : fp.io.readFile(fp.string.slice(preludePath));
	if (prelude.isNull) {
		cast(void) fp.io.print(fp.io.Console.error, "doir-core: cannot read the prelude ", fp.string.slice(preludePath), "; pass --prelude with the path of standard.doir\n"); // failing either way
		return 2;
	}
	scope(exit) fp.string.free(prelude.get);
	bool program = false, passed = true;
	for (int i = 1; i < argc; ++i) {
		const arg = fp.string.slice(argv[i]);
		if (arg == "-g" || arg == "--prelude") ++i;
		else if (arg == "-p") program = true;
		else passed &= checkFile(arg, program, fp.string.slice(preludePath), fp.string.slice(prelude.get));
	}
	return passed ? 0 : 1;
}
