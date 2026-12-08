/// A level-0 build (`roadmap.md` Phase 6): the builtin block and a program evaluated once, in lexical order, by DOIRcore under the full profile (`P-Full`), with the output builtins folded by `doir.emission`, and the files the program asks for written only once it succeeds (`O-Artifact`).
/// The build has no target, so the default one lowers nothing and its artifacts are the sections comptime emitted (`T-Value`).
/// `std`, the tower and every other target wait for `roadmap.md` Phase 7, so a program that names `std` is left pending rather than rejected.
/// `typeOf` and `artifactsOf` are Phase 6's `type_of` and `emit_object`, over the build's own store; Phase 7 memoizes them as queries over DOIR's, recording the core's read log as `Reads`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, "a.doir", "n : compiler.byte_pointer = \"a\"\n"));
/// assert(evaluate(build) == Outcome.built);
/// assert(artifactsOf(build).length == 0);
/// ---
module doir.build;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.locations;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.semantics;
static import doir.core.strings;
static import doir.core.types;
static import doir.emission;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:

/// The builtin block every build has, `reference/compiler.doir`, built into the executable.
enum builtinText = import("compiler.doir");

/// The path the builtin block's diagnostics name.
enum builtinFile = "reference/compiler.doir";

/// The rule tags whose every case a level-0 build decides, for `tests/conformance.py --profile full`; a reject case for any other tag that it passes is pending.
static immutable string[4] decidedTags = ["O-Section", "O-Bits", "O-Fixup", "O-Artifact"];

/// The hint of the warning a pending build gets.
enum pendingHint = "the full compiler runs this once the roadmap.md phase named above is built";

/// How a build went.
enum Outcome : ubyte {
	built, /// Every declaration evaluated; its artifacts may be written.
	failed, /// It has an error, in `Build.evaluation.diagnostics` or as a syntax error.
	pending, /// It needs what this phase does not do yet, said by the evaluation's `pendingAt` and `pendingReason`.
	refused, /// An allocation was refused, so some answer may be missing.
}

/// One build's store and evaluation; it holds pointers into itself, so it must not move between `open` and `free`.
struct Build {
	ecrs.context.Context store; /// Holds the builtin block's and the program's entities; owned.
	doir.core.strings.Strings strings; /// Their interned names; owned.
	doir.core.positions.Positions positions; /// Their order keys; owned.
	doir.core.evaluation.Evaluation evaluation; /// The core's evaluation of them under the full profile; owned.
	doir.emission.Emission emission; /// What their comptime emitted; owned.
}

/// What `writeArtifacts` did.
struct Written {
	size_t files; /// How many files it wrote; none are left if it failed.
	size_t failed = fp.pointer.notFound; /// The index of the artifact that could not be written, or `fp.pointer.notFound`.
}


// --- lifecycle ---------------------------------------------------------------

/// Parses `text` as the program at `path`, and the builtin block below it, in a store of `build`'s own, then pastes what they paste (`I-Paste`).
/// Returns false if an allocation was refused, leaving `build` for `free`; a syntax error or a bad paste is kept for `evaluate` to report.
///
/// Params:
///   build = The build, empty; it must not move afterwards.
///   path = The program's path, which diagnostics name and pastes are relative to.
///   text = The program's text, copied.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, "a.doir", "x : compiler.pointer_sized = 1\n"));
/// assert(programOf(build) != ecrs.registry.invalidEntity);
/// ---
bool open(ref Build build, const(char)[] path, const(char)[] text) {
	assert(fp.dynarray.size(build.evaluation.levels) == 0, "opening a build twice");

	build.store = ecrs.context.create();
	build.evaluation = doir.core.evaluation.Evaluation(&build.store, &build.strings, &build.positions);
	build.evaluation.profile = doir.core.profile.Profile.full;
	build.evaluation.builtinHook = &doir.emission.fold;
	build.evaluation.builtinContext = &build.emission;
	return addLevel(build, path, text) != ecrs.registry.invalidEntity && addLevel(build, builtinFile, builtinText) != ecrs.registry.invalidEntity;
}

/// Frees what `build` owns.
///
/// Params:
///   build = The build.
/// Examples:
/// ---
/// Build build;
/// free(build);
/// assert(build.evaluation.files.isNull);
/// ---
void free(ref Build build) {
	doir.emission.free(build.emission);
	doir.core.evaluation.free(build.evaluation);
	doir.core.positions.free(build.positions);
	doir.core.strings.free(build.strings);
	ecrs.context.free(build.store);
}

/// The root block of `build`'s program, its first level; `ecrs.registry.invalidEntity` before `open` has added it.
///
/// Params:
///   build = A build.
///
/// Returns: The program's root block.
/// Examples:
/// ---
/// static import ecrs.registry;
/// Build build;
/// scope(exit) free(build);
/// assert(programOf(build) == ecrs.registry.invalidEntity);
/// assert(open(build, "a.doir", "x : compiler.pointer_sized = 1\n"));
/// assert(programOf(build) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId programOf(ref const Build build) {
	auto levels = fp.dynarray.slice(build.evaluation.levels);
	return levels.length == 0 ? ecrs.registry.invalidEntity : levels[0];
}


// --- building ----------------------------------------------------------------

/// Evaluates the builtin block, then the program, in lexical order (`L-Stage`, `C-Order`), and checks that every section ends at a byte boundary (`O-Fixup`).
/// A program that names `std` is not evaluated, since `std` loads over a target in `roadmap.md` Phase 7; it is left pending at the first such name.
///
/// Params:
///   build = An opened build.
///
/// Returns: How it went; its diagnostics are in `build.evaluation.diagnostics`.
/// Examples:
/// ---
/// Build build;
/// scope(exit) free(build);
/// assert(open(build, "a.doir", "x : std.u8 = 1\n"));
/// assert(evaluate(build) == Outcome.pending);
/// ---
Outcome evaluate(ref Build build) {
	assert(fp.dynarray.size(build.evaluation.levels) == 2, "evaluating a build that is not open");

	foreach (ref file; fp.dynarray.slice(build.evaluation.files))
		if (ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(build.store, file.root)) return Outcome.failed;
	immutable naming = firstNamingStandard(build);
	if (naming != ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(build.evaluation, naming, "this names std, which the full profile loads over a target's level from roadmap.md Phase 7");
		return Outcome.pending;
	}
	auto levels = fp.dynarray.slice(build.evaluation.levels);
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(build.evaluation, levels[$ - 1]); // `refused` says if it failed
	build.evaluation.pendingAt = ecrs.registry.invalidEntity; // what the builtin block leaves pending is not the program's
	cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(build.evaluation, programOf(build)); // `refused` says if it failed
	cast(void) doir.emission.finishContributions(build.evaluation, build.emission); // what it finds is reported
	if (build.evaluation.refused) return Outcome.refused;
	foreach (ref diagnostic; fp.dynarray.slice(build.evaluation.diagnostics))
		if (diagnostic.kind == diagnose.Kind.error) return Outcome.failed;
	return build.evaluation.pendingAt == ecrs.registry.invalidEntity ? Outcome.built : Outcome.pending;
}

/// `type_of`: the type `declaration` is declared with, through its aliases, evaluating it first if it has not been (`R-Order`).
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
/// assert(open(build, "a.doir", "x : compiler.byte = 1\n"));
/// immutable declaration = ecrs.context.getComponent!(doir.core.components.ast.Block)(build.store, programOf(build)).related[0];
/// assert(typeOf(build, declaration) != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId typeOf(ref Build build, ecrs.registry.EntityId declaration) {
	if (!doir.core.semantics.evaluate(build.evaluation, declaration, null)) return ecrs.registry.invalidEntity;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(build.store, declaration);
	return type is null ? ecrs.registry.invalidEntity : doir.core.types.through(build.store, type.type);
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
/// assert(open(build, "a.doir", "n : compiler.byte_pointer = \"a\"\n"));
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
bool reportSharedPaths(const(Build)[] builds, ref diagnose.Manager manager) {
	bool unique = true;
	foreach (later, ref build; builds)
		foreach (ref artifact; artifactsOf(build))
			foreach (ref earlier; builds[0 .. later])
				foreach (ref first; artifactsOf(earlier)) {
					if (fp.string.slice(first.path) != fp.string.slice(artifact.path)) continue;
					unique = false;
					if (!reportShared(build, artifact, earlier, first, manager)) return false;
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
/// assert(open(build, "a.doir", "x : compiler.byte = 1\n"));
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(report(build, manager));
/// assert(fp.dynarray.size(manager.diagnostics) == 0);
/// ---
bool report(ref const Build build, ref diagnose.Manager manager) {
	foreach (ref file; fp.dynarray.slice(build.evaluation.files))
		if (!diagnose.addSource(manager, fp.string.slice(file.path), fp.string.slice(file.text))) return false;
	foreach (ref diagnostic; fp.dynarray.slice(build.evaluation.diagnostics))
		if (!reportOne(build, manager, diagnostic)) return false;
	if (build.evaluation.pendingAt == ecrs.registry.invalidEntity) return true;
	auto message = fp.string.joined("this build is not run, so it writes nothing: ", build.evaluation.pendingReason);
	if (message.isNull) return false;
	scope(exit) fp.string.free(message.get);
	auto waiting = doir.core.diagnostics.create(build.evaluation.pendingAt, diagnose.Kind.warning, fp.string.slice(message.get), pendingHint);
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
/// assert(open(build, "a.doir", "x : compiler.byte = 1\n"));
/// assert(locate(build, programOf(build)).get.lineColumn.start.line == 1);
/// ---
std.typecons.Nullable!(diagnose.Location) locate(ref const Build build, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return typeof(return).init;
	auto found = doir.core.locations.rootRange(build.store, entity);
	if (found.isNull) return typeof(return).init;
	auto file = doir.core.evaluation.fileOf(build.evaluation, found.get.root);
	if (file is null) return typeof(return).init;
	return doir.core.locations.locationOf(build.store, entity, fp.string.slice(file.path), fp.string.slice(file.text));
}


// --- helpers -----------------------------------------------------------------

// Parses `text` as `path`, adds it as the next level, and pastes its files; its root, or invalid on refusal.
private ecrs.registry.EntityId addLevel(ref Build build, const(char)[] path, const(char)[] text) {
	auto owned = fp.string.clone(text);
	if (owned.isNull && text.length != 0) return ecrs.registry.invalidEntity;
	auto parsed = doir.core.parse.parse(build.store, build.strings, build.positions, text);
	if (parsed.isNull || !doir.core.evaluation.addFile(build.evaluation, parsed.get.root, path, owned.isNull ? fp.string.String.init : owned.get)) {
		if (!owned.isNull) fp.string.free(owned.get);
		return ecrs.registry.invalidEntity;
	}
	if (!doir.core.evaluation.addLevel(build.evaluation, parsed.get.root) || !doir.core.paste.pasteFiles(build.evaluation, parsed.get.root)) return ecrs.registry.invalidEntity;
	return parsed.get.root;
}

// Whether the interned path `name` is `std` or begins with `std.`.
private bool namesStandard(ref const Build build, doir.core.strings.StringId name) {
	const text = doir.core.strings.text(build.strings, name);
	return text == "std" || fp.string.startsWith(text, "std.");
}

// The first entity of the build, by id, that names std through one of its lookups; invalid if none does.
private ecrs.registry.EntityId firstNamingStandard(ref const Build build) {
	foreach (entity; ecrs.context.entities(build.store)) {
		bool named = false;
		if (auto type = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(build.store, entity)) named |= namesStandard(build, type.name);
		if (auto callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(build.store, entity)) named |= namesStandard(build, callee.name);
		if (auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(build.store, entity)) named |= namesStandard(build, target.name);
		if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(build.store, entity)) named |= namesStandard(build, value.name);
		if (auto returned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(build.store, entity)) named |= namesStandard(build, returned.name);
		if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(build.store, entity))
			foreach (name; fp.dynarray.slice(inputs.names)) named |= namesStandard(build, name);
		if (named) return entity;
	}
	return ecrs.registry.invalidEntity;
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

	private ecrs.registry.EntityId entry(ref Build build, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(build.store, programOf(build)).related[i];
	}
}

@system unittest { // test_string.doir's shape builds "Hello" into a section and asks for one file, which is written whole; type_of gives each declaration's type (O-Section, O-Artifact)
	Build build;
	scope(exit) free(build);
	assert(open(build, "hello.doir", "text_name : compiler.byte_pointer = \"text\"\ntext_flags : compiler.pointer_sized = 0\ntext_alignment : compiler.pointer_sized = 1\n"
		~ "text : compiler.section = compiler.sections.make(text_name, text_flags, text_alignment)\nh : compiler.byte_pointer = \"Hello\"\n_ : compiler.byte = compiler.emit_bytes(text, h)\n"
		~ "path : compiler.byte_pointer = \"bin/doir-build-test.bin\"\n_ : compiler.section = compiler.emit_artifact(text, path)\n"), "the build opens");
	assert(evaluate(build) == Outcome.built, "the build succeeds");
	assert(fp.dynarray.size(build.evaluation.diagnostics) == 0, "and reports nothing");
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
	assert(open(build, "two.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 4\na : compiler.pointer_sized = 1\ns : compiler.section = compiler.sections.make(n, f, a)\nk : compiler.pointer_sized = 3\n"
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
	assert(open(build, "bad.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 0\na : compiler.pointer_sized = 3\ns : compiler.section = compiler.sections.make(n, f, a)\n"), "the build opens");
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
		if (open(limited, "a.doir", "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 0\na : compiler.pointer_sized = 1\ns : compiler.section = compiler.sections.make(n, f, a)\n")) outcome = evaluate(limited);
		fp.testing.restoreAllocator(previous);
		assert(outcome == Outcome.built || outcome == Outcome.refused, "a refusal is never another outcome");
	}
}
