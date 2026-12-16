/// What the compiler says of a declaration, for the language server (`roadmap.md` Phase 7b, 7e): the shared `Workspace` commits the builtin block, default backends, and `standard.doir` once into the server's own store and evaluates each open document incrementally as `doir.semantics.Evaluate` queries on top of them.
/// Its type is the one the core evaluated, deduced ones included, and a type's modifiers are those it carries at the hovered line, before the comptime below it has run (`L-Freeze`, `C-Order`).
/// Files with a custom `backends:` header, `paste_file`, or tower calls fall back to a standalone build (`describe`).
///
/// Examples:
/// ---
/// static import fp.string;
/// fp.string.String names;
/// scope(exit) fp.string.free(names);
/// assert(appendModifiers(0, names));
/// assert(fp.string.slice(names) == "none");
/// ---
module doir.lsp.semantics;

static import diagnose;
static import doir.build;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.imports;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.query;
static import doir.source;
static import doir.testing;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.tree;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.tree;

@nogc nothrow:

/// Shared semantic base build attached to a language server session's engine (`roadmap.md` Phase 7b, 7e); it holds self-pointers once opened, so it must not move.
struct Workspace {
	doir.build.Build base; /// Builtin, default backends, and `std` committed once into the session's store.
	bool opened; /// True after `base` was opened with `doir.build.openSharedBase`.
}

/// Frees `workspace` and detaches its semantics from the session's engine.
///
/// Params:
///   workspace = The workspace to release.
/// Examples:
/// ---
/// Workspace workspace;
/// free(workspace);
/// assert(!workspace.opened);
/// ---
void free(ref Workspace workspace) {
	doir.build.free(workspace.base);
	workspace.opened = false;
}

/// The modifiers `std.types` sets on a type that hover names, each flag with the `std.types` function that sets it.
static immutable ulong[7] modifierFlags = [doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.NeverComptime, doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.NeverInline, doir.core.components.ast.Flags.Pure, doir.core.components.ast.Flags.Tail, doir.core.components.ast.Flags.Packed];

/// The names of `modifierFlags`, in the same order.
static immutable string[7] modifierNamesOf = ["always_comptime", "never_comptime", "always_inline", "never_inline", "pure", "tail", "packed"];

/// Appends the modifiers of `flags` that hover names to `out_`, joined by `, `, or `none`.
///
/// Params:
///   flags = A type's flags.
///   out_ = Where they go.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import doir.build;
/// static import doir.core.components.ast;
/// static import fp.string;
/// fp.string.String names;
/// scope(exit) fp.string.free(names);
/// assert(appendModifiers(doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.Pure, names));
/// assert(fp.string.slice(names) == "never_comptime, pure");
/// ---
bool appendModifiers(ulong flags, ref fp.string.String out_) {
	bool first = true;
	foreach (i, flag; modifierFlags) {
		if ((flags & flag) == 0) continue;
		if (!fp.string.append(out_, first ? "" : ", ", modifierNamesOf[i])) return false;
		first = false;
	}
	return !first || fp.string.append(out_, "none");
}

/// Ensures `workspace`'s shared semantic base (`compiler.doir`, default backends, `std`) is opened once on `engine`.
///
/// Params:
///   workspace = Shared semantic workspace.
///   engine = Session query engine.
///   strings = Session interned string table.
///   prelude = Prelude directory and optional `--module-root`.
///
/// Returns: True if the shared base is ready (even when prelude files are missing), false on allocation refusal.
/// Examples:
/// ---
/// static import doir.build;
/// static import doir.core.strings;
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// Workspace workspace;
/// scope(exit) free(workspace);
/// assert(ensureSharedBase(workspace, engine, strings, doir.build.Prelude.init));
/// ---
bool ensureSharedBase(ref Workspace workspace, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const doir.build.Prelude prelude) {
	if (workspace.opened) return true;
	immutable mode = prelude.directory.length > 0 ? doir.build.FrontendLoadMode.keepAll : doir.build.FrontendLoadMode.prune;
	if (!doir.build.openSharedBase(workspace.base, engine, strings, prelude, mode)) {
		doir.build.free(workspace.base);
		workspace.base = doir.build.Build.init;
		return false;
	}
	workspace.opened = true;
	return true;
}

// wrapper: single-file shorthand over `describeCrossFile`
/// Builds `text` as the program at `path`, with `standard.doir` and `reference/` from `prelude`, and appends to `out_` what the build says of the declaration starting at byte `start`: its type, a type's modifiers at the line holding byte `at`, and its comptime value.
/// Appends nothing if the build cannot find the declaration.
///
/// Params:
///   prelude = Where `standard.doir` and `reference/` are.
///   path = The document's path.
///   text = The document's text.
///   start = Where the declaration starts.
///   at = The byte hovered, whose line's comptime state a type's modifiers are read at.
///   out_ = Where the Markdown goes.
///   readHook = Optional stateful file reader hook (e.g. open-document shadowing).
///   readContext = Borrowed context forwarded to `readHook`.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import doir.build;
/// static import fp.string;
/// fp.string.String described;
/// scope(exit) fp.string.free(described);
/// assert(describe(doir.build.Prelude.init, "t.doir", "x : T = 1\n", 0, 0, described));
/// ---
bool describe(const doir.build.Prelude prelude, const(char)[] path, const(char)[] text, size_t start, size_t at, ref fp.string.String out_, doir.core.evaluation.ReadFileHook readHook = null, void* readContext = null) {
	return describeCrossFile(prelude, path, text, path, start, at, out_, readHook, readContext);
}

/// Builds `importerText` at `importerPath` (with optional `readHook` open-document shadowing) and appends to `out_` what the compiler says of the declaration at byte `targetStart` in `targetPath` (or named `targetSymbol` when loaded from a span-free `.bin.doir` cache).
///
/// Params:
///   prelude = Where `standard.doir`, `reference/`, and optional `--module-root` are.
///   importerPath = Path of the document where hover was invoked.
///   importerText = Live text of `importerPath`.
///   targetPath = Path of the file declaring the hovered symbol.
///   targetStart = Starting byte offset of the target declaration inside `targetPath`.
///   at = Hovered byte offset inside `importerPath` (for position-sensitive modifier reads).
///   out_ = Markdown output buffer.
///   readHook = Optional stateful file reader hook for open-document shadowing.
///   readContext = Borrowed context forwarded to `readHook`.
///   targetSymbol = Optional dotted symbol path inside `targetPath` used when `targetPath` was loaded from a span-free `.bin.doir` cache.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import doir.build;
/// static import fp.string;
/// fp.string.String described;
/// scope(exit) fp.string.free(described);
/// assert(describeCrossFile(doir.build.Prelude.init, "t.doir", "x : T = 1\n", "t.doir", 0, 0, described));
/// ---
bool describeCrossFile(const doir.build.Prelude prelude, const(char)[] importerPath, const(char)[] importerText, const(char)[] targetPath, size_t targetStart, size_t at, ref fp.string.String out_, doir.core.evaluation.ReadFileHook readHook = null, void* readContext = null, const(char)[] targetSymbol = null) {
	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, prelude, importerPath, importerText, doir.build.Role.program)) return false;
	build.semantics.evaluation.readFileHook = readHook;
	build.semantics.evaluation.readFileContext = readContext;
	if (doir.build.evaluate(build) == doir.build.Outcome.refused) return false;
	immutable targetRoot = findEvaluatedRoot(build, importerPath, targetPath);
	if (targetRoot == ecrs.registry.invalidEntity) return true;
	auto declaration = startingAt(build.store, targetRoot, targetRoot, targetStart);
	if (declaration == ecrs.registry.invalidEntity && targetSymbol.length > 0)
		declaration = findByDottedPath(build.store, build.strings, targetRoot, targetSymbol);
	if (declaration == ecrs.registry.invalidEntity) return true;
	immutable modRoot = targetRoot == build.subject ? build.subject : targetRoot;
	immutable modAt = targetRoot == build.subject ? at : targetStart;
	return appendFromEvaluation(build.semantics.evaluation, build.store, build.strings, modRoot, declaration, modAt, out_);
}

/// Appends evaluated type, modifiers, and folded comptime value for a loaded `.bin.doir` Tier 1 `entity` inside `workspace`.
///
/// Params:
///   workspace = Shared semantic workspace holding the loaded `.bin.doir` module.
///   store = Context owning `entity`.
///   strings = Interned string table for `store`.
///   entity = Loaded `.bin.doir` declaration entity.
///   out_ = Markdown output buffer.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// Workspace workspace;
/// fp.string.String out_;
/// scope(exit) fp.string.free(out_);
/// assert(describeBinaryEntity(workspace, store, strings, ecrs.registry.invalidEntity, out_));
/// ---
bool describeBinaryEntity(ref Workspace workspace, ref ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId entity, ref fp.string.String out_) {
	if (!workspace.opened || entity == ecrs.registry.invalidEntity) return true;
	immutable unwrapped = doir.core.types.through(store, entity);
	const target = ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(store, entity) ? entity : unwrapped;
	return appendFromEvaluation(workspace.base.semantics.evaluation, store, strings, ecrs.registry.invalidEntity, target, 0, out_);
}

/// Evaluates `file` incrementally inside `engine`'s shared store through `workspace` and appends to `out_` what the compiler says of `declaration` at byte `at`: its type, a type's modifiers at that line, and its comptime value (`roadmap.md` Phase 7b, 7e).
/// Falls back to `describe` if `file` names a custom backends file, pastes files, or declares tower levels.
///
/// Params:
///   workspace = The session's shared semantic workspace.
///   engine = The session's query engine.
///   strings = The session's interned string table.
///   prelude = Where `standard.doir` and `reference/` are.
///   file = The open document's `SourceFile` entity in `engine`.
///   declaration = The resolved declaration entity in `engine`.
///   start = Where `declaration` starts in `file`, used only on standalone fallback.
///   at = The byte hovered, whose line's comptime state a type's modifiers are read at.
///   out_ = Where the Markdown goes.
///   readHook = Optional stateful file reader hook for open-document shadowing.
///   readContext = Borrowed context forwarded to `readHook`.
///
/// Returns: False if an allocation was refused.
/// Examples:
/// ---
/// static import doir.build;
/// static import doir.core.components.ast;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.source;
/// static import ecrs.context;
/// static import fp.string;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "t.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// immutable decl = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, doir.source.rootOf(engine, file)).related[0];
/// Workspace workspace;
/// scope(exit) free(workspace);
/// fp.string.String described;
/// scope(exit) fp.string.free(described);
/// assert(describeIn(workspace, engine, strings, doir.build.Prelude.init, file, decl, 0, 0, described));
/// assert(fp.string.contains(fp.string.slice(described), "value: `5`"));
/// ---
bool describeIn(ref Workspace workspace, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const doir.build.Prelude prelude, ecrs.registry.EntityId file, ecrs.registry.EntityId declaration, size_t start, size_t at, ref fp.string.String out_, doir.core.evaluation.ReadFileHook readHook = null, void* readContext = null) {
	immutable root = doir.source.rootOf(engine, file);
	if (root == ecrs.registry.invalidEntity) return true;
	const text = doir.source.textOf(engine, file);
	if (needsStandaloneBuild(*engine.store, strings, root, text)) {
		auto whole = fp.rope.text(text, 0, fp.rope.size(text));
		if (whole.isNull && fp.rope.size(text) != 0) return false;
		scope(exit) if (!whole.isNull) fp.string.free(whole.get);
		const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*engine.store, file);
		const path = source is null ? "document.doir" : doir.core.strings.text(strings, source.path);
		return describe(prelude, path, whole.isNull ? null : fp.string.slice(whole.get), start, at, out_, readHook, readContext);
	}
	if (!ensureSharedBase(workspace, engine, strings, prelude)) return false;
	if (workspace.base.unreadable || workspace.base.tower.failed) return true;
	workspace.base.comptime.programBytes = fp.rope.size(text);
	if (!doir.build.evaluateDocument(workspace.base, root)) return false;
	return appendFromEvaluation(workspace.base.semantics.evaluation, *engine.store, strings, root, declaration, at, out_);
}

/// Evaluates `file` incrementally against `workspace`'s shared base without emitting diagnostics, enabling ECRS queries such as CodeLens.
///
/// Params:
///   workspace = Shared semantic workspace.
///   engine = Session query engine.
///   strings = Session string table.
///   prelude = Prelude directory and optional `--module-root`.
///   file = Open document `SourceFile` entity.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.build;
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
/// immutable file = doir.source.addFile(engine, strings, "t.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// Workspace workspace;
/// scope(exit) free(workspace);
/// assert(ensureDocumentEvaluated(workspace, engine, strings, doir.build.Prelude.init, file));
/// ---
bool ensureDocumentEvaluated(ref Workspace workspace, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const doir.build.Prelude prelude, ecrs.registry.EntityId file) {
	if (prelude.directory.length == 0) return true;
	if (doir.source.syntaxErrorCount(engine, file) > 0) return true;
	immutable root = doir.source.rootOf(engine, file);
	if (root == ecrs.registry.invalidEntity) return true;
	const text = doir.source.textOf(engine, file);
	if (needsStandaloneTowerBuild(*engine.store, strings, root, text)) return true;
	if (!ensureSharedBase(workspace, engine, strings, prelude)) return false;
	if (workspace.base.unreadable || workspace.base.tower.failed) return true;
	if (!syncOpenFileEntry(workspace.base.semantics.evaluation, engine, strings, file, root, text)) return false;
	workspace.base.comptime.programBytes = fp.rope.size(text);
	return doir.build.evaluateDocument(workspace.base, root, doir.build.DocumentDiagnostics.silent);
}

/// Evaluates `file` incrementally against `workspace`'s shared base and emits semantic diagnostics (`WF-Term`, `WF-Order`, `B-Tail`, typing, resolution) and comptime unit-test failures into `manager`.
/// Skips semantic checks when `prelude.directory` is empty, `file` has syntax errors, or `file` requires a standalone tower build.
///
/// Params:
///   workspace = Shared semantic workspace.
///   engine = Session query engine.
///   strings = Session string table.
///   prelude = Prelude directory and optional `--module-root`.
///   file = Open document `SourceFile` entity.
///   manager = Diagnostic manager receiving emitted semantic diagnostics.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import diagnose;
/// static import doir.build;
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
/// immutable file = doir.source.addFile(engine, strings, "t.doir");
/// assert(doir.source.commit(engine, strings, file, "x : std.u8 = 5\n") == 0);
/// Workspace workspace;
/// scope(exit) free(workspace);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(checkDocument(workspace, engine, strings, doir.build.Prelude.init, file, manager));
/// ---
bool checkDocument(ref Workspace workspace, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const doir.build.Prelude prelude, ecrs.registry.EntityId file, ref diagnose.Manager manager) {
	if (prelude.directory.length == 0) return true;
	if (doir.source.syntaxErrorCount(engine, file) > 0) return true;
	immutable root = doir.source.rootOf(engine, file);
	if (root == ecrs.registry.invalidEntity) return true;
	const text = doir.source.textOf(engine, file);
	if (needsStandaloneTowerBuild(*engine.store, strings, root, text)) return true;
	if (!ensureSharedBase(workspace, engine, strings, prelude)) return false;
	if (workspace.base.unreadable || workspace.base.tower.failed) return true;
	if (!syncOpenFileEntry(workspace.base.semantics.evaluation, engine, strings, file, root, text)) return false;
	workspace.base.comptime.programBytes = fp.rope.size(text);
	diagnose.Manager* saved;
	saved = engine.diagnostics;
	engine.diagnostics = &manager;
	scope(exit) engine.diagnostics = saved;
	if (!doir.build.evaluateDocument(workspace.base, root, doir.build.DocumentDiagnostics.emit)) return false;
	if (diagnose.hasErrors(manager)) return true;
	return doir.testing.runComptimeTests(workspace.base, root, null, null, null, &manager);
}

/// Lowers and evaluates a foreign-language open document against `workspace`'s shared base, refreshing `file`'s `FileRoot` and emitting semantic diagnostics into `manager` when non-null.
///
/// Params:
///   workspace = Shared semantic workspace.
///   engine = Session query engine.
///   strings = Session string table.
///   prelude = Prelude directory and optional `--module-root`.
///   file = Foreign document `SourceFile` entity.
///   manager = Optional diagnostic manager receiving semantic diagnostics (null for silent evaluation).
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import doir.build;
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
/// immutable file = doir.source.addFile(engine, strings, "t.doirp");
/// Workspace workspace;
/// scope(exit) free(workspace);
/// assert(checkForeignDocument(workspace, engine, strings, doir.build.Prelude.init, file, null));
/// ---
bool checkForeignDocument(ref Workspace workspace, ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const doir.build.Prelude prelude, ecrs.registry.EntityId file, diagnose.Manager* manager) @trusted {
	if (prelude.directory.length == 0) return true;
	if (!ensureSharedBase(workspace, engine, strings, prelude)) return false;
	if (workspace.base.unreadable || workspace.base.tower.failed) return true;
	const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*engine.store, file);
	const path = source is null ? "document" : doir.core.strings.text(strings, source.path);
	const rope = doir.source.textOf(engine, file);
	immutable total = fp.rope.size(rope);
	auto flat = fp.rope.text(rope, 0, total);
	if (flat.isNull && total != 0) return false;
	scope(exit) if (!flat.isNull) fp.string.free(flat.get);
	const textSlice = flat.isNull ? "" : fp.string.slice(flat.get);
	doir.query.beginRevision(engine);
	immutable root = doir.build.createForeignDocumentRoot(engine, strings, path, textSlice);
	if (root == ecrs.registry.invalidEntity) return false;
	if (!ecrs.context.setComponent!(doir.components.source.InFile)(*engine.store, root, doir.components.source.InFile([file]))
		|| !ecrs.context.setComponent!(doir.components.source.FileRoot)(*engine.store, file, doir.components.source.FileRoot([root])))
		return false;
	if (!syncForeignFileEntry(workspace.base.semantics.evaluation, root, path, textSlice)) return false;
	workspace.base.comptime.programBytes = total;
	diagnose.Manager* saved;
	saved = engine.diagnostics;
	engine.diagnostics = manager;
	scope(exit) engine.diagnostics = saved;
	immutable mode = manager !is null ? doir.build.DocumentDiagnostics.emit : doir.build.DocumentDiagnostics.silent;
	if (!doir.build.evaluateDocument(workspace.base, root, mode)) return false;
	if (manager !is null && !diagnose.hasErrors(*manager))
		return doir.testing.runComptimeTests(workspace.base, root, null, null, null, manager);
	return true;
}

private bool syncOpenFileEntry(ref doir.core.evaluation.Evaluation evaluation, ref doir.query.QueryEngine engine, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId file, ecrs.registry.EntityId root, const fp.rope.Rope text) @trusted {
	const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*engine.store, file);
	const path = source is null ? "document.doir" : doir.core.strings.text(strings, source.path);
	immutable total = fp.rope.size(text);
	auto flat = fp.rope.text(text, 0, total);
	if (flat.isNull && total != 0) return false;
	scope(exit) if (!flat.isNull) fp.string.free(flat.get);
	return syncForeignFileEntry(evaluation, root, path, flat.isNull ? "" : fp.string.slice(flat.get));
}

private bool syncForeignFileEntry(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path, const(char)[] text) @trusted {
	const textCopy = fp.string.clone(text);
	if (textCopy.isNull && text.length > 0) return false;
	auto ownedText = textCopy.isNull ? fp.string.String.init : cast(fp.string.String) textCopy.get;
	foreach (ref item; fp.dynarray.slice(evaluation.files)) {
		if (fp.string.slice(item.path) != path) continue;
		fp.string.free(item.text);
		item.root = root;
		item.text = ownedText;
		return true;
	}
	const pathCopy = fp.string.clone(path);
	if (pathCopy.isNull) {
		fp.string.free(ownedText);
		return false;
	}
	auto ownedPath = cast(fp.string.String) pathCopy.get;
	if (!fp.dynarray.pushBack(evaluation.files, doir.core.evaluation.File([root], ownedPath, ownedText))) {
		fp.string.free(ownedPath);
		fp.string.free(ownedText);
		return false;
	}
	return true;
}


// --- helpers -----------------------------------------------------------------

private bool pathMatchesNormalized(const(char)[] rawPath, const(char)[] targetPath, const(char)[] wanted) {
	if (rawPath == wanted || rawPath == targetPath) return true;
	const fileNormOpt = doir.core.imports.normalizePath("", rawPath);
	if (fileNormOpt.isNull) return false;
	auto fileNorm = cast(fp.string.String) fileNormOpt.get;
	immutable matches = fp.string.slice(fileNorm) == wanted;
	fp.string.free(fileNorm);
	return matches;
}

private ecrs.registry.EntityId findEvaluatedRoot(ref const doir.build.Build build, const(char)[] importerPath, const(char)[] targetPath) {
	if (targetPath.length == 0 || targetPath == importerPath) return build.subject;
	const normOpt = doir.core.imports.normalizePath("", targetPath);
	if (normOpt.isNull) return ecrs.registry.invalidEntity;
	auto normalized = cast(fp.string.String) normOpt.get;
	scope(exit) fp.string.free(normalized);
	const wanted = fp.string.slice(normalized);
	foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files))
		if (pathMatchesNormalized(fp.string.slice(file.path), targetPath, wanted)) return file.root;
	foreach (ref imported; fp.dynarray.slice(build.semantics.evaluation.imports))
		if (pathMatchesNormalized(fp.string.slice(imported.path), targetPath, wanted)) return imported.root;
	return ecrs.registry.invalidEntity;
}

// Walks `Block` children from `root` along a dotted `symbolPath` (used for span-free cached `.bin.doir` roots).
private ecrs.registry.EntityId findByDottedPath(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, const(char)[] symbolPath) {
	ecrs.registry.EntityId current = root;
	const(char)[] rest = symbolPath;
	while (rest.length > 0 && current != ecrs.registry.invalidEntity) {
		immutable dot = fp.string.find(rest, '.');
		const segment = dot == fp.pointer.notFound ? rest : rest[0 .. dot];
		rest = dot == fp.pointer.notFound ? null : rest[dot + 1 .. $];
		ecrs.registry.EntityId blockEntity = current;
		if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, blockEntity))
			if (alias_.target != ecrs.registry.invalidEntity) blockEntity = alias_.target;
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
		if (block is null) return ecrs.registry.invalidEntity;
		ecrs.registry.EntityId matched = ecrs.registry.invalidEntity;
		foreach (child; fp.dynarray.slice(block.related)) {
			const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, child);
			if (named !is null && doir.core.strings.text(strings, named.value) == segment) {
				matched = child;
				break;
			}
		}
		current = matched;
	}
	return current;
}

// Appends evaluated type, modifiers at `at`, and comptime integer value of `declaration` to `out_`; false on refusal.
private bool appendFromEvaluation(ref doir.core.evaluation.Evaluation evaluation, ref ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, ecrs.registry.EntityId declaration, size_t at, ref fp.string.String out_) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, declaration);
	if (declared is null) return true;
	immutable type = doir.core.types.through(store, declared.type);
	if (!fp.string.append(out_, "\n\n---\n\ntype: `", nameOf(store, strings, type), "`")) return false;
	// A binding of `type` stands for the type it names, whose modifiers are those set above the hovered line.
	immutable named = doir.core.types.through(store, declaration);
	if (type == doir.core.resolution.builtinNamed(evaluation, "type") && doir.core.types.shapeOf(store, named) != doir.core.types.Shape.none) {
		immutable pos = root == ecrs.registry.invalidEntity ? doir.core.positions.end : positionAt(store, root, at);
		immutable flags = doir.core.types.flagsAt(evaluation, named, pos);
		if (!fp.string.append(out_, "\n\nmodifiers here: ") || !appendModifiers(flags, out_)) return false;
	}
	const folded = doir.core.folding.valueOf(evaluation, declaration);
	if (folded.isNull || folded.get.kind != doir.core.components.semantics.ComptimeKind.integer) return true;
	return fp.string.append(out_, "\n\nvalue: `", folded.get.bits, "`");
}

// Whether `root` overrides backends, pastes files, uses language blocks, or builds tower levels (ignoring plain `std.import`).
private bool needsStandaloneTowerBuild(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, const fp.rope.Rope text) {
	if (fp.rope.size(text) > 0) {
		immutable firstEnd = fp.rope.lineEnd(text, 0);
		auto firstLine = fp.rope.text(text, 0, firstEnd);
		if (!firstLine.isNull) {
			scope(exit) fp.string.free(firstLine.get);
			const line = fp.string.slice(firstLine.get);
			if (fp.string.startsWith(line, "//") && fp.string.find(line, "backends:") != fp.pointer.notFound) return true;
		}
	}
	alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 2);
	foreach (entity; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(&store), root)) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(store, entity)) return true;
		const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity);
		if (call is null) continue;
		const callee = doir.core.strings.text(strings, call.name);
		if (callee == "compiler.paste_file" || fp.string.startsWith(callee, "compiler.levels.")) return true;
	}
	return false;
}

// Whether `root` overrides the backends file, pastes files, imports modules, or builds tower levels, requiring an isolated build instead of the shared base.
private bool needsStandaloneBuild(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId root, const fp.rope.Rope text) {
	if (fp.rope.size(text) > 0) {
		immutable firstEnd = fp.rope.lineEnd(text, 0);
		auto firstLine = fp.rope.text(text, 0, firstEnd);
		if (!firstLine.isNull) {
			scope(exit) fp.string.free(firstLine.get);
			const line = fp.string.slice(firstLine.get);
			if (fp.string.startsWith(line, "//") && fp.string.find(line, "backends:") != fp.pointer.notFound) return true;
		}
	}
	alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 2);
	foreach (entity; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(&store), root)) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(store, entity)) return true;
		const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(store, entity);
		if (call is null) continue;
		const callee = doir.core.strings.text(strings, call.name);
		if (callee == "compiler.paste_file" || callee == "std.import" || fp.string.startsWith(callee, "compiler.levels.")) return true;
	}
	return false;
}

// The name of `type`, or a phrase for one with none.
private const(char)[] nameOf(ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, ecrs.registry.EntityId type) {
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, type);
	return named is null ? "an unnamed type" : doir.core.strings.text(strings, named.value);
}

// The declaration of `subject`'s file whose text starts at byte `start`, at any depth; invalid if none does.
// bounded: the file's nesting, which `IL-Nest` limits
private ecrs.registry.EntityId startingAt(ref const ecrs.context.Context store, ecrs.registry.EntityId subject, ecrs.registry.EntityId parent, size_t start) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const range = doir.core.locations.rootRange(store, entry);
		if (range.isNull || range.get.root != subject || range.get.start > start || range.get.end <= start) continue;
		if (range.get.start == start) return entry;
		return startingAt(store, subject, entry, start);
	}
	return ecrs.registry.invalidEntity;
}

// The lexical position of the innermost declaration holding byte `at`, or the end of the file if none does.
private doir.core.positions.Position positionAt(ref const ecrs.context.Context store, ecrs.registry.EntityId root, size_t at) {
	auto position = doir.core.positions.end;
	ecrs.registry.EntityId parent = root;
	foreach (depth; 0 .. doir.core.locations.maxClimb) {
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, parent);
		if (block is null) break;
		ecrs.registry.EntityId inner = ecrs.registry.invalidEntity;
		foreach (entry; fp.dynarray.slice(block.related)) {
			const range = doir.core.locations.rootRange(store, entry);
			if (range.isNull || range.get.root != root || range.get.start > at || range.get.end <= at) continue;
			inner = entry;
			break;
		}
		if (inner == ecrs.registry.invalidEntity) break;
		const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(store, inner);
		if (key !is null) position = key.at;
		parent = inner;
	}
	return position;
}

@system unittest { // shared workspace evaluates base levels once; editing one declaration or deleting a modifier updates hover incrementally
	static import doir.semantics;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;

	enum initial = "unary_t : type = (v: std.u8) -> std.u8\n_ : type = std.types.never_comptime(unary_t)\nafter : type = unary_t\nx : std.u8 = 5\ny : _ = std.copy(std.u8, x)\n";
	immutable file = doir.source.addFile(engine, strings, "t.doir");
	assert(doir.source.commit(engine, strings, file, initial) == 0, "initial document commits");
	immutable root = doir.source.rootOf(engine, file);
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related);
	immutable unaryDecl = entries[0], xDecl = entries[3], yDecl = entries[4];
	immutable afterByte = doir.core.locations.rootRange(store, entries[2]).get.start;

	Workspace workspace;
	scope(exit) free(workspace);
	fp.string.String out_;
	scope(exit) fp.string.free(out_);
	assert(describeIn(workspace, engine, strings, doir.build.Prelude.init, file, unaryDecl, 0, afterByte, out_), "first hover succeeds");
	assert(fp.string.contains(fp.string.slice(out_), "modifiers here: never_comptime"), "modifier shows below never_comptime");

	// Second hover without an edit re-runs zero Evaluate queries.
	immutable beforeSecond = doir.semantics.runs;
	fp.string.free(out_);
	assert(describeIn(workspace, engine, strings, doir.build.Prelude.init, file, yDecl, 0, 0, out_), "second hover succeeds");
	assert(fp.string.contains(fp.string.slice(out_), "type: `u8`"), "deduced type shows");
	assert(doir.semantics.runs == beforeSecond, "cached hover runs zero evaluations");

	// Editing x re-runs only x and its reader y, not std/mizu or unary_t.
	enum edited = "unary_t : type = (v: std.u8) -> std.u8\n_ : type = std.types.never_comptime(unary_t)\nafter : type = unary_t\nx : std.u8 = 7\ny : _ = std.copy(std.u8, x)\n";
	assert(doir.source.commit(engine, strings, file, edited) == 0, "edited document commits");
	immutable beforeEdit = doir.semantics.runs;
	fp.string.free(out_);
	assert(describeIn(workspace, engine, strings, doir.build.Prelude.init, file, xDecl, 0, 0, out_), "hover after edit succeeds");
	assert(fp.string.contains(fp.string.slice(out_), "value: `7`"), "hover shows updated comptime value");
	assert(doir.semantics.runs - beforeEdit <= 3, "only the edited declaration and its readers re-ran");

	// Deleting the modifier line strips never_comptime on the next hover.
	enum removedMod = "unary_t : type = (v: std.u8) -> std.u8\nafter : type = unary_t\nx : std.u8 = 7\ny : _ = std.copy(std.u8, x)\n";
	assert(doir.source.commit(engine, strings, file, removedMod) == 0, "document without modifier commits");
	immutable afterRemovedByte = doir.core.locations.rootRange(store, ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[1]).get.start;
	fp.string.free(out_);
	assert(describeIn(workspace, engine, strings, doir.build.Prelude.init, file, unaryDecl, 0, afterRemovedByte, out_), "hover after deleting modifier succeeds");
	assert(fp.string.contains(fp.string.slice(out_), "modifiers here: none"), "deleting the modifier cleared never_comptime");
}
