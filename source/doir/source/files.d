/// Source file entities, text storage, syntax error reporting, and structural invariant checks.
module doir.source.files;

static import bc.threadpool;
static import diagnose;
static import doir.components.query;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import doir.engine.locations;
static import doir.parser;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
static import ecrs.tree;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.tree;
static import std.algorithm.sorting;
static import std.typecons;

version(unittest) static import doir.core.parse;
version(unittest) static import fp.io;
version(unittest) static import fp.lifecycle;
version(unittest) static import fp.testing;


@nogc nothrow:


// --- files -------------------------------------------------------------------

/// A new input entity for the file at `path`, with no text until its first `commit`.
///
/// Returns `ecrs.registry.invalidEntity` if allocation fails, leaving the store as it was.
/// No store transaction may be open: it runs in one of its own.
///
/// Params:
///   engine = Input `engine`.
///   strings = Input `strings`.
///   path = Input `path`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import doir.components.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.imports;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(store, file).path) == "a.doir");
/// ---
ecrs.registry.EntityId addFile(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const(char)[] path) {
	// Pre-compile the singleton libparse DOIR grammar before allocation-limited commit regions.
	cast(void) doir.parser.warmDoirGrammar();
	// Index lists run to an entity's highest component id, so what most parsed entities hold, `ReadBy` included, takes the lowest ids; refused registration repeats later.
	static foreach (C; imported!"std.meta".AliasSeq!(
		doir.components.query.ChangedAt, doir.components.query.ReadBy,
		doir.core.components.source.SourceSpan, doir.core.components.ast.Parent,
		doir.core.components.ast.LookupTypeOf, doir.core.components.ast.Name,
		doir.core.components.source.LexicalPosition, doir.components.source.SyntaxHash,
		doir.core.components.ast.Flags, doir.components.source.PathHash,
		doir.core.components.ast.LookupCall, doir.core.components.ast.LookupFunctionInputs,
		doir.core.components.ast.TypeDefinition, doir.core.components.ast.FunctionInputs,
		doir.core.components.ast.LookupFunctionReturn, doir.components.source.ParsedParts,
		doir.core.components.ast.Block, doir.core.components.ast.TypeOf,
	))
		cast(void) ecrs.registry.componentId!C();
	immutable id = doir.core.strings.intern(strings, path);
	if (id == doir.core.strings.refused) return ecrs.registry.invalidEntity;
	// A transaction, because removing the entity after a refusal would still leave its id on the freelist.
	ecrs.context.beginTransaction(*engine.store);
	immutable entity = ecrs.context.addEntity(*engine.store);
	if (entity != ecrs.registry.invalidEntity && ecrs.context.setComponent!(doir.components.source.SourceFile)(*engine.store, entity, doir.components.source.SourceFile(id))) {
		ecrs.context.commitTransaction(*engine.store);
		assert(ecrs.context.getComponent!(doir.components.source.SourceFile)(*engine.store, entity).path == id, "a file that forgot its path");
		return entity;
	}
	ecrs.context.rollbackTransaction(*engine.store);
	assert(!ecrs.context.inTransaction(*engine.store), "a refused add left its transaction open");
	return ecrs.registry.invalidEntity;
}

/// A file's declarations as a tree for `fp.tree`: a block's children are its `Block` entries, each naming it as its `Parent` (`WF-Par`).
/// Its depth bound is that of every tree a commit builds, `doir.core.limits.maxNesting` blocks below the root (`IL-Nest`).
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import fp.tree;
/// static import doir.core.builders;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto root = doir.core.builders.createRoot(store);
/// cast(void) doir.core.builders.pushDeclaration(root, doir.core.strings.unnamed);
/// assert(fp.tree.count(BlockTree(&store), root.block).get == 2);
/// assert(fp.tree.validateInvariants(BlockTree(&store), root.block));
/// ---
alias BlockTree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 2, doir.core.components.ast.Parent);

/// `file`'s root block, or `ecrs.registry.invalidEntity` before its first commit.
///
/// Params:
///   engine = Input `engine`.
///   file = Input `file`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// import doir.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(rootOf(engine, file) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId rootOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file) {
	assert(file != ecrs.registry.invalidEntity, "the root of no file");
	auto root = ecrs.context.findComponent!(doir.components.source.FileRoot)(*engine.store, file);
	assert(root is null || root.root != file, "a file that is its own root");
	return root is null ? ecrs.registry.invalidEntity : root.root;
}

/// `file`'s text as of its last commit, borrowed: it stays valid until the next commit of `file`, and `fp.rope.share` keeps it longer.
/// Empty before the first commit.
///
/// Params:
///   engine = Input `engine`.
///   file = Input `file`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// static import fp.rope;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// cast(void) commit(engine, strings, file, "x : T\n");
/// assert(fp.rope.equal(textOf(engine, file), "x : T\n"));
/// ---
const(fp.rope.Rope) textOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file) {
	auto source = ecrs.context.findComponent!(doir.components.source.SourceText)(*engine.store, file);
	return source is null ? fp.rope.Rope.init : source.text;
}



// Where `holder`'s span starts in `file`, or `fp.pointer.notFound` if it is not in `file`.
private size_t startIn(ref ecrs.context.Context store, ecrs.registry.EntityId holder, ecrs.registry.EntityId file) {
	assert(holder != ecrs.registry.invalidEntity, "locating no holder, or in no file");
	assert(file != ecrs.registry.invalidEntity, "locating no holder, or in no file");
	auto found = doir.engine.locations.fileRange(store, holder);
	if (found.isNull || found.get.file != file) return fp.pointer.notFound;
	return found.get.bytes.startByte;
}

/// The number of syntax errors in `file` as of its last commit.
/// It cannot fail.
///
/// Params:
///   engine = Input `engine`.
///   file = Input `file`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// cast(void) commit(engine, strings, file, "ns : namespace = {\n\tx : = 1\n}\ny : = 2\n");
/// assert(syntaxErrorCount(engine, file) == 2);
/// ---
size_t syntaxErrorCount(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file) {
	immutable id = ecrs.registry.componentId!(doir.core.components.source.SyntaxErrors)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *engine.store, id);
	if (storage is null) return 0;
	size_t count = 0;
	foreach (holder; ecrs.storage.slotOwnersOf(*storage))
		if (holder != ecrs.registry.invalidEntity && startIn(*engine.store, holder, file) != fp.pointer.notFound)
			count += fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(*engine.store, holder).errors);
	return count;
}

/// Internal helper shared within this package.
package(doir.source) struct LocatedError {
	size_t at; // in the file
	size_t start; // the holder's start in the file
	size_t order; // among the holder's errors
	const(doir.core.components.source.StoredError)* error;
}

/// Whether `first` reports before `second`: by offset, then by holder, then in the holder's own order.
package(doir.source) bool foundBefore(ref const LocatedError first, ref const LocatedError second) {
	assert(first.at >= first.start, "an error before the holder it belongs to");
	assert(second.at >= second.start, "an error before the holder it belongs to");
	if (first.at != second.at) return first.at < second.at;
	if (first.start != second.start) return first.start < second.start;
	return first.order < second.order;
}

// Builds diagnostic `d` for `found` in `file` (location, hint, fixes, missing closer); false on refusal.
private bool describeFound(ref ecrs.context.Context store, ecrs.registry.EntityId file, const(char)[] path, ref const LocatedError found, ref diagnose.Diagnostic diagnostic) {
	diagnostic.kind = diagnose.Kind.error;
	immutable at = doir.engine.locations.lineColumnAt(store, file, found.at);
	if (at.isNull) return false;
	diagnostic.location = diagnose.Location(diagnose.LineColumnRange(path, at.get, at.get));
	diagnostic.message = fp.string.clone(fp.string.slice(found.error.message)).get(fp.string.String.init);
	diagnostic.note = fp.string.clone(fp.string.slice(found.error.note)).get(fp.string.String.init);
	if (diagnostic.message.isNull || diagnostic.note.isNull) return false;
	auto fix = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(null, at.get, at.get)), diagnose.Ansi.magenta, fp.string.clone(fp.string.slice(found.error.hint)).get(fp.string.String.init));
	if (fix.message.isNull) return false;
	if (!fp.dynarray.pushBack(diagnostic.annotations, fix)) return false;
	const fixes = found.error.fixes.items[0 .. found.error.fixes.length];
	foreach (ref fileEntity; fixes) {
		immutable from = doir.engine.locations.lineColumnAt(store, file, found.at + fileEntity.from), to = doir.engine.locations.lineColumnAt(store, file, found.at + fileEntity.to);
		if (from.isNull || to.isNull) return false;
		auto made = diagnose.Diagnostic.Fix(
			diagnose.Location(diagnose.LineColumnRange(null, from.get, to.get)),
			(fileEntity.title !is null ? fp.string.clone(fileEntity.title) : fp.string.joined(fileEntity.from == fileEntity.to ? "Insert `" : "Replace with `", fileEntity.text, "`")).get(fp.string.String.init),
			fp.string.joined(fileEntity.spaceBefore ? " " : "", fileEntity.text, fileEntity.spaceAfter ? " " : "").get(fp.string.String.init),
			fixes.length == 1,
		);
		// A removal's replacement is empty, which `joined` returns as null, so only a non-empty one can have been refused.
		if (made.title.isNull || (made.replacement.isNull && fileEntity.text.length != 0)) {
			fp.string.free(made.title);
			fp.string.free(made.replacement);
			return false;
		}
		if (!fp.dynarray.pushBack(diagnostic.fixes, made)) return false;
	}
	assert(fp.dynarray.size(diagnostic.fixes) == fixes.length, "a diagnostic with another number of fixes than its error");
	if (found.error.opening == doir.core.components.source.noOpening) return true;
	assert(found.start + found.error.opening <= found.at, "an opening bracket after the error it leaves unclosed");
	immutable open = doir.engine.locations.lineColumnAt(store, file, found.start + found.error.opening);
	if (open.isNull) return false;
	auto opened = diagnose.Diagnostic.Annotation(diagnose.Location(diagnose.LineColumnRange(null, open.get, open.get)), diagnose.Ansi.magenta, fp.string.clone("opened here").get(fp.string.String.init));
	if (opened.message.isNull) return false;
	return fp.dynarray.pushBack(diagnostic.annotations, opened);
}

/// Pushes a diagnostic to `manager` for each syntax error in `file` as of its last commit, in source order: at the error, with the parser's hint saying how to fix it, and at the bracket a missing closer would close, closing with the parser's explanation for someone new to DOIR.
/// The caller registers the file's text with `manager` (`diagnose.addSource`) for them to print with context.
///
/// Returns false if allocation fails, leaving `manager` as it was.
///
/// Params:
///   engine = Input `engine`.
///   file = Input `file`.
///   manager = Input `manager`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import diagnose;
/// static import doir.core.strings;
/// static import doir.query;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// immutable file = addFile(engine, strings, "a.doir");
/// cast(void) commit(engine, strings, file, "x : = 1\n");
/// assert(reportSyntaxErrors(engine, file, manager));
/// assert(fp.dynarray.size(manager.diagnostics) == 1);
/// ---
bool reportSyntaxErrors(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, ref diagnose.Manager manager) @trusted {
	auto store = engine.store;
	immutable id = ecrs.registry.componentId!(doir.core.components.source.SyntaxErrors)();
	auto storage = id == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, id);
	if (storage is null) return true;
	fp.dynarray.DynamicArray!LocatedError found;
	fp.dynarray.DynamicArray!(diagnose.Diagnostic) made;
	scope(exit) {
		fp.dynarray.free(found);
		fp.dynarray.free(made);
	}
	foreach (holder; ecrs.storage.slotOwnersOf(*storage)) {
		if (holder == ecrs.registry.invalidEntity) continue;
		immutable start = startIn(*store, holder, file);
		if (start == fp.pointer.notFound) continue;
		foreach (i, ref error; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(*store, holder).errors))
			if (!fp.dynarray.pushBack(found, LocatedError(start + error.at, start, i, &error))) return false;
	}
	immutable count = fp.dynarray.size(found);
	if (count == 0) return true;
	std.algorithm.sorting.sort!foundBefore(found[0 .. count]);
	assert(count == syntaxErrorCount(engine, file), "reporting another number of errors than the file holds");
	const path = ecrs.context.getComponent!(doir.components.source.SourceText)(*store, file).path;
	foreach (ref fileEntity; fp.dynarray.slice(found)) {
		diagnose.Diagnostic diagnostic;
		if (!describeFound(*store, file, path, fileEntity, diagnostic)) {
			diagnose.free(diagnostic);
			return false;
		}
		if (!fp.dynarray.pushBack(made, diagnostic)) return false;
	}
	// Pushing cannot be undone, so the room for every diagnostic is made first.
	if (!fp.dynarray.reserve(manager.diagnostics, fp.dynarray.size(manager.diagnostics) + count)) return false;
	immutable before = fp.dynarray.size(manager.diagnostics);
	foreach (ref diagnostic; fp.dynarray.slice(made)) {
		cast(void) diagnose.push(manager, diagnostic); // reserved above
		diagnostic = diagnose.Diagnostic.init;
	}
	assert(fp.dynarray.size(manager.diagnostics) == before + count, "a reserved push that was refused");
	fp.dynarray.clear(made);
	return true;
}

// Whether the entries of `root`'s blocks, its span `length` bytes long, keep `validateInvariants`'s rules.
private bool auditBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId root, size_t length) {
	// For each open block: its span's length, and where its last entry so far ends.
	size_t[BlockTree.maxDepth + 1] lengths = void, ends = void;
	lengths[0] = length;
	ends[0] = 0;
	auto walk = fp.tree.walk(BlockTree(&store), root);
	foreach (step; walk) {
		if (step.event != fp.tree.Event.enter || step.depth == 0) continue;
		immutable outer = step.depth - 1;
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, step.index);
		const span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(store, step.index);
		if (parent is null || parent.related[0] != fp.tree.openAt(walk, outer) || span is null || !ecrs.context.hasComponent!(doir.components.source.SyntaxHash)(store, step.index)) return false;
		if (span.offset < ends[outer] || span.offset + span.length > lengths[outer]) return false;
		ends[outer] = span.offset + span.length;
		lengths[step.depth] = span.length;
		ends[step.depth] = 0;
	}
	return walk.status == fp.tree.Status.ok;
}

/// Whether `file`'s tree keeps the rules a commit writes it by: its root's span is the whole text; each block's entries name it as their `Parent` (`WF-Par`), have a `SyntaxHash`, and have spans inside the block's, in source order without overlapping.
/// True for a file never committed.
/// Every commit asserts it, refused ones included.
///
/// Params:
///   engine = Input `engine`.
///   file = Input `file`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(validateInvariants(engine, file));
/// assert(commit(engine, strings, file, "n : namespace = {\n\tx : T = 1\n}\n") == 0);
/// assert(validateInvariants(engine, file));
/// static import doir.core.components.source;
/// ecrs.context.getForWriting!(doir.core.components.source.SourceSpan)(store, rootOf(engine, file)).length += 1;
/// assert(!validateInvariants(engine, file));
/// ---
bool validateInvariants(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file) {
	immutable root = rootOf(engine, file);
	if (root == ecrs.registry.invalidEntity) return true;
	auto span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*engine.store, root);
	immutable length = fp.rope.size(textOf(engine, file));
	return span !is null && span.offset == 0 && span.length == length && auditBlock(*engine.store, root, length);
}

