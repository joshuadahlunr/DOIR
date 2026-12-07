/// Source locations (`roadmap.md` Phase 2): every parsed entity's `SourceSpan`, relative to its parent's start, and the `SourceAnnotation` a declaration's `<file:line:column>` writes (`AT-Source`), which overrides it.
/// Absolute locations are not stored: `locate` derives one on demand by adding the spans up the `Parent` chain to a file's root block, so moving text rewrites only the spans of what moved.
///
/// Spans are untracked: no query records a dependency on them, and a diagnostic names the entity it is about, its location resolved only when it is reported.
/// The components are in `doir.components.source` and `doir.core.components.source`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.components.source;
/// static import doir.core.components.source;
/// static import ecrs.context;
/// static import fp.rope;
/// static import diagnose;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable file = ecrs.context.addEntity(store), root = ecrs.context.addEntity(store), entity = ecrs.context.addEntity(store);
/// assert(ecrs.context.setComponent!(doir.components.source.SourceText)(store, file, doir.components.source.SourceText("f.doir", fp.rope.create("a : T\nb : T\n").get)));
/// ecrs.context.addComponent!(doir.components.source.InFile)(store, root).file = file;
/// *ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, 12);
/// ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, entity).parent = root;
/// *ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, entity) = doir.core.components.source.SourceSpan(6, 5);
/// const where = locate(store, entity).get;
/// assert(where.start == diagnose.LineColumn(2, 1));
/// assert(where.end == diagnose.LineColumn(2, 6));
/// ---
module doir.engine.locations;

static import diagnose;
static import doir.components.query;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.locations;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.rope;
static import std.typecons;

@nogc nothrow:


// --- queries -----------------------------------------------------------------

private enum size_t maxHops = 64;

/// The line and column of byte `at` in `file`'s text, found through the lines the text keeps (`fp.rope`).
/// `at` may be the text's length.
///
/// Returns null if `file` has no text.
///
/// Params:
///   store = Input `store`.
///   file = Input `file`.
///   at = Input `at`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import doir.components.source;
/// static import fp.rope;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable file = ecrs.context.addEntity(store);
/// assert(ecrs.context.setComponent!(doir.components.source.SourceText)(store, file, doir.components.source.SourceText("f.doir", fp.rope.create("a\nbc\n").get)));
/// assert(lineColumnAt(store, file, 3).get == imported!"diagnose".LineColumn(2, 2));
/// ---
std.typecons.Nullable!(diagnose.LineColumn) lineColumnAt(ref ecrs.context.Context store, ecrs.registry.EntityId file, size_t at) {
	auto source = ecrs.context.findComponent!(doir.components.source.SourceText)(store, file);
	if (source is null) return typeof(return).init;
	immutable line = fp.rope.lineOf(source.text, at);
	return typeof(return)(diagnose.LineColumn(line + 1, at - fp.rope.lineStart(source.text, line) + 1));
}

/// A byte range of a file, as `fileRange` finds it.
struct FileBytes {
	mixin ecrs.relation.Relates!"file";
	diagnose.ByteRange bytes; /// The range, the file named by its path.
}

/// The file and byte range of `entity`'s own span, its spans added up the `Parent` chain to its file's root block.
/// Returns null if `entity` has no span or its chain reaches no file.
///
/// Params:
///   store = Input `store`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(fileRange(store, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!FileBytes fileRange(ref ecrs.context.Context store, ecrs.registry.EntityId entity) {
	auto found = doir.core.locations.rootRange(store, entity);
	if (found.isNull) return typeof(return).init;
	auto root = ecrs.context.findComponent!(doir.components.source.InFile)(store, found.get.root);
	if (root is null) return typeof(return).init;
	auto source = ecrs.context.findComponent!(doir.components.source.SourceText)(store, root.file);
	if (source is null) return typeof(return).init;
	FileBytes out_;
	out_.file = root.file;
	out_.bytes = diagnose.ByteRange(source.path, found.get.start, found.get.end);
	return typeof(return)(out_);
}

/// The location a diagnostic about `entity` reports: its `SourceAnnotation`, else its span's lines and columns, else, for an entity without a span, that of the entity it was derived from (`Provenance`) or of its `Parent`.
/// Returns null if none is found.
///
/// Params:
///   store = Input `store`.
///   entity = Input `entity`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import diagnose;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(locate(store, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!(diagnose.LineColumnRange) locate(ref ecrs.context.Context store, ecrs.registry.EntityId entity) {
	foreach (hop; 0 .. maxHops) {
		if (entity == ecrs.registry.invalidEntity) return typeof(return).init;
		if (auto annotation = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(store, entity)) return typeof(return)(annotation.location);
		if (ecrs.context.hasComponent!(doir.core.components.source.SourceSpan)(store, entity)) {
			auto found = fileRange(store, entity);
			if (found.isNull) return typeof(return).init;
			auto start = lineColumnAt(store, found.get.file, found.get.bytes.startByte);
			if (start.isNull) return typeof(return).init;
			auto end = lineColumnAt(store, found.get.file, found.get.bytes.endByte);
			if (end.isNull) return typeof(return).init;
			return typeof(return)(diagnose.LineColumnRange(found.get.bytes.file, start.get, end.get));
		}
		if (auto provenance = ecrs.context.findComponent!(doir.components.query.Provenance)(store, entity)) entity = provenance.origin;
		else if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, entity)) entity = parent.parent;
		else return typeof(return).init;
	}
	return typeof(return).init;
}


@system unittest { // spans add up to the file; annotations win; derived entities and parts report where they came from
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable file = ecrs.context.addEntity(store), root = ecrs.context.addEntity(store);
	immutable ns = ecrs.context.addEntity(store), declared = ecrs.context.addEntity(store), annotated = ecrs.context.addEntity(store);
	immutable derived = ecrs.context.addEntity(store), part = ecrs.context.addEntity(store);
	static immutable text = "ns : namespace = {\n\tx : T = 1\n\ty : T = 2\n}\n";
	assert(ecrs.context.setComponent!(doir.components.source.SourceText)(store, file, doir.components.source.SourceText("a.doir", fp.rope.create(text).get)), "ecrs.context.setComponent!(doir.components.source.SourceT...");
	ecrs.context.addComponent!(doir.components.source.InFile)(store, root).file = file;
	*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, cast(uint) text.length);
	void place(ecrs.registry.EntityId entity, ecrs.registry.EntityId parent, uint offset, uint length) {
		ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, entity).parent = parent;
		*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, entity) = doir.core.components.source.SourceSpan(offset, length);
	}
	place(ns, root, 0, cast(uint) text.length - 1);
	place(declared, ns, 20, 9);
	place(annotated, ns, 31, 9);
	ecrs.context.addComponent!(doir.core.components.source.SourceAnnotation)(store, annotated).location = diagnose.LineColumnRange("gen", diagnose.LineColumn(9, 2), diagnose.LineColumn(9, 2));
	ecrs.context.addComponent!(doir.components.query.Provenance)(store, derived).origin = declared;
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, part).parent = annotated;

	const found = fileRange(store, declared).get;
	assert(text[found.bytes.startByte .. found.bytes.endByte] == "x : T = 1", "text[found.bytes.startByte .. found.bytes.endByte] == \"x ...");
	assert(found.bytes.file == "a.doir", "found.bytes.file == \"a.doir\"");
	assert(found.file == file, "found.file == file");
	assert(locate(store, declared).get.start == diagnose.LineColumn(2, 2), "locate(store, declared).get.start == diagnose.LineColumn(...");
	assert(locate(store, declared).get.end == diagnose.LineColumn(2, 11), "locate(store, declared).get.end == diagnose.LineColumn(2,...");
	assert(locate(store, annotated).get.file == "gen", "locate(store, annotated).get.file == \"gen\"");
	assert(locate(store, annotated).get.start.line == 9, "locate(store, annotated).get.start.line == 9");
	assert(locate(store, derived).get.start.line == 2, "locate(store, derived).get.start.line == 2");
	assert(locate(store, part).get.file == "gen", "locate(store, part).get.file == \"gen\"");
	assert(locate(store, ecrs.registry.invalidEntity).isNull, "locate(store, ecrs.registry.invalidEntity).isNull");

	// A loop of origins with no location gives up after `maxHops` rather than spinning.
	immutable loopA = ecrs.context.addEntity(store), loopB = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.components.query.Provenance)(store, loopA).origin = loopB;
	ecrs.context.addComponent!(doir.components.query.Provenance)(store, loopB).origin = loopA;
	assert(locate(store, loopA).isNull, "locate(store, loopA).isNull");

	// New text brings its own lines.
	static immutable moved = "\n\n" ~ text;
	assert(ecrs.context.setComponent!(doir.components.source.SourceText)(store, file, doir.components.source.SourceText("a.doir", fp.rope.create(moved).get)), "ecrs.context.setComponent!(doir.components.source.SourceT...");
	ecrs.context.getForWriting!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, cast(uint) moved.length);
	ecrs.context.getForWriting!(doir.core.components.source.SourceSpan)(store, ns).offset = 2;
	assert(locate(store, declared).get.start == diagnose.LineColumn(4, 2), "locate(store, declared).get.start == diagnose.LineColumn(...");

	static immutable crText = "a\rbc\r";
	immutable crFile = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.components.source.SourceText)(store, crFile, doir.components.source.SourceText("cr.doir", fp.rope.create(crText).get)), "ecrs.context.setComponent!(doir.components.source.SourceT...");
	assert(lineColumnAt(store, crFile, 0).get == diagnose.LineColumn(1, 1), "lineColumnAt(store, crFile, 0).get == diagnose.LineColumn...");
	assert(lineColumnAt(store, crFile, 2).get == diagnose.LineColumn(2, 1), "lineColumnAt(store, crFile, 2).get == diagnose.LineColumn...");
	assert(lineColumnAt(store, crFile, 3).get == diagnose.LineColumn(2, 2), "lineColumnAt(store, crFile, 3).get == diagnose.LineColumn...");
	assert(lineColumnAt(store, crFile, 5).get == diagnose.LineColumn(3, 1), "lineColumnAt(store, crFile, 5).get == diagnose.LineColumn...");
}
