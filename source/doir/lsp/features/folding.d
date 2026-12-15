/// Folding ranges for the language server (`roadmap.md` Phase 3): each block over several lines, from `Block` and `SourceSpan`, and the comments, which are trivia, by a lexing pass.
module doir.lsp.features.folding;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.syntax.lexer;
static import doir.lsp.positions;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.rope;
static import fp.string;
static import fp.tree;
static import parse.editor;

@nogc nothrow:

// Appends to `ranges` the folding ranges of the blocks under `root` that span several lines.
private void foldings(ref doir.lsp.session.Session session, bc.json.Value ranges, const fp.rope.Rope text, ecrs.registry.EntityId root) {
	// Each open declaration's first byte; a span's offset is from its block's.
	size_t[doir.source.BlockTree.maxDepth + 1] starts = void;
	starts[0] = 0;
	auto walk = fp.tree.walk(doir.source.BlockTree(session.engine.store), root);
	foreach (step; walk) {
		if (step.event != fp.tree.Event.enter || step.depth == 0) continue;
		const spanPtr = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, step.index);
		immutable span = spanPtr is null ? doir.core.components.source.SourceSpan(0, 0) : *spanPtr;
		immutable start = starts[step.depth] = starts[step.depth - 1] + span.offset;
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*session.engine.store, step.index)) continue;
		immutable first = doir.lsp.positions.positionOf(text, session.encoding, start).line;
		immutable last = doir.lsp.positions.positionOf(text, session.encoding, start + span.length).line;
		if (last > first) {
			auto range = bc.json.appendObject(ranges);
			bc.json.set(range, "startLine", first);
			bc.json.set(range, "endLine", last);
		}
	}
	assert(walk.status == fp.tree.Status.ok, "blocks nested deeper than a commit builds (IL-Nest)");
}

// Appends to `ranges` a folding range of kind `comment` from line `first` to `last`, if they differ.
private void commentFolding(bc.json.Value ranges, size_t first, size_t last) {
	if (last <= first) return;
	auto range = bc.json.appendObject(ranges);
	bc.json.set(range, "startLine", first);
	bc.json.set(range, "endLine", last);
	bc.json.set(range, "kind", "comment");
}

// Appends to `ranges` folds for `text`'s comments, which the store lacks: runs of line-comment lines and multi-line block comments.
// False on refusal.
private bool commentFoldings(bc.json.Value ranges, const fp.rope.Rope text) {
	immutable length = fp.rope.size(text);
	auto bytes = fp.rope.text(text, 0, length).get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	if (bytes.isNull) return length == 0;
	auto source = fp.string.slice(bytes);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	size_t line = 0, runStart = 0, runEnd = 0;
	bool blank = true, inRun = false; // whether the line has only whitespace so far, and whether a run of comment lines is open
	while (cursor.at < source.length) {
		immutable lexed = doir.core.syntax.lexer.next(cursor);
		const token = doir.core.syntax.lexer.text(lexed, source);
		switch (lexed.kind) with (doir.core.syntax.lexer.TokenKind) {
			case whitespace: continue;
			case newline:
				++line;
				blank = true;
				continue;
			case lineComment:
				if (blank && inRun && runEnd + 1 == line) runEnd = line;
				else if (blank) {
					if (inRun) commentFolding(ranges, runStart, runEnd);
					runStart = runEnd = line;
					inRun = true;
				}
				blank = false;
				continue;
			default: break;
		}
		blank = false;
		size_t lines = 0;
		foreach (character; token) lines += character == '\n';
		if (lexed.kind == doir.core.syntax.lexer.TokenKind.longComment) commentFolding(ranges, line, line + lines);
		line += lines;
	}
	if (inRun) commentFolding(ranges, runStart, runEnd);
	return true;
}

/// Answers a `textDocument/foldingRange` request with the document's blocks and comments over several lines.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "n : namespace = {\n}\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// foldingRange(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"result":[{"startLine":0,"endLine":1}]`));
/// ---
package(doir) void foldingRange(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	bc.json.Document doc;
	auto ranges = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	if (opened.foreign) {
		const grammar = doir.lsp.session.grammarOf(session, *opened);
		if (opened.hasCst && grammar !is null) {
			auto folds = parse.editor.collectFoldingRanges(*grammar, opened.cstStore, opened.cstRoot);
			scope(exit) fp.dynarray.free(folds);
			foreach (ref fold; fp.dynarray.slice(folds)) {
				if (fold.endLine <= fold.startLine) continue;
				auto range = bc.json.appendObject(ranges);
				bc.json.set(range, "startLine", fold.startLine - 1);
				bc.json.set(range, "endLine", fold.endLine - 1);
				if (fold.kind == parse.editor.FoldingKind.comment) bc.json.set(range, "kind", "comment");
			}
		}
		doir.lsp.session.send(session, doc);
		return;
	}
	foldings(session, ranges, text, doir.source.rootOf(*session.engine, opened.file));
	if (!commentFoldings(ranges, text)) {
		bc.json.free(doc);
		doir.lsp.session.respondError(session, id, -32_603, "out of memory finding the comments to fold");
		return;
	}
	doir.lsp.session.send(session, doc);
}
