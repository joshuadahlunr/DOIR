/// Semantic tokens for the language server (`roadmap.md` Phase 3), by range and for the whole file: lexed from the text as they are encoded (`doir.lsp.tokens`), not read from the store, since trivia never becomes entities.
module doir.lsp.features.semantic;

static import bc.json;
static import doir.lsp.positions;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.lsp.tokens;
static import doir.source;
static import fp.dynarray;
static import fp.rope;
static import fp.string;

@nogc nothrow:

/// Whether semantic tokens cover the entire document or only a requested range.
package(doir) enum TokenScope : ubyte {
	full, /// Highlight the whole file.
	range, /// Highlight only the requested range.
}

/// Answers a `textDocument/semanticTokens/full` request, or `…/range` when `scope_` is `TokenScope.range`.
///
/// Params:
///   session = Active LSP session.
///   parameters = JSON request parameters.
///   id = JSON request id.
///   scope_ = Whether to highlight the full document or only `parameters.range`.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// semanticTokens(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture), TokenScope.full);
/// assert(doir.lsp.session.responds(fixture, `"data":[0,0,1,`));
/// ---
package(doir) void semanticTokens(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id, TokenScope scope_) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	size_t from = 0, start = 0, end = fp.rope.size(text);
	if (scope_ == TokenScope.range) {
		auto range = parameters["range"];
		start = doir.lsp.session.offsetAt(session, range["start"], text);
		end = doir.lsp.session.offsetAt(session, range["end"], text);
		if (end < start) end = start;
		// Lexing starts where a declaration does, where the whole file's tokens start too, and reads to the end of the range's last line.
		auto enc = doir.lsp.store.enclosingAt(session, opened.file, start);
		from = enc.boundary;
		fp.dynarray.free(enc.chain);
		end = fp.rope.lineEnd(text, end);
	}
	auto copied = fp.rope.text(text, from, end);
	auto bytes = copied.get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	fp.dynarray.DynamicArray!uint data;
	scope(exit) fp.dynarray.free(data);
	immutable pos = doir.lsp.positions.positionOf(text, session.encoding, from);
	if (copied.isNull || !doir.lsp.tokens.encode(fp.string.slice(bytes), session.encoding, pos.line, pos.character, start - from, end - from, data)) {
		doir.lsp.session.respondError(session, id, -32_603, "out of memory highlighting the document");
		return;
	}
	bc.json.Document doc;
	auto numbers = bc.json.setArray(bc.json.setObject(doir.lsp.session.response(doc, id), "result"), "data");
	bc.json.appendAll(numbers, fp.dynarray.slice(data));
	doir.lsp.session.send(session, doc);
}
