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
static import fp.string.utf;
static import parse.editor;
static import parse.grammar;

@nogc nothrow:

/// Whether semantic tokens cover the entire document or only a requested range.
package(doir) enum TokenScope : ubyte {
	full, /// Highlight the whole file.
	range, /// Highlight only the requested range.
}

private uint mapSemanticKind(parse.grammar.SemanticKind kind) {
	final switch (kind) with (parse.grammar.SemanticKind) {
		case keyword: return doir.lsp.tokens.Type.keyword;
		case identifier, parameter, variable: return doir.lsp.tokens.Type.variable;
		case type: return doir.lsp.tokens.Type.type;
		case function_: return doir.lsp.tokens.Type.function_;
		case number: return doir.lsp.tokens.Type.number;
		case string_: return doir.lsp.tokens.Type.string_;
		case comment: return doir.lsp.tokens.Type.comment;
		case operator_: return doir.lsp.tokens.Type.operator;
		case none, punctuation: return uint.max;
	}
}

private void advanceCursor(const(char)[] text, doir.lsp.positions.Encoding encoding, ref size_t at, ref size_t line, ref size_t character, size_t to) {
	for (size_t i = at; i < to && i < text.length; ++i) {
		immutable unit = text[i];
		if (unit == '\r') {
			if (i + 1 < to && i + 1 < text.length && text[i + 1] == '\n') ++i;
			++line;
			character = 0;
		} else if (unit == '\n') {
			++line;
			character = 0;
		} else if (encoding == doir.lsp.positions.Encoding.utf8) ++character;
		else character += fp.string.utf.utf16Units(unit);
	}
	at = to <= text.length ? to : text.length;
}

private bool encodeForeignTokens(const(char)[] text, doir.lsp.positions.Encoding encoding, size_t start, size_t end, const(parse.editor.SemanticToken)[] tokens, ref fp.dynarray.DynamicArray!uint data) {
	size_t at = 0, line = 0, character = 0;
	size_t lastLine = 0, lastCharacter = 0;
	foreach (ref token; tokens) {
		immutable type = mapSemanticKind(token.kind);
		if (type == uint.max || token.byteLength == 0) continue;
		immutable from = token.startByte;
		immutable to = from + token.byteLength <= text.length ? from + token.byteLength : text.length;
		if (to <= start || from >= end) continue;
		if (from < at) continue;
		advanceCursor(text, encoding, at, line, character, from);
		while (at < to) {
			size_t lineEnd = at;
			while (lineEnd < to && text[lineEnd] != '\n' && text[lineEnd] != '\r') ++lineEnd;
			size_t endAt = at, endLine = line, endChar = character;
			advanceCursor(text, encoding, endAt, endLine, endChar, lineEnd);
			immutable length = endChar - character;
			if (length > 0) {
				immutable deltaLine = line - lastLine;
				immutable deltaStart = deltaLine ? character : character - lastCharacter;
				uint[5] five = [cast(uint) deltaLine, cast(uint) deltaStart, cast(uint) length, type, 0];
				if (!fp.dynarray.concatenate(data, five[])) return false;
				lastLine = line;
				lastCharacter = character;
			}
			at = endAt;
			line = endLine;
			character = endChar;
			if (lineEnd < to) {
				immutable isCrlf = text[lineEnd] == '\r' && lineEnd + 1 < to && text[lineEnd + 1] == '\n';
				advanceCursor(text, encoding, at, line, character, lineEnd + (isCrlf ? 2 : 1));
			}
		}
	}
	return true;
}

private void sendForeignSemanticTokens(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, const fp.rope.Rope text, bc.json.Value parameters, bc.json.Value id, TokenScope scope_) {
	size_t start = 0, end = fp.rope.size(text);
	if (scope_ == TokenScope.range) {
		auto range = parameters["range"];
		start = doir.lsp.session.offsetAt(session, range["start"], text);
		end = doir.lsp.session.offsetAt(session, range["end"], text);
		if (end < start) end = start;
		end = fp.rope.lineEnd(text, end);
	}
	fp.dynarray.DynamicArray!uint data;
	scope(exit) fp.dynarray.free(data);
	const grammar = doir.lsp.session.grammarOf(session, opened);
	if (opened.hasCst && grammar !is null) {
		auto copied = fp.rope.text(text, 0, fp.rope.size(text));
		auto bytes = copied.get(fp.string.String.init);
		scope(exit) fp.string.free(bytes);
		if (copied.isNull && fp.rope.size(text) > 0) {
			doir.lsp.session.respondError(session, id, -32_603, "out of memory highlighting the document");
			return;
		}
		auto collected = parse.editor.collectSemanticTokens(*grammar, opened.cstStore, opened.cstRoot);
		scope(exit) fp.dynarray.free(collected);
		if (!encodeForeignTokens(fp.string.slice(bytes), session.encoding, start, end, fp.dynarray.slice(collected), data)) {
			doir.lsp.session.respondError(session, id, -32_603, "out of memory highlighting the document");
			return;
		}
	}
	bc.json.Document doc;
	auto numbers = bc.json.setArray(bc.json.setObject(doir.lsp.session.response(doc, id), "result"), "data");
	bc.json.appendAll(numbers, fp.dynarray.slice(data));
	doir.lsp.session.send(session, doc);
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
	if (opened.foreign) {
		sendForeignSemanticTokens(session, *opened, text, parameters, id, scope_);
		return;
	}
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
