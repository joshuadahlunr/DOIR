/// Hover for the language server (`roadmap.md` Phase 3): the declaration the name at the cursor resolves to, up to the brace opening its block, then its documentation as `doir_doc` reads it, the comment lines directly above it and its trailing comment.
/// When the server knows where `standard.doir` is, hover also says what a build of the document gives the declaration: its type, deduced or not, a type's modifiers at the hovered line, and its comptime value (`doir.lsp.semantics`, `roadmap.md` Phase 7e).
module doir.lsp.features.hover;

static import bc.json;
static import doir.build;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.lsp.positions;
static import doir.lsp.semantics;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.rope;
static import fp.string;
static import std.typecons;

@nogc nothrow:

// A comment's text, a slice of the buffer it was read into.
private struct Comment {
	const(char)[] text;
}

// Body of the sole `//` or `#` comment in `text[start .. end]` (copied into `buffer`), or null if none or on refusal.
private std.typecons.Nullable!Comment lineCommentIn(const fp.rope.Rope text, size_t start, size_t end, ref fp.string.String buffer) {
	fp.string.free(buffer);
	buffer = fp.rope.text(text, start, end).get(fp.string.String.init);
	if (buffer.isNull) return typeof(return).init;
	auto source = fp.string.slice(buffer);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	typeof(return) comment;
	while (cursor.at < source.length) {
		immutable token = doir.core.syntax.lexer.next(cursor);
		if (token.kind == doir.core.syntax.lexer.TokenKind.whitespace || token.kind == doir.core.syntax.lexer.TokenKind.newline) continue;
		if (token.kind != doir.core.syntax.lexer.TokenKind.lineComment || !comment.isNull) return typeof(return).init;
		auto body_ = doir.core.syntax.lexer.text(token, source);
		body_ = body_[body_[0] == '#' ? 1 : 2 .. $];
		immutable hasLeadingSpace = body_.length && body_[0] == ' ';
		comment = Comment(hasLeadingSpace ? body_[1 .. $] : body_);
	}
	return comment;
}

// Appends `found`'s leading and trailing comment paragraphs to `out_`; false on refusal.
private bool appendDocumentation(const fp.rope.Rope text, doir.lsp.store.Found found, ref fp.string.String out_) {
	fp.string.String buffer;
	scope(exit) fp.string.free(buffer);
	immutable pos = doir.lsp.positions.positionOf(text, doir.lsp.positions.Encoding.utf8, found.start);
	immutable line = pos.line, character = pos.character;
	// A declaration documented from above starts its line; one after another on the same line has only a trailing comment.
	buffer = fp.rope.text(text, found.start - character, found.start).get(fp.string.String.init);
	if (character && buffer.isNull) return false;
	immutable above = fp.string.trimStart(fp.string.slice(buffer), " \t").length == 0;
	size_t first = line;
	while (above && first > 0 && !lineCommentIn(text, fp.rope.lineStart(text, first - 1), fp.rope.lineEnd(text, fp.rope.lineStart(text, first - 1)), buffer).isNull) --first;
	bool written = false;
	foreach (lineIndex; first .. line) {
		auto comment = lineCommentIn(text, fp.rope.lineStart(text, lineIndex), fp.rope.lineEnd(text, fp.rope.lineStart(text, lineIndex)), buffer);
		if (comment.isNull || !fp.string.append(out_, written ? "\n\n" : "", comment.get.text)) return false; // read above, so null is a refusal
		written = true;
	}
	immutable lineEnd = fp.rope.lineEnd(text, found.end);
	if (found.end >= lineEnd) return true;
	auto trailing = lineCommentIn(text, found.end, lineEnd, buffer);
	return trailing.isNull || fp.string.append(out_, written ? "\n\n" : "", trailing.get.text);
}

// Appends `found`'s declaration header (stopping before its block's `{`, if any) to `out_`; false on refusal.
private bool appendHeader(ref doir.lsp.session.Session session, const fp.rope.Rope text, doir.lsp.store.Found found, ref fp.string.String out_) {
	auto bytes = fp.rope.text(text, found.start, found.end).get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	if (bytes.isNull) return found.end <= found.start;
	auto source = fp.string.slice(bytes);
	auto header = source;
	bool cut = false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*session.engine.store, found.entity)) {
		auto cursor = doir.core.syntax.lexer.Cursor(source);
		int depth = 0;
		while (cursor.at < source.length) {
			immutable token = doir.core.syntax.lexer.next(cursor);
			if (token.kind == doir.core.syntax.lexer.TokenKind.leftParen) ++depth;
			else if (token.kind == doir.core.syntax.lexer.TokenKind.rightParen) --depth;
			else if (token.kind == doir.core.syntax.lexer.TokenKind.leftBrace && depth == 0) {
				header = source[0 .. token.start];
				cut = true;
				break;
			}
		}
	}
	header = fp.string.trimEnd(header);
	return fp.string.append(out_, header, cut ? " { … }" : "");
}

// Appends what the shared semantic workspace (or a standalone build) says of `found` in `file` at byte `at`; nothing without a prelude; false on refusal.
private bool appendSemantics(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, const fp.rope.Rope text, doir.lsp.store.Found found, size_t at, ref fp.string.String out_) {
	if (session.prelude is null) return true;
	if (session.workspace !is null)
		return doir.lsp.semantics.describeIn(*session.workspace, *session.engine, *session.strings, doir.build.Prelude(session.prelude), file, found.entity, found.start, at, out_);
	auto whole = fp.rope.text(text, 0, fp.rope.size(text));
	if (whole.isNull) return false;
	scope(exit) fp.string.free(whole.get);
	const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*session.engine.store, file);
	const path = source is null ? "document.doir" : doir.core.strings.text(*session.strings, source.path);
	return doir.lsp.semantics.describe(doir.build.Prelude(session.prelude), path, fp.string.slice(whole.get), found.start, at, out_);
}

/// Answers a `textDocument/hover` request with the header and documentation of what the identifier at its position resolves to, as Markdown, or null.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1 // one\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8}}`));
/// hover(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"value":"`~"```"~`doir\nx : T = 1\n`~"```"~`\n\none"`));
/// ---
package(doir) void hover(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable named = doir.lsp.store.declarationAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text));
	immutable found = named.declaration;
	if (found.entity == ecrs.registry.invalidEntity) return doir.lsp.session.respondNull(session, id);
	fp.string.String markdown;
	scope(exit) fp.string.free(markdown);
	fp.string.String documentation;
	scope(exit) fp.string.free(documentation);
	if (!fp.string.append(markdown, "```doir\n") || !appendHeader(session, text, found, markdown) || !fp.string.append(markdown, "\n```") || !appendDocumentation(text, found, documentation)
		|| !fp.string.append(markdown, fp.string.size(documentation) ? "\n\n" : "", fp.string.slice(documentation)) || !appendSemantics(session, opened.file, text, found, named.start, markdown))
		return doir.lsp.session.respondError(session, id, -32_603, "out of memory describing the declaration");
	bc.json.Document doc;
	auto result = bc.json.setObject(doir.lsp.session.response(doc, id), "result");
	auto contents = bc.json.setObject(result, "contents");
	bc.json.set(contents, "kind", "markdown");
	bc.json.set(contents, "value", fp.string.slice(markdown));
	doir.lsp.session.range(session, bc.json.setObject(result, "range"), text, named.start, named.end);
	doir.lsp.session.send(session, doc);
}
