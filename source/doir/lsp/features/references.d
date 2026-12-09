/// References and rename for the language server (`roadmap.md` Phase 7e): every place a name resolves to the declaration at the cursor (`doir.lsp.features.highlights.occurrencesAt`), names passed to `std.meta` queries such as `std.meta.entity_of` included, since such a query takes its entity by name.
/// Both answer within the document the request names.
module doir.lsp.features.references;

static import bc.json;
static import doir.core.syntax.lexer;
static import doir.lsp.features.highlights;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;

@nogc nothrow:

/// Answers a `textDocument/references` request: a location for each place the name at the position resolves to the same declaration, its own name left out unless `context.includeDeclaration` is true.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8},"context":{"includeDeclaration":false}}`));
/// references(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"result":[{"uri":"file:///t.doir","range":{"start":{"line":1,"character":8}`));
/// ---
package(doir) void references(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	fp.dynarray.DynamicArray!(doir.lsp.features.highlights.Occurrence) occurrences;
	scope(exit) fp.dynarray.free(occurrences);
	if (!doir.lsp.features.highlights.occurrencesAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text), occurrences)) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the document");
	if (fp.dynarray.size(occurrences) == 0) return doir.lsp.session.respondNull(session, id);
	immutable withDeclaration = bc.json.boolean(parameters["context"]["includeDeclaration"]).get(false);
	bc.json.Document doc;
	auto locations = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	foreach (ref occurrence; fp.dynarray.slice(occurrences)) {
		if (occurrence.declares && !withDeclaration) continue;
		auto location = bc.json.appendObject(locations);
		bc.json.set(location, "uri", fp.string.slice(opened.uri));
		doir.lsp.session.range(session, bc.json.setObject(location, "range"), text, occurrence.start, occurrence.end);
	}
	doir.lsp.session.send(session, doc);
}

/// Answers a `textDocument/prepareRename` request: the name at the position, if it resolves to a declaration that can be renamed, with its text as the placeholder; null otherwise.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8}}`));
/// prepareRename(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"placeholder":"x"`));
/// ---
package(doir) void prepareRename(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable at = doir.lsp.session.offsetAt(session, parameters["position"], text);
	fp.dynarray.DynamicArray!(doir.lsp.features.highlights.Occurrence) occurrences;
	scope(exit) fp.dynarray.free(occurrences);
	if (!doir.lsp.features.highlights.occurrencesAt(session, opened.file, at, occurrences)) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the document");
	foreach (ref occurrence; fp.dynarray.slice(occurrences)) {
		if (at < occurrence.start || at > occurrence.end) continue;
		auto name = fp.rope.text(text, occurrence.start, occurrence.end);
		if (name.isNull) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the document");
		scope(exit) fp.string.free(name.get);
		bc.json.Document doc;
		auto result = bc.json.setObject(doir.lsp.session.response(doc, id), "result");
		doir.lsp.session.range(session, bc.json.setObject(result, "range"), text, occurrence.start, occurrence.end);
		bc.json.set(result, "placeholder", fp.string.slice(name.get));
		return doir.lsp.session.send(session, doc);
	}
	doir.lsp.session.respondNull(session, id);
}

/// Answers a `textDocument/rename` request: a workspace edit replacing every place the name at the position resolves to the same declaration with `newName`, which must be one undotted identifier.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8},"newName":"z"}`));
/// rename(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"newText":"z"`));
/// ---
package(doir) void rename(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	auto decoded = bc.json.decode(parameters["newName"]);
	if (decoded.isNull && bc.json.exists(parameters["newName"])) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the new name");
	auto newName = decoded.get(fp.string.String.init);
	scope(exit) fp.string.free(newName);
	if (!isIdentifier(fp.string.slice(newName))) return doir.lsp.session.respondError(session, id, -32_602, "the new name is not one identifier; write a name without dots or spaces");
	const text = doir.source.textOf(*session.engine, opened.file);
	fp.dynarray.DynamicArray!(doir.lsp.features.highlights.Occurrence) occurrences;
	scope(exit) fp.dynarray.free(occurrences);
	if (!doir.lsp.features.highlights.occurrencesAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text), occurrences)) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the document");
	if (fp.dynarray.size(occurrences) == 0) return doir.lsp.session.respondNull(session, id);
	bc.json.Document doc;
	auto changes = bc.json.setObject(bc.json.setObject(doir.lsp.session.response(doc, id), "result"), "changes");
	auto edits = bc.json.setArray(changes, fp.string.slice(opened.uri));
	foreach (ref occurrence; fp.dynarray.slice(occurrences)) {
		auto edit = bc.json.appendObject(edits);
		doir.lsp.session.range(session, bc.json.setObject(edit, "range"), text, occurrence.start, occurrence.end);
		bc.json.set(edit, "newText", fp.string.slice(newName));
	}
	doir.lsp.session.send(session, doc);
}

// Whether `name` lexes as one identifier with no dot, which a declaration can be named.
private bool isIdentifier(const(char)[] name) {
	if (name.length == 0) return false;
	auto cursor = doir.core.syntax.lexer.Cursor(name);
	immutable token = doir.core.syntax.lexer.next(cursor);
	return token.kind == doir.core.syntax.lexer.TokenKind.identifier && cursor.at == name.length && fp.string.find(name, '.', 0) == fp.pointer.notFound;
}
