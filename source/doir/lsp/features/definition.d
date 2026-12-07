/// Go to definition for the language server (`roadmap.md` Phase 3): `textDocument/definition`, resolving the name at the cursor outward through the enclosing blocks and then down a dotted path (`doir.lsp.store.resolve`).
module doir.lsp.features.definition;

static import bc.json;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.registry;
static import fp.string;

@nogc nothrow:

/// Answers a `textDocument/definition` request with where the identifier at its position is declared, or null.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8}}`));
/// definition(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"range":{"start":{"line":0,"character":0}`));
/// ---
package(doir) void definition(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable found = doir.lsp.store.declarationAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text)).declaration;
	bc.json.Document doc;
	auto response = doir.lsp.session.response(doc, id);
	if (found.entity == ecrs.registry.invalidEntity) bc.json.set(response, "result", null);
	else {
		auto location = bc.json.setObject(response, "result");
		bc.json.set(location, "uri", fp.string.slice(opened.uri));
		doir.lsp.session.range(session, bc.json.setObject(location, "range"), text, found.start, found.end);
	}
	doir.lsp.session.send(session, doc);
}
