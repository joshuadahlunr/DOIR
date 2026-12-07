/// Go to type definition for the language server (`roadmap.md` Phase 3): `textDocument/typeDefinition`, resolving the type the declaration at the cursor is written with from where that declaration is.
module doir.lsp.features.typedefinition;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.strings;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.string;

@nogc nothrow:

/// Answers a `textDocument/typeDefinition` request with where the type of the declaration the identifier at its position names is declared, or null.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "p : type = {}\nx : p = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":2,"character":8}}`));
/// typeDefinition(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"range":{"start":{"line":0,"character":0}`));
/// ---
package(doir) void typeDefinition(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	auto found = doir.lsp.store.declarationAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text)).declaration;
	// The type is named where the declaration is, so it is looked up from there.
	if (found.entity != ecrs.registry.invalidEntity) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*session.engine.store, found.entity);
		found = type is null ? doir.lsp.store.Found(ecrs.registry.invalidEntity) : doir.lsp.store.resolve(session, opened.file, found.start, doir.core.strings.text(*session.strings, type.name));
	}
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
