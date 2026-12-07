/// Code actions for the language server (`roadmap.md` Phase 3): the quick fixes each diagnostic carries, as `diagnose.Diagnostic.Fix`, which `publish` sends in the diagnostic's `data` and the client hands back; the checks' hints need a choice the author makes, so they carry none.
module doir.lsp.features.actions;

static import bc.json;
static import doir.lsp.session;
static import fp.string;

@nogc nothrow:

/// Answers a `textDocument/codeAction` request with a quick fix for each fix in the `data` of the diagnostics it names, as `publish` wrote them: a missing closer's `)`, the `=` before a value, or an arrow written together.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "f : (a: T\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"context":{"diagnostics":[{"range":{"start":{"line":0,"character":9},"end":{"line":0,"character":9}},"message":"unclosed","data":{"fixes":[{"title":"Insert","isPreferred":true,"range":{"start":{"line":0,"character":9},"end":{"line":0,"character":9}},"newText":")"}]}}]}}`));
/// codeAction(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"newText":")"`));
/// ---
package(doir) void codeAction(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	bc.json.Document doc;
	auto actions = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	foreach (diagnostic; bc.json.elements(parameters["context"]["diagnostics"])) {
		foreach (fix; bc.json.elements(diagnostic["data"]["fixes"])) {
			if (!bc.json.exists(fix["title"]) || !bc.json.exists(fix["range"]) || !bc.json.exists(fix["newText"])) continue;
			auto action = bc.json.appendObject(actions);
			bc.json.set(action, "title", fix["title"]);
			bc.json.set(action, "kind", "quickfix");
			if (bc.json.boolean(fix["isPreferred"]).get(false)) bc.json.set(action, "isPreferred", true);
			bc.json.append(bc.json.setArray(action, "diagnostics"), diagnostic);
			auto changes = bc.json.setObject(bc.json.setObject(action, "edit"), "changes");
			auto edit = bc.json.appendObject(bc.json.setArray(changes, fp.string.slice(opened.uri)));
			bc.json.set(edit, "range", fix["range"]);
			bc.json.set(edit, "newText", fix["newText"]);
		}
	}
	doir.lsp.session.send(session, doc);
}
