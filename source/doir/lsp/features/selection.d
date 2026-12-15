/// Selection ranges for the language server (`roadmap.md` Phase 3): from the identifier at the cursor through the declarations enclosing it to the file.
module doir.lsp.features.selection;

static import bc.json;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import parse.editor;

@nogc nothrow:

/// Answers a `textDocument/selectionRange` request: for each position, the identifier there inside each declaration enclosing it, then the file.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"positions":[{"line":0,"character":4}]}`));
/// selectionRange(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"parent":{"range":{"start":{"line":0,"character":0}`));
/// ---
package(doir) void selectionRange(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	bc.json.Document doc;
	auto ranges = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	foreach (position; bc.json.elements(parameters["positions"])) {
		immutable at = doir.lsp.session.offsetAt(session, position, text);
		size_t lastStart = fp.pointer.notFound, lastEnd;
		bc.json.Value current;
		// Each range is the parent of the one before, so one equal to it adds nothing.
		void level(size_t start, size_t end) {
			if (start == lastStart && end == lastEnd) return;
			current = bc.json.exists(current) ? bc.json.setObject(current, "parent") : bc.json.appendObject(ranges);
			doir.lsp.session.range(session, bc.json.setObject(current, "range"), text, start, end);
			lastStart = start;
			lastEnd = end;
		}
		if (opened.foreign && opened.hasCst) {
			auto ancestors = parse.editor.collectAncestorsAtOffset(opened.cstStore, opened.cstRoot, at);
			scope(exit) fp.dynarray.free(ancestors);
			foreach (ref node; fp.dynarray.slice(ancestors))
				level(node.span.startByte, node.span.endByte);
			level(0, fp.rope.size(text));
			continue;
		}
		auto enc = doir.lsp.store.enclosingAt(session, opened.file, at);
		scope(exit) fp.dynarray.free(enc.chain);
		auto chain = enc.chain;
		auto matched = doir.lsp.store.identifierAt(text, at, &session.refused);
		scope(exit) fp.string.free(matched.name);
		auto name = matched.name;
		immutable nameStart = matched.start;
		level(name.isNull ? at : nameStart, name.isNull ? at : nameStart + fp.string.size(name));
		foreach_reverse (ref fixture; fp.dynarray.slice(chain)) level(fixture.start, fixture.end);
		level(0, fp.rope.size(text));
	}
	doir.lsp.session.send(session, doc);
}
