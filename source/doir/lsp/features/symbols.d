/// The document outline for the language server (`roadmap.md` Phase 3): `textDocument/documentSymbol` from `Block`, `Name` and `SourceSpan`.
module doir.lsp.features.symbols;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.strings;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.rope;
static import fp.tree;

@nogc nothrow:

// Appends to `list` the symbols of the declarations under `root`, each with those nested in it as children.
private void symbols(ref doir.lsp.session.Session session, bc.json.Value list, const fp.rope.Rope text, ecrs.registry.EntityId root) {
	// Each open declaration's first byte, and the array its children's symbols go in.
	size_t[doir.source.BlockTree.maxDepth + 1] starts = void;
	bc.json.Value[doir.source.BlockTree.maxDepth + 1] lists = void;
	starts[0] = 0;
	lists[0] = list;
	auto walk = fp.tree.walk(doir.source.BlockTree(session.engine.store), root);
	foreach (step; walk) {
		if (step.event != fp.tree.Event.enter || step.depth == 0) continue;
		immutable child = step.index;
		immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
		immutable start = starts[step.depth] = starts[step.depth - 1] + span.offset, end = start + span.length;
		auto count = ecrs.context.findComponent!(doir.core.components.ast.Name)(*session.engine.store, child);
		const name = count is null ? "_" : doir.core.strings.text(*session.strings, count.value);
		// The name is the declaration's first word, after `export` if it has one.
		immutable afterExport = !fp.rope.equalAt(text, start, name) && fp.rope.equalAt(text, start, "export ");
		immutable at = afterExport ? start + 7 : start;
		auto symbol = bc.json.appendObject(lists[step.depth - 1]);
		bc.json.set(symbol, "name", name);
		if (auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*session.engine.store, child))
			bc.json.set(symbol, "detail", doir.core.strings.text(*session.strings, target.name));
		bc.json.set(symbol, "kind", doir.lsp.store.symbolKind(session, child));
		// The selection first: it shares the range's first line, so the line found for one serves the other.
		doir.lsp.session.range(session, bc.json.setObject(symbol, "selectionRange"), text, at, at + name.length < end ? at + name.length : end);
		doir.lsp.session.range(session, bc.json.setObject(symbol, "range"), text, start, end);
		if (doir.lsp.store.childrenOf(session, child).length) lists[step.depth] = bc.json.setArray(symbol, "children");
	}
	assert(walk.status == fp.tree.Status.ok, "blocks nested deeper than a commit builds (IL-Nest)");
}

/// Answers a `textDocument/documentSymbol` request with the document's declarations, nested as their blocks are.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// documentSymbol(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"name":"x","detail":"T"`));
/// ---
package(doir) void documentSymbol(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	bc.json.Document doc;
	symbols(session, bc.json.setArray(doir.lsp.session.response(doc, id), "result"), doir.source.textOf(*session.engine, opened.file), doir.source.rootOf(*session.engine, opened.file));
	doir.lsp.session.send(session, doc);
}
