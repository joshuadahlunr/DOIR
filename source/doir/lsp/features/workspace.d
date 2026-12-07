/// Workspace symbols for the language server (`roadmap.md` Phase 3): the open documents' declarations whose names contain the query, ignoring the case of ASCII letters.
module doir.lsp.features.workspace;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.strings;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.string.ascii;
static import fp.tree;

@nogc nothrow:

// How many workspace symbols one answer lists at most; an editor asks again as more of the query is typed.
private enum size_t symbolLimit = 1000;

// Appends matching declarations under `root` in `o` to `symbols` with container names, counting in `written`.
private void workspaceSymbols(ref doir.lsp.session.Session session, bc.json.Value symbols, ref doir.lsp.session.Opened opened, const fp.rope.Rope text, ecrs.registry.EntityId root, const(char)[] query, ref size_t written) {
	// Each open declaration's first byte and name.
	size_t[doir.source.BlockTree.maxDepth + 1] starts = void;
	const(char)[][doir.source.BlockTree.maxDepth + 1] names = void;
	starts[0] = 0;
	names[0] = null;
	auto walk = fp.tree.walk(doir.source.BlockTree(session.engine.store), root);
	foreach (step; walk) {
		if (step.event != fp.tree.Event.enter || step.depth == 0) continue;
		if (written == symbolLimit) return;
		immutable child = step.index;
		const container = names[step.depth - 1];
		immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
		immutable start = starts[step.depth] = starts[step.depth - 1] + span.offset;
		auto count = ecrs.context.findComponent!(doir.core.components.ast.Name)(*session.engine.store, child);
		const name = names[step.depth] = count is null ? "" : doir.core.strings.text(*session.strings, count.value);
		if (name.length && fp.string.ascii.findIgnoringCase(name, query) != fp.pointer.notFound) {
			++written;
			auto symbol = bc.json.appendObject(symbols);
			bc.json.set(symbol, "name", name);
			bc.json.set(symbol, "kind", doir.lsp.store.symbolKind(session, child));
			if (container.length) bc.json.set(symbol, "containerName", container);
			auto location = bc.json.setObject(symbol, "location");
			bc.json.set(location, "uri", fp.string.slice(opened.uri));
			doir.lsp.session.range(session, bc.json.setObject(location, "range"), text, start, start + span.length);
		}
	}
	assert(walk.status == fp.tree.Status.ok, "blocks nested deeper than a commit builds (IL-Nest)");
}

/// Answers a `workspace/symbol` request with the declarations of the open documents whose names contain `parameters.query`, ignoring the case of ASCII letters.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "Value : T = 1\nother : T = 2\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"query":"val"}`));
/// workspaceSymbol(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"result":[{"name":"Value"`));
/// ---
package(doir) void workspaceSymbol(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	const decoded = bc.json.decode(parameters["query"]);
	if (decoded.isNull) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the query");
	auto query = decoded.get;
	scope(exit) fp.string.free(query);
	bc.json.Document doc;
	auto symbols = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	size_t written = 0;
	foreach (ref opened; fp.dynarray.slice(session.opened))
		if (opened.open) workspaceSymbols(session, symbols, opened, doir.source.textOf(*session.engine, opened.file), doir.source.rootOf(*session.engine, opened.file), fp.string.slice(query), written);
	doir.lsp.session.send(session, doc);
}
