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
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.tree;
static import parse.editor;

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
		const spanPtr = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
		immutable span = spanPtr is null ? doir.core.components.source.SourceSpan(0, 0) : *spanPtr;
		immutable start = starts[step.depth] = starts[step.depth - 1] + span.offset, end = start + span.length;
		auto count = ecrs.context.findComponent!(doir.core.components.ast.Name)(*session.engine.store, child);
		const name = count is null ? "_" : doir.core.strings.text(*session.strings, count.value);
		// The name is the declaration's first word, after `export` or `internal` if it has one.
		immutable afterExport = !fp.rope.equalAt(text, start, name) && fp.rope.equalAt(text, start, "export ");
		immutable afterInternal = !afterExport && !fp.rope.equalAt(text, start, name) && fp.rope.equalAt(text, start, "internal ");
		immutable at = afterExport ? start + 7 : (afterInternal ? start + 9 : start);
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

private long mapCstSymbolKind(parse.editor.SymbolKind kind) {
	final switch (kind) with (parse.editor.SymbolKind) {
		case function_: return 12; // Function
		case block: return 3; // Namespace
		case declaration, item: return 13; // Variable
	}
}

// bounded: symbol tree depth is bounded by `items.length`
private void emitCstSymbols(ref doir.lsp.session.Session session, bc.json.Value list, const fp.rope.Rope text, const(parse.editor.DocumentSymbol)[] items, size_t parentIndex, size_t depth) {
	if (depth > 64) return;
	foreach (i, ref item; items) {
		if (item.parentIndex != parentIndex) continue;
		auto symbol = bc.json.appendObject(list);
		bc.json.set(symbol, "name", fp.string.slice(item.name));
		bc.json.set(symbol, "kind", mapCstSymbolKind(item.kind));
		doir.lsp.session.range(session, bc.json.setObject(symbol, "selectionRange"), text, item.selectionStart, item.selectionEnd);
		doir.lsp.session.range(session, bc.json.setObject(symbol, "range"), text, item.spanStart, item.spanEnd);
		bool hasChildren = false;
		foreach (ref candidate; items)
			if (candidate.parentIndex == i) {
				hasChildren = true;
				break;
			}
		if (hasChildren)
			emitCstSymbols(session, bc.json.setArray(symbol, "children"), text, items, i, depth + 1);
	}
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
	const text = doir.source.textOf(*session.engine, opened.file);
	bc.json.Document doc;
	auto list = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	if (opened.foreign) {
		const grammar = doir.lsp.session.grammarOf(session, *opened);
		if (opened.hasCst && grammar !is null) {
			auto items = parse.editor.collectDocumentSymbols(*grammar, opened.cstStore, opened.cstRoot);
			scope(exit) {
				foreach (ref item; fp.dynarray.slice(items)) fp.string.free(item.name);
				fp.dynarray.free(items);
			}
			emitCstSymbols(session, list, text, fp.dynarray.slice(items), fp.pointer.notFound, 0);
		}
		doir.lsp.session.send(session, doc);
		return;
	}
	symbols(session, list, text, doir.source.rootOf(*session.engine, opened.file));
	doir.lsp.session.send(session, doc);
}
