/// ECRS-driven unit test CodeLens provider for the language server (`roadmap.md` Phase 15.6 Wave G): `textDocument/codeLens` from discovered `unit_test` entities.
module doir.lsp.features.codelens;

static import bc.json;
static import doir.build;
static import doir.lsp.semantics;
static import doir.lsp.session;
static import doir.source;
static import doir.testing;
static import ecrs.registry;
static import fp.dynarray;
static import fp.rope;
static import fp.string;

@nogc nothrow:

/// Answers a `textDocument/codeLens` request with `"Run test <name>"` lenses for every ECRS-discovered `unit_test` in the open document.
///
/// Params:
///   session = Active LSP session.
///   parameters = Request `params` object containing `textDocument.uri`.
///   id = JSON-RPC request id.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// codeLens(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"result":[]`));
/// ---
package(doir) void codeLens(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	bc.json.Document doc;
	auto list = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	if (session.workspace is null || session.prelude.length == 0) {
		doir.lsp.session.send(session, doc);
		return;
	}
	const prelude = doir.build.Prelude(session.prelude, session.moduleRoot, null, session.builtinOverlay);
	if (opened.foreign) {
		if (!opened.foreignLowered) {
			if (!doir.lsp.semantics.checkForeignDocument(*session.workspace, *session.engine, *session.strings, prelude, opened.file, null)) {
				doir.lsp.session.send(session, doc);
				return;
			}
			opened.foreignLowered = true;
		}
	} else {
		if (!doir.lsp.semantics.ensureDocumentEvaluated(*session.workspace, *session.engine, *session.strings, prelude, opened.file)) {
			doir.lsp.session.send(session, doc);
			return;
		}
	}
	if (!session.workspace.opened) {
		doir.lsp.session.send(session, doc);
		return;
	}
	immutable root = doir.source.rootOf(*session.engine, opened.file);
	if (root == ecrs.registry.invalidEntity) {
		doir.lsp.session.send(session, doc);
		return;
	}
	fp.dynarray.DynamicArray!(doir.testing.DiscoveredTest) tests;
	scope(exit) doir.testing.freeTests(tests);
	if (!doir.testing.discoverUnitTests(session.workspace.base.semantics.evaluation, root, tests)) {
		doir.lsp.session.send(session, doc);
		return;
	}
	const text = doir.source.textOf(*session.engine, opened.file);
	const uri = fp.string.slice(opened.uri);
	foreach (ref item; fp.dynarray.slice(tests)) {
		auto lens = bc.json.appendObject(list);
		auto rangeObj = bc.json.setObject(lens, "range");
		if (!opened.foreign && item.endByte > item.startByte && item.endByte <= fp.rope.size(text)) {
			doir.lsp.session.range(session, rangeObj, text, item.startByte, item.endByte);
		} else {
			immutable zeroLine = item.startLine > 0 ? item.startLine - 1 : 0;
			immutable zeroCol = item.startColumn > 0 ? item.startColumn - 1 : 0;
			auto startObj = bc.json.setObject(rangeObj, "start");
			bc.json.set(startObj, "line", cast(long) zeroLine);
			bc.json.set(startObj, "character", cast(long) zeroCol);
			auto endObj = bc.json.setObject(rangeObj, "end");
			bc.json.set(endObj, "line", cast(long) zeroLine);
			bc.json.set(endObj, "character", cast(long) (zeroCol + fp.string.size(item.name)));
		}
		auto cmd = bc.json.setObject(lens, "command");
		fp.string.String title;
		scope(exit) fp.string.free(title);
		const testName = fp.string.slice(item.name);
		if (fp.string.append(title, "Run test ", testName))
			bc.json.set(cmd, "title", fp.string.slice(title));
		bc.json.set(cmd, "command", "doir.runTest");
		auto commandArguments = bc.json.setArray(cmd, "arguments");
		bc.json.append(commandArguments, uri);
		bc.json.append(commandArguments, testName);
	}
	doir.lsp.session.send(session, doc);
}
