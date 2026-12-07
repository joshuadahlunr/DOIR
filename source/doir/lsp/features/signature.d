/// Signature help for the language server (`roadmap.md` Phase 3): lexes back to the innermost open call and lists the parameters of the function type its callee resolves to, the active one counted past deduced parameters, which a call never writes (`D-Deduce`).
module doir.lsp.features.signature;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.rope;
static import fp.string;

@nogc nothrow:

// A call the cursor is inside, as `signatureHelp` finds it: where its callee is written, and how many arguments precede the cursor.
private struct OpenCall {
	size_t start, length; // the callee; length 0 for a parenthesis no name precedes, such as a function type's
	uint commas;
}

// Scans `source` starting at `from` and pushes unclosed parenthesized calls onto `open`; false on OOM.
private bool scanOpenCalls(const(char)[] source, size_t from, ref fp.dynarray.DynamicArray!OpenCall open) {
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	doir.core.syntax.lexer.Token previous;
	while (cursor.at < source.length) {
		immutable token = doir.core.syntax.lexer.next(cursor);
		switch (token.kind) with (doir.core.syntax.lexer.TokenKind) {
			case whitespace, newline, lineComment, longComment: continue;
			case leftParen:
				immutable call = previous.kind == identifier ? OpenCall(from + previous.start, previous.length) : OpenCall(from, 0);
				if (!fp.dynarray.pushBack(open, call)) return false;
				break;
			case rightParen:
				if (fp.dynarray.size(open)) cast(void) fp.dynarray.removeLast(open);
				break;
			case comma:
				if (fp.dynarray.size(open)) ++open[fp.dynarray.size(open) - 1].commas;
				break;
			default: break;
		}
		previous = token;
	}
	return true;
}

/// Answers a `textDocument/signatureHelp` request with the parameters of the innermost call the cursor is inside, resolved through the store, or null outside a call.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "g : (a: T) -> T\ny : T = g(\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":10}}`));
/// signatureHelp(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"label":"g(a: T) -> T"`));
/// ---
package(doir) void signatureHelp(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable at = doir.lsp.session.offsetAt(session, parameters["position"], text);
	auto enc = doir.lsp.store.enclosingAt(session, opened.file, at);
	immutable from = enc.boundary;
	fp.dynarray.free(enc.chain);
	auto bytes = fp.rope.text(text, from, at).get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	fp.dynarray.DynamicArray!OpenCall open;
	scope(exit) fp.dynarray.free(open);
	if (!bytes.isNull && !scanOpenCalls(fp.string.slice(bytes), from, open)) {
		doir.lsp.session.respondError(session, id, -32_603, "out of memory finding the call");
		return;
	}
	immutable openCount = fp.dynarray.size(open);
	if (openCount == 0 || open[openCount - 1].length == 0) return doir.lsp.session.respondNull(session, id);
	immutable call = open[openCount - 1];
	auto callee = fp.rope.text(text, call.start, call.start + call.length).get(fp.string.String.init);
	scope(exit) fp.string.free(callee);
	immutable target = callee.isNull ? doir.lsp.store.Found(ecrs.registry.invalidEntity) : doir.lsp.store.resolve(session, opened.file, call.start, fp.string.slice(callee));
	immutable type = target.entity == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.lsp.store.functionTypeOf(session, opened.file, target);
	if (type == ecrs.registry.invalidEntity) return doir.lsp.session.respondNull(session, id);
	auto store = session.engine.store;
	auto inputs = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, type).related);
	fp.string.String label;
	scope(exit) fp.string.free(label);
	bool fits = fp.string.append(label, fp.string.slice(callee), "(");
	fp.dynarray.DynamicArray!(size_t[2]) paramSpans; // each parameter's start and end in `label`
	scope(exit) fp.dynarray.free(paramSpans);
	foreach (i, inputEntity; inputs) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, inputEntity);
		auto ofType = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, inputEntity);
		immutable start = fp.string.size(label) + (i ? 2 : 0);
		fits = fits && fp.string.append(label, i ? ", " : "", name is null ? "_" : doir.core.strings.text(*session.strings, name.value), ofType is null ? "" : ": ", ofType is null ? "" : doir.core.strings.text(*session.strings, ofType.name));
		fits = fits && fp.dynarray.pushBack(paramSpans, cast(size_t[2]) [start, fp.string.size(label)]);
	}
	auto returns = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*store, type);
	fits = fits && fp.string.append(label, ")", returns is null ? "" : " -> ", returns is null ? "" : doir.core.strings.text(*session.strings, returns.name));
	if (!fits) return doir.lsp.session.respondError(session, id, -32_603, "out of memory describing the signature");
	auto written = fp.string.slice(label);
	bc.json.Document doc;
	auto result = bc.json.setObject(doir.lsp.session.response(doc, id), "result");
	auto signature = bc.json.appendObject(bc.json.setArray(result, "signatures"));
	bc.json.set(signature, "label", written);
	auto list = bc.json.setArray(signature, "parameters");
	foreach (ref span; fp.dynarray.slice(paramSpans)) bc.json.set(bc.json.appendObject(list), "label", written[span[0] .. span[1]]);
	bc.json.set(result, "activeSignature", 0);
	bc.json.set(result, "activeParameter", doir.lsp.store.parameterOf(session, inputs, call.commas));
	doir.lsp.session.send(session, doc);
}
