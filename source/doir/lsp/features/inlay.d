/// Inlay hints for the language server (`roadmap.md` Phase 3): the parameter each argument of a call in the range binds, walking only the declarations the range overlaps.
module doir.lsp.features.inlay;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.components.source;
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

// Appends parameter-name inlay hints for `call`'s arguments unless the argument already matches the parameter name.
private void callHints(ref doir.lsp.session.Session session, bc.json.Value hints, const fp.rope.Rope text, ecrs.registry.EntityId file, doir.lsp.store.Found call) {
	auto store = session.engine.store;
	auto callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, call.entity);
	immutable target = doir.lsp.store.resolve(session, file, call.start, doir.core.strings.text(*session.strings, callee.name));
	immutable type = target.entity == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.lsp.store.functionTypeOf(session, file, target);
	if (type == ecrs.registry.invalidEntity) return;
	auto inputs = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, type).related);
	auto bytes = fp.rope.text(text, call.start, call.end).get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	if (bytes.isNull) return;
	auto source = fp.string.slice(bytes);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	// The arguments are in the first parenthesis after the declaration's `=`, its type's own parameters coming before it.
	size_t depth = 0, argument = 0;
	bool afterEquals = false, inArguments = false, expecting = false;
	while (cursor.at < source.length) {
		immutable token = doir.core.syntax.lexer.next(cursor);
		switch (token.kind) with (doir.core.syntax.lexer.TokenKind) {
			case equals:
				afterEquals = afterEquals || depth == 0;
				break;
			case leftParen:
				if (afterEquals && depth == 0) inArguments = expecting = true;
				++depth;
				break;
			case rightParen:
				if (depth) --depth;
				if (inArguments && depth == 0) return;
				break;
			case comma:
				if (inArguments && depth == 1) {
					++argument;
					expecting = true;
				}
				break;
			case identifier:
				if (!inArguments || depth != 1 || !expecting) break;
				expecting = false;
				immutable inputEntity = doir.lsp.store.parameterOf(session, inputs, argument);
				auto name = inputEntity < inputs.length ? ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, inputs[inputEntity]) : null;
				if (name is null || doir.core.strings.text(*session.strings, name.value) == doir.core.syntax.lexer.text(token, source)) break;
				auto hint = bc.json.appendObject(hints);
				doir.lsp.session.position(session, bc.json.setObject(hint, "position"), text, call.start + token.start);
				bc.json.set(hint, "label", doir.core.strings.text(*session.strings, name.value));
				bc.json.set(hint, "kind", 2); // Parameter
				bc.json.set(hint, "paddingRight", true);
				break;
			default: break;
		}
	}
}

// bounded: doir.core.limits.maxNesting, the deepest blocks a commit builds
// Appends to `hints` the hints of every call declaration below `block`, which starts at `base`, that overlaps bytes `low` to `high`.
private void hintsIn(ref doir.lsp.session.Session session, bc.json.Value hints, const fp.rope.Rope text, ecrs.registry.EntityId file, ecrs.registry.EntityId block, size_t base, size_t low, size_t high) {
	auto children = doir.lsp.store.childrenOf(session, block);
	immutable first = doir.lsp.store.childrenBefore(session, children, base, low);
	foreach (child; children[first ? first - 1 : 0 .. $]) {
		immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*session.engine.store, child);
		immutable start = base + span.offset, end = start + span.length;
		if (start > high) break;
		if (end < low) continue;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*session.engine.store, child)) hintsIn(session, hints, text, file, child, start, low, high);
		else if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*session.engine.store, child)) callHints(session, hints, text, file, doir.lsp.store.Found(child, start, end));
	}
}

/// Answers a `textDocument/inlayHint` request with the parameter names of the arguments of the calls in `parameters.range`.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "g : (a: T) -> T\ny : T = g(b)\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"range":{"start":{"line":0,"character":0},"end":{"line":2,"character":0}}}`));
/// inlayHint(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"label":"a"`));
/// ---
package(doir) void inlayHint(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	auto range = parameters["range"];
	immutable low = doir.lsp.session.offsetAt(session, range["start"], text), high = doir.lsp.session.offsetAt(session, range["end"], text);
	bc.json.Document doc;
	hintsIn(session, bc.json.setArray(doir.lsp.session.response(doc, id), "result"), text, opened.file, doir.source.rootOf(*session.engine, opened.file), 0, low, high);
	doir.lsp.session.send(session, doc);
}
