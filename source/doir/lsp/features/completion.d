/// Completion for the language server (`roadmap.md` Phase 3): the names of every block enclosing the cursor, an inner one shadowing an outer, and the keywords, or after `first.` the entries of the block `first` resolves to, each through the block's name index (`doir.names`).
module doir.lsp.features.completion;

static import bc.json;
static import doir.core.components.ast;
static import doir.core.strings;
static import doir.core.syntax.tables;
static import doir.format;
static import doir.lsp.positions;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.names;
static import doir.query;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import std.algorithm.sorting;

@nogc nothrow:

// A name completion offers, and how deep the block listing it is, so an inner one shadows an outer.
private struct Candidate {
	doir.core.strings.StringId name;
	size_t depth;
	ecrs.registry.EntityId entity;
}

// The LSP CompletionItemKind of declaration `e`.
private long completionKind(ref doir.lsp.session.Session session, ecrs.registry.EntityId entity) {
	switch (doir.lsp.store.symbolKind(session, entity)) {
		case 3: return 9; // Module
		case 23: return 22; // Struct
		case 12: return 3; // Function
		case 14: return 21; // Constant
		default: return 6; // Variable
	}
}

// Answers request `id` with the candidates in `found`, sorted, each name once, and the keywords starting with `partial` unless `qualified`.
private void respond(ref doir.lsp.session.Session session, bc.json.Value id, fp.dynarray.DynamicArray!Candidate found, const(char)[] partial, bool qualified) {
	// By name, and the deepest first among those sharing one, so it shadows the rest.
	std.algorithm.sorting.sort!((ref first, ref second) => first.name != second.name ? first.name.value < second.name.value : first.depth > second.depth)(fp.dynarray.slice(found));
	// The client filters what it shows as more is typed; past this many it asks again.
	enum size_t limit = 1000;
	bc.json.Document doc;
	auto result = bc.json.setObject(doir.lsp.session.response(doc, id), "result");
	auto items = bc.json.setArray(result, "items");
	size_t written = 0;
	foreach (i, ref candidate; fp.dynarray.slice(found)) {
		if (i && found[i - 1].name == candidate.name) continue; // shadowed by a deeper one, sorted first
		if (written++ == limit) break;
		auto item = bc.json.appendObject(items);
		bc.json.set(item, "label", doir.core.strings.text(*session.strings, candidate.name));
		bc.json.set(item, "kind", completionKind(session, candidate.entity));
		if (auto typeEntity = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*session.engine.store, candidate.entity))
			bc.json.set(item, "detail", doir.core.strings.text(*session.strings, typeEntity.name));
	}
	if (!qualified)
		foreach (keyword; doir.core.syntax.tables.keywords) {
			if (!fp.string.startsWith(keyword, partial)) continue;
			if (written >= limit) {
				++written;
				break;
			}
			++written;
			auto item = bc.json.appendObject(items);
			bc.json.set(item, "label", keyword);
			bc.json.set(item, "kind", 14); // Keyword
		}
	bc.json.set(result, "isIncomplete", written > limit);
	doir.lsp.session.send(session, doc);
}

/// Answers a `textDocument/completion` request with the names a read at the cursor may name, each starting with what is typed before it.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture found;
/// assert(doir.lsp.session.open(found, "value : T = 1\ny : T = v\n"));
/// scope(exit) doir.lsp.session.free(found);
/// assert(doir.lsp.session.parse(found, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":9}}`));
/// completion(found.session, doir.lsp.session.parameters(found), doir.lsp.session.id(found));
/// assert(doir.lsp.session.responds(found, `"items":[{"label":"value"`));
/// ---
package(doir) void completion(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable at = doir.lsp.session.offsetAt(session, parameters["position"], text);
	immutable character = doir.lsp.positions.positionOf(text, doir.lsp.positions.Encoding.utf8, at).character;
	auto before = fp.rope.text(text, at - character, at).get(fp.string.String.init);
	scope(exit) fp.string.free(before);
	auto typed = fp.string.slice(before);
	size_t start = typed.length;
	while (start && doir.format.wordByte(typed[start - 1])) --start;
	auto word = typed[start .. $];
	immutable lastDot = fp.string.findLast(word, '.');
	immutable dot = lastDot == fp.pointer.notFound ? 0 : lastDot + 1;
	auto partial = word[dot .. $];
	fp.dynarray.DynamicArray!Candidate found;
	scope(exit) fp.dynarray.free(found);
	bool refused = character && before.isNull;
	void gather(ecrs.registry.EntityId block, size_t depth) {
		auto entries = doir.query.query!(doir.names.EntriesByName)(*session.engine, doir.names.EntriesByName.Key([block]));
		if (entries is null) {
			refused = true;
			return;
		}
		foreach (entity; fp.dynarray.slice(entries.related)) {
			immutable name = ecrs.context.getComponent!(doir.core.components.ast.Name)(*session.engine.store, entity).value;
			const spelled = doir.core.strings.text(*session.strings, name);
			if (!fp.string.startsWith(spelled, partial)) continue;
			refused = refused || !fp.dynarray.pushBack(found, Candidate(name, depth, entity));
		}
	}
	if (dot) {
		immutable target = doir.lsp.store.resolve(session, opened.file, at - character + start, word[0 .. dot - 1]);
		if (target.entity != ecrs.registry.invalidEntity) gather(target.entity, 0);
	} else {
		auto enc = doir.lsp.store.enclosingAt(session, opened.file, at);
		scope(exit) fp.dynarray.free(enc.chain);
		gather(doir.source.rootOf(*session.engine, opened.file), 0);
		foreach (i, ref enclosing; fp.dynarray.slice(enc.chain))
			if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*session.engine.store, enclosing.entity)) gather(enclosing.entity, i + 1);
	}
	if (refused) {
		doir.lsp.session.respondError(session, id, -32_603, "out of memory listing completions");
		return;
	}
	respond(session, id, found, partial, dot != 0);
}
