/// Document highlights for the language server (`roadmap.md` Phase 3): lexes the block declaring the name at the cursor, or the whole file for a namespace's member, which dotted names reach from anywhere, and keeps each name or dotted segment that resolves to the same declaration.
module doir.lsp.features.highlights;

static import bc.json;
static import doir.components.source;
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
static import fp.pointer;
static import fp.rope;
static import fp.string;

@nogc nothrow:

/// One place in a document where a name, or a segment of a dotted one, resolves to the declaration a request is about: bytes `start` to `end`.
package(doir) struct Occurrence {
	size_t start; ///
	size_t end; ///
	bool declares; /// Whether it is the declaration's own name.
}

/// Resolves the declaration named by the identifier segment at byte `at` of `file`, or an invalid `Found` if nothing is named there.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// immutable found = resolveTargetAt(fixture.session, fixture.session.opened[0].file, 18);
/// assert(found.entity != ecrs.registry.invalidEntity);
/// ---
package(doir) doir.lsp.store.Found resolveTargetAt(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, size_t at) {
	const text = doir.source.textOf(*session.engine, file);
	auto matched = doir.lsp.store.identifierAt(text, at, &session.refused);
	scope(exit) fp.string.free(matched.name);
	// Of a dotted name, the cursor's segment is the one meant, as `math` in `math.pi`.
	auto spelled = fp.string.slice(matched.name);
	if (spelled.length == 0) return doir.lsp.store.Found(ecrs.registry.invalidEntity);
	immutable dot = fp.string.find(spelled, '.', at - matched.start);
	immutable segmentEnd = dot == fp.pointer.notFound ? spelled.length : dot;
	return doir.lsp.store.resolve(session, file, at, spelled[0 .. segmentEnd]);
}

/// Appends every place in `file` where a name or dotted segment resolves to `target.entity`, in order.
/// False on refusal.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// immutable target = resolveTargetAt(fixture.session, fixture.session.opened[0].file, 18);
/// fp.dynarray.DynamicArray!Occurrence found;
/// scope(exit) fp.dynarray.free(found);
/// assert(collectOccurrencesInFile(fixture.session, fixture.session.opened[0].file, target, found));
/// assert(fp.dynarray.size(found) == 2);
/// ---
package(doir) bool collectOccurrencesInFile(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, doir.lsp.store.Found target, ref fp.dynarray.DynamicArray!Occurrence occurrences) {
	if (target.entity == ecrs.registry.invalidEntity) return !session.refused;
	auto store = session.engine.store;
	auto targetName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target.entity);
	if (targetName is null) return true;
	const wanted = doir.core.strings.text(*session.strings, targetName.value);
	const text = doir.source.textOf(*session.engine, file);
	immutable sameFile = !target.binaryOnly && target.file == file;
	// The declaration's own name follows `export` or `internal`, if it has one.
	immutable afterExport = sameFile && !fp.rope.equalAt(text, target.start, wanted) && fp.rope.equalAt(text, target.start, "export ");
	immutable afterInternal = sameFile && !afterExport && !fp.rope.equalAt(text, target.start, wanted) && fp.rope.equalAt(text, target.start, "internal ");
	immutable declared = sameFile ? (afterExport ? target.start + 7 : (afterInternal ? target.start + 9 : target.start)) : size_t.max;
	// A namespace's members or cross-file targets are read through dotted names from anywhere; local bindings only inside their declaring block.
	size_t from = 0, to = fp.rope.size(text);
	if (sameFile) {
		auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target.entity);
		const parentFlags = parent is null ? null : ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, parent.parent);
		immutable namespace = parentFlags !is null && (parentFlags.flags & doir.core.components.ast.Flags.Namespace);
		if (parent !is null && !namespace && !ecrs.context.hasComponent!(doir.components.source.InFile)(*store, parent.parent) && ecrs.context.hasComponent!(doir.core.components.source.SourceSpan)(*store, parent.parent)) {
			from = target.start - ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*store, target.entity).offset;
			to = from + ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*store, parent.parent).length;
		}
	}
	const copied = fp.rope.text(text, from, to);
	if (copied.isNull) return false;
	auto bytes = copied.get;
	scope(exit) fp.string.free(bytes);
	auto source = fp.string.slice(bytes);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	while (cursor.at < source.length) {
		immutable lexed = doir.core.syntax.lexer.next(cursor);
		if (lexed.kind != doir.core.syntax.lexer.TokenKind.identifier) continue;
		immutable pathEnd = doir.lsp.store.extendPath(cursor, lexed);
		const token = source[lexed.start .. pathEnd];
		for (size_t start = 0; start < token.length;) {
			immutable nextDot = fp.string.find(token, '.', start);
			immutable end = nextDot == fp.pointer.notFound ? token.length : nextDot;
			if (token[start .. end] == wanted && doir.lsp.store.resolve(session, file, from + lexed.start, token[0 .. end]).entity == target.entity) {
				immutable where = from + lexed.start + start;
				if (!fp.dynarray.pushBack(occurrences, Occurrence(where, where + wanted.length, sameFile && where == declared))) return false;
			}
			start = end + 1;
		}
	}
	return !session.refused;
}

/// Every place in the block declaring the name at byte `at` of `file`, or the file for a namespace's member or a root declaration, where a name or a segment of a dotted one resolves to the same declaration, including a name passed to a `std.meta` query such as `std.meta.entity_of`, in order.
/// False on refusal; `occurrences` is left empty when nothing is named at `at`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// fp.dynarray.DynamicArray!Occurrence found;
/// scope(exit) fp.dynarray.free(found);
/// assert(occurrencesAt(fixture.session, fixture.session.opened[0].file, 18, found));
/// assert(fp.dynarray.size(found) == 2);
/// assert(found[0].declares);
/// assert(found[1].start == 18);
/// ---
package(doir) bool occurrencesAt(ref doir.lsp.session.Session session, ecrs.registry.EntityId file, size_t at, ref fp.dynarray.DynamicArray!Occurrence occurrences) {
	immutable target = resolveTargetAt(session, file, at);
	if (target.entity == ecrs.registry.invalidEntity) return !session.refused;
	return collectOccurrencesInFile(session, file, target, occurrences);
}

/// Answers a `textDocument/documentHighlight` request: every place `occurrencesAt` finds, its own name marked as the write.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture fixture;
/// assert(doir.lsp.session.open(fixture, "x : T = 1\ny : T = x\n"));
/// scope(exit) doir.lsp.session.free(fixture);
/// assert(doir.lsp.session.parse(fixture, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8}}`));
/// documentHighlight(fixture.session, doir.lsp.session.parameters(fixture), doir.lsp.session.id(fixture));
/// assert(doir.lsp.session.responds(fixture, `"kind":3},{"range":{"start":{"line":1,"character":8}`));
/// ---
package(doir) void documentHighlight(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	fp.dynarray.DynamicArray!Occurrence occurrences;
	scope(exit) fp.dynarray.free(occurrences);
	if (!occurrencesAt(session, opened.file, doir.lsp.session.offsetAt(session, parameters["position"], text), occurrences)) return doir.lsp.session.respondError(session, id, -32_603, "out of memory reading the document");
	if (fp.dynarray.size(occurrences) == 0) return doir.lsp.session.respondNull(session, id);
	bc.json.Document doc;
	auto highlights = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	foreach (ref occurrence; fp.dynarray.slice(occurrences)) {
		auto highlight = bc.json.appendObject(highlights);
		doir.lsp.session.range(session, bc.json.setObject(highlight, "range"), text, occurrence.start, occurrence.end);
		bc.json.set(highlight, "kind", occurrence.declares ? 3 : 2); // Write, Read
	}
	doir.lsp.session.send(session, doc);
}
