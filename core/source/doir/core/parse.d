/// The one-shot parse: a whole file's text lexed, parsed and built into the store through `doir.core.builders` in one pass, with no rope, reparse matching or revisions (`roadmap.md` Phase 4).
/// It is what an embedder hands source text to; DOIR's incremental commit builds the same entities through the same parser.
///
/// Every declaration gets its `SourceSpan`, relative to its parent's start, and the root's spans the whole text; a declaration with a source annotation gets its `SourceAnnotation` (`AT-Source`).
/// Every declaration also gets its `LexicalPosition`, an order key made in preorder, each after its previous sibling under its block's key, so the semantics read effects in lexical order (`C-Order`, `M-Lexical`).
/// The parse recovers from syntax errors statement by statement, so a file with an error still yields its other declarations, and the errors are kept on the root as `SyntaxErrors`, each offset from the start of the text.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.core.strings;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable parsed = parse(store, strings, positions, "x : std.u8 = 5\nns : namespace = {\n\ty : T\n}\n").get;
/// assert(parsed.errors == 0);
/// assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsed.root).related) == 2);
/// ---
module doir.core.parse;

static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.algorithms;
version(unittest) static import fp.testing;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// What `parse` built.
struct Parsed {
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity; /// The file's root block.
	size_t errors; /// How many syntax errors the parse recovered from, kept on `root` as `SyntaxErrors`.
}

/// Where `parse` keys a file's top-level declarations: under `under`, after `after` and before `before`.
/// The defaults key a file of its own; a pasted file is keyed under its includer's block, between the paste and the declaration after it, as if written there (`I-Paste`, `C-Order`).
struct Placement {
	doir.core.positions.Position under = doir.core.positions.root; /// The key of the block the declarations are in.
	doir.core.positions.Position after = doir.core.positions.end; /// The key they all follow, `end` for none.
	doir.core.positions.Position before = doir.core.positions.end; /// The key they all precede, `end` for none.
}

/// The longest text `parse` accepts: spans are 32-bit offsets.
enum size_t maxLength = uint.max - 1;

// An open block being built: its entity, text start, end record index, order key, and last child key.
private struct Open {
	ecrs.registry.EntityId block;
	size_t start;
	size_t end;
	doir.core.positions.Position at = doir.core.positions.root;
	doir.core.positions.Position last = doir.core.positions.end;
	doir.core.positions.Position before = doir.core.positions.end;
}


// --- building ----------------------------------------------------------------

// Appends record `r` to `open.block` with span, annotation, and next order key; returns `invalidEntity` on refusal.
private ecrs.registry.EntityId buildRecord(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions, ref const doir.core.syntax.parser.Syntax syntax, const(char)[] source, size_t recordIndex, ref Open open) {
	immutable record = syntax.records[recordIndex];
	assert(record.spanStart >= open.start, "a record before its block, or ending before it starts");
	assert(record.spanEnd >= record.spanStart, "a record before its block, or ending before it starts");

	immutable name = record.name == doir.core.syntax.parser.unnamed ? doir.core.strings.unnamed : doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(syntax.tokens[record.name], source), strings);
	if (name == doir.core.strings.refused) return ecrs.registry.invalidEntity;
	auto block = doir.core.builders.BlockBuilder(&store, open.block);
	immutable entity = doir.core.builders.pushDeclaration(block, name);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	auto blockEntity = doir.core.syntax.parser.Builder(&store, &strings, entity);
	scope(exit) fp.dynarray.free(blockEntity.parts);
	if (!doir.core.syntax.parser.build(syntax, source, recordIndex, blockEntity)) return ecrs.registry.invalidEntity;
	immutable span = doir.core.components.source.SourceSpan(cast(uint) (record.spanStart - open.start), record.spanEnd - record.spanStart);
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(store, entity, span)) return ecrs.registry.invalidEntity;
	if (blockEntity.annotated && !ecrs.context.setComponent!(doir.core.components.source.SourceAnnotation)(store, entity, doir.core.components.source.SourceAnnotation(blockEntity.annotation))) return ecrs.registry.invalidEntity;
	immutable at = doir.core.positions.between(positions, open.at, open.last, open.before);
	if (at == doir.core.positions.refused || !ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, entity, doir.core.components.source.LexicalPosition(at))) return ecrs.registry.invalidEntity;
	open.last = at;
	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, entity).parent == open.block, "a declaration under another block (WF-Par)");
	return entity;
}

// Builds every record of `syntax` under `root`, in preorder, each block's entries in source order; false on refusal.
private bool buildRecords(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions, ref const doir.core.syntax.parser.Syntax syntax, const(char)[] source, ecrs.registry.EntityId root, Placement placement) {
	auto records = fp.dynarray.slice(syntax.records);
	// The skim stops nesting at `maxNesting` (IL-Nest), so no deeper stack is needed.
	enum depthLimit = doir.core.limits.maxNesting + 1;
	Open[depthLimit] open;
	size_t depth = 1;
	open[0] = Open(root, 0, records.length, placement.under, placement.after, placement.before);
	for (size_t recordIndex = 0; recordIndex < records.length; ++recordIndex) {
		while (recordIndex >= open[depth - 1].end) --depth;
		assert(depth >= 1, "a record outside the root");
		immutable entity = buildRecord(store, strings, positions, syntax, source, recordIndex, open[depth - 1]);
		if (entity == ecrs.registry.invalidEntity) return false;
		if (records[recordIndex].end > recordIndex + 1 || records[recordIndex].blockOpen != doir.core.syntax.parser.noBlock) {
			assert(records[recordIndex].end <= open[depth - 1].end, "a record whose nested records run past its block's");
			assert(depth < depthLimit, "blocks nested deeper than the skim allows (IL-Nest)");
			if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) {
				assert(records[recordIndex].end == recordIndex + 1, "nested records under a declaration that built no block");
				continue;
			}
			immutable at = open[depth - 1].last;
			open[depth++] = Open(entity, records[recordIndex].spanStart, records[recordIndex].end, at);
		}
	}
	return true;
}

// Keeps `syntax`'s errors on `root`, offsets from the start of `source`; false on refusal.
private bool storeErrors(ref ecrs.context.Context store, ref const doir.core.syntax.parser.Syntax syntax, const(char)[] source, ecrs.registry.EntityId root) {
	if (fp.dynarray.size(syntax.errors) == 0) return true;
	doir.core.components.source.SyntaxErrors list;
	scope(exit) list.finalize();
	foreach (error; fp.dynarray.slice(syntax.errors)) {
		doir.core.components.source.StoredError stored;
		stored.at = error.at;
		immutable open = doir.core.syntax.parser.opening(syntax, error);
		if (open != fp.pointer.notFound) stored.opening = cast(uint) open;
		stored.message = doir.core.syntax.parser.describe(syntax, source, error);
		stored.hint = doir.core.syntax.parser.hint(syntax, source, error);
		stored.note = doir.core.syntax.parser.explain(syntax, source, error);
		stored.fixes = doir.core.syntax.parser.fixes(syntax, source, error);
		if (stored.message.isNull || stored.hint.isNull || stored.note.isNull) {
			fp.string.free(stored.message);
			fp.string.free(stored.hint);
			fp.string.free(stored.note);
			return false;
		}
		if (!fp.dynarray.pushBack(list.errors, stored)) return false;
	}
	auto moved = list;
	list.errors = fp.dynarray.DynamicArray!(doir.core.components.source.StoredError).init;
	return ecrs.context.setComponent!(doir.core.components.source.SyntaxErrors)(store, root, moved);
}


// --- the parse ---------------------------------------------------------------

/// Lexes, parses and builds `source`, the whole text of one file, under a new root block in `store`, interning names and string literals in `strings`.
/// Syntax errors do not fail the parse: they are counted in the result and kept on the root (`roadmap.md` Phase 2, statement-level recovery).
///
/// `placement` says where its top-level declarations are keyed, and the root gets `placement.under`.
/// Returns null if `source` is longer than `maxLength` or an allocation is refused, leaving `store` as it was; strings and positions made before the refusal stay interned.
/// `store` must have no transaction open, since the parse runs in one.
///
/// Params:
///   store = The ECRS entity store.
///   strings = The interned string table.
///   positions = The lexical position table.
///   source = The DOIR source text.
///   placement = Optional lexical placement within an enclosing block.
///   languageMode = Whether embedded `language` blocks are rejected or recorded.
///
/// Returns: The computed value, or an empty `Nullable` if unavailable.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.core.components.source;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable parsed = parse(store, strings, positions, "x : T = \ny : T\n").get;
/// assert(parsed.errors == 1);
/// assert(ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, parsed.root).length == 15);
/// ---
std.typecons.Nullable!Parsed parse(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions, const(char)[] source, Placement placement = Placement.init, doir.core.syntax.parser.LanguageMode languageMode = doir.core.syntax.parser.LanguageMode.reject) {
	if (source.length > maxLength) return typeof(return).init;
	doir.core.syntax.parser.Syntax syntax;
	scope(exit) doir.core.syntax.parser.free(syntax);
	if (!doir.core.syntax.parser.skim(source, syntax, 0, languageMode)) return typeof(return).init;

	immutable before = ecrs.context.entityCount(store);
	ecrs.context.beginTransaction(store);
	auto root = doir.core.builders.createRoot(store);
	immutable built = root.block != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(store, root.block, doir.core.components.source.SourceSpan(0, cast(uint) source.length))
		&& ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(store, root.block, doir.core.components.source.LexicalPosition(placement.under))
		&& buildRecords(store, strings, positions, syntax, source, root.block, placement)
		&& storeErrors(store, syntax, source, root.block);
	if (!built) {
		ecrs.context.rollbackTransaction(store);
		assert(ecrs.context.entityCount(store) == before, "a refused parse left entities behind");
		return typeof(return).init;
	}
	ecrs.context.commitTransaction(store);
	return typeof(return)(Parsed(root.block, fp.dynarray.size(syntax.errors)));
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	// Verifies `e`'s subtree: `Parent` links, relative spans slicing `source`, and preorder position keys (C-Order).
	// bounded: the nesting the skim allows (IL-Nest)
	private size_t checkTree(ref ecrs.context.Context store, ref const doir.core.positions.Positions positions, ecrs.registry.EntityId entity, const(char)[] source, size_t start, ref doir.core.positions.Position previous, size_t depth = 0) {
		assert(depth <= doir.core.limits.maxNesting + 1, "a tree deeper than the skim allows (IL-Nest)");
		immutable at = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, entity).at;
		assert(depth == 0 ? at == doir.core.positions.root : doir.core.positions.precedes(positions, previous, at), "a key out of preorder");
		previous = at;
		size_t count = 1;
		auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, entity);
		if (block is null) return count;
		foreach (child; fp.dynarray.slice(block.related)) {
			assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(store, child).parent == entity, "ecrs.context.getComponent!(doir.core.components.ast.Parent)(s...");

			immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, child);
			assert(start + span.offset + span.length <= source.length, "start + span.offset + span.length <= source.length");

			count += checkTree(store, positions, child, source, start + span.offset, previous, depth + 1);
		}
		return count;
	}

	// The tree check of a parsed root.
	private size_t checkTree(ref ecrs.context.Context store, ref const doir.core.positions.Positions positions, ecrs.registry.EntityId root, const(char)[] source) {
		doir.core.positions.Position previous = doir.core.positions.root;
		return checkTree(store, positions, root, source, 0, previous);
	}
}

@system unittest { // the tree: blocks, parents, spans, names and annotations
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable source = "x : std.u8 = 5\nns : namespace = {\n\ty : T\n\tinner : namespace = { z : T = 1; }\n}\n_ : _ = std.return(x) <f:1:2>\nf : (a: T) -> U\n";
	immutable parsed = parse(store, strings, positions, source).get;
	assert(parsed.errors == 0, "parsed.errors == 0");
	assert(!ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(store, parsed.root), "!ecrs.context.hasComponent!(doir.core.components.source.Synta...");

	assert(checkTree(store, positions, parsed.root, source) == 8, "checkTree(store, positions, parsed.root, source) == 8");


	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsed.root).related);
	assert(entries.length == 4, "entries.length == 4");

	immutable firstDecl = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, entries[0]);
	assert(source[firstDecl.offset .. firstDecl.offset + firstDecl.length] == "x : std.u8 = 5", "source[x.offset .. x.offset + x.length] == \"x : std.u8 = 5\"");

	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(store, entries[0]).value) == "x", "doir.core.strings.text(strings, ecrs.context.getComponent!(do...");

	immutable ns = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, entries[1]);
	auto inside = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, entries[1]).related);
	assert(inside.length == 2, "inside.length == 2");

	immutable secondDecl = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, inside[0]);
	assert(source[ns.offset + secondDecl.offset .. ns.offset + secondDecl.offset + secondDecl.length] == "y : T", "source[ns.offset + y.offset .. ns.offset + y.offset + y.lengt...");

	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Name)(store, entries[2]), "!ecrs.context.hasComponent!(doir.core.components.ast.Name)(st...");

	assert(ecrs.context.getComponent!(doir.core.components.source.SourceAnnotation)(store, entries[2]).location.start.line == 1, "ecrs.context.getComponent!(doir.core.components.source.Source...");

	assert(ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(store, entries[3]), "a function type written in place is a part, not a lookup");
}

@system unittest { // syntax errors: recovery, and the errors kept on the root with their hints
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable source = "a : T = 1\nb : T = \nc : T = 3\nns : namespace = {\n";
	immutable parsed = parse(store, strings, positions, source).get;
	assert(parsed.errors == 2, "parsed.errors == 2");

	auto errors = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(store, parsed.root).errors);
	assert(errors.length == 2, "errors.length == 2");
	assert(errors[0].at < errors[1].at, "errors[0].at < errors[1].at");

	foreach (error; errors) {
		assert(error.at <= source.length, "error offset within source");
		assert(fp.string.slice(error.message).length, "error has message");
		assert(fp.string.slice(error.hint).length, "error has hint");
	}
	assert(errors[1].opening != doir.core.components.source.noOpening, "a missing `}` points at the brace it would close");
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsed.root).related);
	assert(entries.length >= 2, "the declarations around an error are still built");
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(store, entries[0]).value) == "a", "doir.core.strings.text(strings, ecrs.context.getComponent!(do...");

}

@system unittest { // a refused allocation leaves the store as it was, and some budget always suffices (seeded)
	static immutable string[3] sources = [
		"x : std.u8 = 5\nns : namespace = {\n\ty : T\n}\n",
		"f : (a: T, b: U = 2) -> V = {\n\t_ : _ = std.return(a)\n}\ns : std.byte_pointer = \"hi\\n\"\n",
		"a : T = \nb : T = 2\n",
	];
	auto random = fp.algorithms.createRandom(0xD01C0);
	foreach (source; sources) {
		auto whole = ecrs.context.create();
		scope(exit) ecrs.context.free(whole);
		doir.core.strings.Strings wholeStrings;
		scope(exit) doir.core.strings.free(wholeStrings);
		doir.core.positions.Positions wholePositions;
		scope(exit) doir.core.positions.free(wholePositions);
		immutable expected = parse(whole, wholeStrings, wholePositions, source).get;
		immutable entities = checkTree(whole, wholePositions, expected.root, source);

		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		immutable spare = ecrs.context.addEntity(store);
		assert(spare != ecrs.registry.invalidEntity, "spare != ecrs.registry.invalidEntity");

		for (size_t budget = 0;; budget += 1 + fp.algorithms.randomBelow(random, 3)) {
			immutable before = ecrs.context.entityCount(store);
			auto allocator = fp.testing.limitAllocations(budget);
			auto parsed = parse(store, strings, positions, source);
			fp.testing.restoreAllocator(allocator);
			if (parsed.isNull) {
				assert(ecrs.context.entityCount(store) == before, "a refused parse left entities behind");
				continue;
			}
			assert(parsed.get.errors == expected.errors, "parsed.get.errors == expected.errors");

			assert(checkTree(store, positions, parsed.get.root, source) == entities, "checkTree(store, positions, parsed.get.root, source) == entities");

			break;
		}
	}
}
