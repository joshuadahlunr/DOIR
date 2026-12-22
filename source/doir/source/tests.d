/// Unit tests for `doir.source`.
module doir.source.tests;

version(unittest):


static import bc.threadpool;
static import diagnose;
static import doir.components.query;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import doir.engine.locations;
static import doir.query;
import doir.source.commits : blockCommits, chunkBytes, commit, commitEdit, commitFiles, committing, deferBuilds, FileCommit, largeCommits, largeFallbacks, maxEdits, mergedPieces;
import doir.source.files : addFile, BlockTree, foundBefore, LocatedError, reportSyntaxErrors, rootOf, syntaxErrorCount, textOf, validateInvariants;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
static import ecrs.tree;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.tree;
static import std.algorithm.sorting;
static import std.typecons;

version(unittest) static import doir.core.parse;
version(unittest) static import fp.io;
version(unittest) static import fp.lifecycle;
version(unittest) static import fp.testing;


@nogc nothrow:


version(unittest) {
	private __gshared int valueRuns, lookupRuns, useRuns, fileRuns;

	// Reads a declaration's literal.
	private struct ValueOf {
		alias Key = ecrs.relation.Relation!1;
		alias Value = ulong;
		static ulong compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++valueRuns;
			doir.query.read(engine, key.related[0]);
			auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*engine.store, key.related[0]);
			return value is null ? ulong.max : value.integerValue;
		}
	}

	// Finds `name` in `block`, then in the blocks enclosing it (R-Shadow).
	private struct Lookup {
		struct Key {
			mixin ecrs.relation.Relates!"block";
			doir.core.strings.StringId name;
		}
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++lookupRuns;
			doir.query.read(engine, key.block);
			foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, key.block).related)) {
				const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*engine.store, entity);
				if (name !is null && name.value == key.name) return Value([entity]);
			}
			auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*engine.store, key.block);
			if (parent is null) return Value([ecrs.registry.invalidEntity]);
			return *doir.query.query!Lookup(engine, Key([parent.parent], key.name));
		}
	}

	// Depends on a lookup's answer only.
	private struct UsesLookup {
		alias Key = Lookup.Key;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++useRuns;
			return *doir.query.query!Lookup(engine, key);
		}
	}

	// Stands in for an evaluation that reads its own source location (AT-Source): it depends on the file's text.
	private struct ReadsFile {
		alias Key = ecrs.relation.Relation!1;
		alias Value = size_t;
		static size_t compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
			++fileRuns;
			doir.query.read(engine, key.related[0]);
			return fp.rope.size(textOf(engine, key.related[0]));
		}
	}

	// The entity at dotted path `path` below `block`.
	private ecrs.registry.EntityId named(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId block, const(char)[] path) {
		size_t dot = 0;
		while (dot < path.length && path[dot] != '.') ++dot;
		foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, block).related)) {
			auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*engine.store, entity);
			if (name is null || doir.core.strings.text(strings, name.value) != path[0 .. dot]) continue;
			return dot == path.length ? entity : named(engine, strings, entity, path[dot + 1 .. $]);
		}
		return ecrs.registry.invalidEntity;
	}

	// Every parsed entity below `block`, in preorder, parts after their declaration.
	private void collect(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) out_) {
		foreach (entity; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, block).related)) {
			assert(fp.dynarray.pushBack(out_, entity), "fp.dynarray.pushBack(out_, e)");
			if (auto parts = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*engine.store, entity))
				foreach (part; fp.dynarray.slice(parts.related)) assert(fp.dynarray.pushBack(out_, part), "fp.dynarray.pushBack(out_, part)");
			if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*engine.store, entity)) collect(engine, entity, out_);
		}
	}

	// Whether `a`, in `engine`'s store, and `b`, in `other`, hold the same declarations, each with the same parsed components and span.
	// bounded: the nesting the skim allows (IL-Nest)
	private bool sameDeclarations(ref ecrs.context.Context store, ecrs.registry.EntityId first, ref ecrs.context.Context other, ecrs.registry.EntityId second, size_t depth = 0) {
		assert(depth <= doir.core.limits.maxNesting + 1, "comparing trees deeper than the skim allows (IL-Nest)");
		static foreach (C; imported!"std.meta".AliasSeq!(doir.core.components.ast.Name, doir.core.components.source.SourceSpan, doir.core.components.ast.Flags, doir.core.components.ast.ConstantVal, doir.core.components.ast.LookupTypeOf, doir.core.components.ast.LookupValue, doir.core.components.ast.LookupCall, doir.core.components.ast.LookupFunctionInputs, doir.core.components.ast.LookupAlias, doir.core.components.source.SourceAnnotation, doir.core.components.source.LexicalPosition)) {{
			auto firstDecl = ecrs.context.findComponent!C(store, first), secondDecl = ecrs.context.findComponent!C(other, second);
			if ((firstDecl is null) != (secondDecl is null) || (firstDecl !is null && !fp.lifecycle.equal(*firstDecl, *secondDecl))) return false;
		}}
		if (ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(store, first) != ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(other, second)) return false;
		auto firstDecl = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, first), secondDecl = ecrs.context.findComponent!(doir.core.components.ast.Block)(other, second);
		if ((firstDecl is null) != (secondDecl is null)) return false;
		if (firstDecl is null) return true;
		auto left = fp.dynarray.slice(firstDecl.related), right = fp.dynarray.slice(secondDecl.related);
		if (left.length != right.length) return false;
		foreach (i; 0 .. left.length)
			if (!sameDeclarations(store, left[i], other, right[i], depth + 1)) return false;
		return true;
	}

	private __gshared fp.dynarray.DynamicArray!char locatedBytes;

	// `e`'s text, valid until the next call.
	private const(char)[] located(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, ecrs.registry.EntityId entity) {
		const at = doir.engine.locations.fileRange(*engine.store, entity).get.bytes;
		immutable length = at.endByte - at.startByte;
		assert(fp.dynarray.growToSize(locatedBytes, length ? length : 1) !is null, "fp.dynarray.growToSize(locatedBytes, length ? length : 1)...");
		fp.rope.copy(textOf(engine, file), at.startByte, at.endByte, locatedBytes[0 .. length]);
		return locatedBytes[0 .. length];
	}

	// Whether `file`'s committed text is `expected`.
	private bool textIs(ref doir.query.QueryEngine engine, ecrs.registry.EntityId file, const(char)[] expected) {
		return fp.rope.equal(textOf(engine, file), expected);
	}

	// The revisions of `entities`, to compare across a commit.
	private fp.dynarray.DynamicArray!(doir.query.Revision) revisions(ref doir.query.QueryEngine engine, const(ecrs.registry.EntityId)[] entities) {
		fp.dynarray.DynamicArray!(doir.query.Revision) out_;
		foreach (entity; entities) assert(fp.dynarray.pushBack(out_, doir.query.changedAt(engine, entity)), "fp.dynarray.pushBack(out_, doir.query.changedAt(engi...");
		return out_;
	}
}

@system unittest { // the corpus parses, and every parsed entity's location slices back to its text
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);

	foreach (path; ["std/standard.doir", "std/standard.emulated.doir", "tests/legacy/test.doir", "tests/legacy/test_call.doir"]) {
		auto text = fp.io.readFile(path).get;
		scope(exit) fp.string.free(text);
		immutable file = addFile(engine, strings, path);
		assert(commit(engine, strings, file, fp.string.slice(text)) == 0, "commit(engine, strings, file, fp.string.slice(text)) == 0");

		doir.core.syntax.parser.Syntax syntax;
		scope(exit) doir.core.syntax.parser.free(syntax);
		assert(doir.core.syntax.parser.skim(fp.string.slice(text), syntax), "doir.core.syntax.parser.skim(fp.string.slice(text), syntax)");
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) all;
		scope(exit) fp.dynarray.free(all);
		collect(engine, rootOf(engine, file), all);

		// Declarations come in the records' preorder; parts slice to a function type or a parameter.
		size_t rootEntity = 0;
		foreach (entity; fp.dynarray.slice(all)) {
			auto span = located(engine, file, entity);
			if (ecrs.context.hasComponent!(doir.components.source.SyntaxHash)(store, entity)) {
				immutable record = syntax.records[rootEntity++];
				assert(span == fp.string.slice(text)[record.spanStart .. record.spanEnd], "span == fp.string.slice(text)[record.spanStart .. record....");
				if (auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity)) {
					const spelled = doir.core.strings.text(strings, name.value);
					immutable matches = (span.length >= spelled.length && span[0 .. spelled.length] == spelled)
						|| (span.length >= 7 && span[0 .. 7] == "export ")
						|| (span.length >= 9 && span[0 .. 9] == "internal ");
					assert(matches, "declaration span starts with its name or visibility modifier");
				}
			} else if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity)) {
				assert(span[0] == '(', "function type span starts with '('");
				assert(span[$ - 1] != ' ', "function type span does not end with space");
			} else {
				const spelled = doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(store, entity).value);
				assert(span == "_" || span[0 .. spelled.length] == spelled, "span == \"_\" || span[0 .. spelled.length] == spelled");
			}
		}
		assert(rootEntity == fp.dynarray.size(syntax.records), "r == fp.dynarray.size(syntax.records)");
		assert(located(engine, file, rootOf(engine, file)) == fp.string.slice(text), "located(engine, file, rootOf(engine, file)) == fp.string....");

		// DOIRcore's one-shot parse builds the same declarations as the incremental commit, sharing strings and positions so names and order keys compare as ids.
		auto alone = ecrs.context.create();
		scope(exit) ecrs.context.free(alone);
		immutable parsed = doir.core.parse.parse(alone, strings, engine.positions, fp.string.slice(text)).get;
		assert(parsed.errors == 0, "parsed.errors == 0");
		assert(sameDeclarations(store, rootOf(engine, file), alone, parsed.root), "sameDeclarations(store, rootOf(engine, file), alone, pars...");
	}

	// Order keys follow preorder across a whole file.
	immutable standard = addFile(engine, strings, "again.doir");
	auto text = fp.io.readFile("std/standard.doir").get;
	scope(exit) fp.string.free(text);
	assert(commit(engine, strings, standard, fp.string.slice(text)) == 0, "commit(engine, strings, standard, fp.string.slice(text)) ...");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) all;
	scope(exit) fp.dynarray.free(all);
	collect(engine, rootOf(engine, standard), all);
	doir.core.positions.Position last = doir.core.positions.root;
	foreach (entity; fp.dynarray.slice(all)) {
		auto at = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(store, entity);
		if (at is null) continue;
		assert(doir.core.positions.precedes(engine.positions, last, at.at), "doir.core.positions.precedes(engine.positions, last, at.at)");
		last = at.at;
	}
}

@system unittest { // reparsing: what an edit keeps, changes and re-runs
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	immutable file = addFile(engine, strings, "edit.doir");

	immutable original =
		"a : T = 1\n" ~
		"f : (x: T, y: T) -> T = {\n" ~
		"\t_ : _ = std.print(x)\n" ~
		"\t_ : _ = std.return(y)\n" ~
		"}\n" ~
		"ns : namespace = {\n" ~
		"\tb : T = 2\n" ~
		"\tinner : block = {\n" ~
		"\t\tc : T = 3\n" ~
		"\t\t_ : _ = std.block_result(b)\n" ~
		"\t}\n" ~
		"}\n";
	assert(commit(engine, strings, file, original) == 0, "commit(engine, strings, file, original) == 0");
	immutable root = rootOf(engine, file);
	immutable first = named(engine, strings, root, "a"), f = named(engine, strings, root, "f"), ns = named(engine, strings, root, "ns");
	immutable second = named(engine, strings, root, "ns.b"), inner = named(engine, strings, root, "ns.inner"), c = named(engine, strings, root, "ns.inner.c");
	immutable print = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related[0], ret = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related[1], yield = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, inner).related[1];
	immutable functionType = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, f).type;
	immutable firstDecl = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[0];

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) all;
	scope(exit) fp.dynarray.free(all);
	collect(engine, root, all);
	immutable everything = fp.dynarray.size(all);
	assert(everything == 12, "everything == 12"); // a, f, its type and two parameters, two statements, ns, b, inner, c, the yield

	immutable bName = doir.core.strings.intern(strings, "b");
	void demandAll() {
		assert(*doir.query.query!ValueOf(engine, ValueOf.Key([first])) == 1, "*doir.query.query!ValueOf(engine, ValueOf.Key([a])) == 1");
		assert(*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 3, "*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 3");
		assert(doir.query.query!UsesLookup(engine, UsesLookup.Key([inner], bName)).related[0] == second, "doir.query.query!UsesLookup(engine, UsesLookup.Key([inner...");
		assert(*doir.query.query!ReadsFile(engine, ReadsFile.Key([file])) == fp.rope.size(textOf(engine, file)), "*doir.query.query!ReadsFile(engine, ReadsFile.Key([file])...");
	}
	void counts(int value, int lookup, int use, int reads) {
		assert(valueRuns == value, "valueRuns == value");
		assert(lookupRuns == lookup, "lookupRuns == lookup");
		assert(useRuns == use, "useRuns == use");
		assert(fileRuns == reads, "fileRuns == reads");
		valueRuns = lookupRuns = useRuns = fileRuns = 0;
	}
	demandAll();
	counts(2, 2, 1, 1); // the lookup of b runs in inner, then in ns

	// Reparsing unchanged text builds nothing, keeps every id and changes no ChangedAt, so nothing re-runs.
	auto before = revisions(engine, fp.dynarray.slice(all));
	scope(exit) fp.dynarray.free(before);
	doir.query.Revision was(ecrs.registry.EntityId entity) {
		foreach (i, old; fp.dynarray.slice(all)) {
			if (old == entity) return before[i];
		}
		assert(false, "false");
	}
	immutable keyOfA = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, first).at;
	doir.core.syntax.parser.builds = 0;
	assert(commit(engine, strings, file, original) == 0, "commit(engine, strings, file, original) == 0");
	assert(doir.core.syntax.parser.builds == 0, "doir.core.syntax.parser.builds == 0");
	{
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) again;
		scope(exit) fp.dynarray.free(again);
		collect(engine, root, again);
		assert(fp.dynarray.slice(again) == fp.dynarray.slice(all), "fp.dynarray.slice(again) == fp.dynarray.slice(all)");
		auto now = revisions(engine, fp.dynarray.slice(again));
		scope(exit) fp.dynarray.free(now);
		assert(fp.dynarray.slice(now) == fp.dynarray.slice(before), "fp.dynarray.slice(now) == fp.dynarray.slice(before)");
	}
	demandAll();
	counts(0, 0, 0, 0);

	// A blank line and a comment above `a` move every span, but keep its order key and ChangedAt; only the file's readers re-run.
	enum moved = "\n// a comment\n" ~ original;
	doir.core.syntax.parser.builds = 0;
	assert(commit(engine, strings, file, moved) == 0, "commit(engine, strings, file, moved) == 0");
	assert(doir.core.syntax.parser.builds == 0, "doir.core.syntax.parser.builds == 0"); // every declaration's text is unchanged, so each is skipped whole
	assert(named(engine, strings, root, "a") == first, "named(engine, strings, root, \"a\") == a");
	assert(ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, first).at == keyOfA, "ecrs.context.getComponent!(doir.core.components.source.Le...");
	foreach (i, entity; fp.dynarray.slice(all)) assert(doir.query.changedAt(engine, entity) == before[i], "doir.query.changedAt(engine, e) == before[i]");
	assert(located(engine, file, first) == "a : T = 1", "located(engine, file, a) == \"a : T = 1\"");
	assert(located(engine, file, firstDecl) == "x: T", "located(engine, file, x) == \"x: T\"");
	demandAll();
	counts(0, 0, 0, 1);

	// A comment inside a declaration changes no ChangedAt, and keeps its parts, whose spans follow the text.
	enum commented = "\n// a comment\n" ~
		"a : T = 1\n" ~
		"f : (x: T, /* the second */ y: T) -> T = {\n" ~
		original["a : T = 1\nf : (x: T, y: T) -> T = {\n".length .. $];
	doir.core.syntax.parser.builds = 0;
	assert(commit(engine, strings, file, commented) == 0, "commit(engine, strings, file, commented) == 0");
	assert(doir.core.syntax.parser.builds == 1, "doir.core.syntax.parser.builds == 1"); // f alone, for its parameters' spans
	{
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) again;
		scope(exit) fp.dynarray.free(again);
		collect(engine, root, again);
		assert(fp.dynarray.slice(again) == fp.dynarray.slice(all), "fp.dynarray.slice(again) == fp.dynarray.slice(all)");
		foreach (i, entity; fp.dynarray.slice(again)) assert(doir.query.changedAt(engine, entity) == before[i], "doir.query.changedAt(engine, e) == before[i]");
		immutable secondDecl = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[1];
		assert(located(engine, file, secondDecl) == "y: T", "located(engine, file, y) == \"y: T\"");
		assert(located(engine, file, functionType) == "(x: T, /* the second */ y: T) -> T", "located(engine, file, functionType) == \"(x: T, /* the sec...");
	}
	demandAll();
	counts(0, 0, 0, 1);

	// Editing one declaration's value re-runs only its readers, and changes only its ChangedAt.
	enum edited = "a : T = 5\n" ~ original["a : T = 1\n".length .. $];
	assert(commit(engine, strings, file, edited) == 0, "commit(engine, strings, file, edited) == 0");
	assert(named(engine, strings, root, "a") == first, "named(engine, strings, root, \"a\") == a");
	assert(doir.query.changedAt(engine, first) == engine.revision, "doir.query.changedAt(engine, a) == engine.revision");
	foreach (i, entity; fp.dynarray.slice(all)) {
		if (entity != first) assert(doir.query.changedAt(engine, entity) == before[i], "doir.query.changedAt(engine, e) == before[i]");
	}
	assert(*doir.query.query!ValueOf(engine, ValueOf.Key([first])) == 5, "*doir.query.query!ValueOf(engine, ValueOf.Key([a])) == 5");
	assert(*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 3, "*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 3");
	assert(doir.query.query!UsesLookup(engine, UsesLookup.Key([inner], bName)).related[0] == second, "doir.query.query!UsesLookup(engine, UsesLookup.Key([inner...");
	counts(1, 0, 0, 0);

	// Editing inside a block changes the nested declaration, not the one around it.
	enum deeper = edited[0 .. $ - "\t\tc : T = 3\n\t\t_ : _ = std.block_result(b)\n\t}\n}\n".length] ~ "\t\tc : T = 4\n\t\t_ : _ = std.block_result(b)\n\t}\n}\n";
	doir.core.syntax.parser.builds = 0;
	assert(commit(engine, strings, file, deeper) == 0, "commit(engine, strings, file, deeper) == 0");
	assert(doir.core.syntax.parser.builds == 1, "doir.core.syntax.parser.builds == 1"); // c alone: ns and inner are descended, not rebuilt
	assert(named(engine, strings, root, "ns.inner.c") == c, "named(engine, strings, root, \"ns.inner.c\") == c");
	assert(doir.query.changedAt(engine, c) == engine.revision, "doir.query.changedAt(engine, c) == engine.revision");
	assert(doir.query.changedAt(engine, inner) == was(inner), "doir.query.changedAt(engine, inner) == was(inner)");
	assert(doir.query.changedAt(engine, ns) == was(ns), "doir.query.changedAt(engine, ns) == was(ns)");
	assert(*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 4, "*doir.query.query!ValueOf(engine, ValueOf.Key([c])) == 4");
	counts(1, 0, 0, 0);

	// A comment inside a namespace builds nothing, and what follows it is located at its new place.
	enum spaced = deeper[0 .. "a : T = 5\n".length + "f : (x: T, y: T) -> T = {\n\t_ : _ = std.print(x)\n\t_ : _ = std.return(y)\n}\nns : namespace = {\n".length] ~ "\t// note\n" ~ deeper["a : T = 5\nf : (x: T, y: T) -> T = {\n\t_ : _ = std.print(x)\n\t_ : _ = std.return(y)\n}\nns : namespace = {\n".length .. $];
	doir.core.syntax.parser.builds = 0;
	assert(commit(engine, strings, file, spaced) == 0, "commit(engine, strings, file, spaced) == 0");
	assert(doir.core.syntax.parser.builds == 0, "doir.core.syntax.parser.builds == 0");
	assert(doir.query.changedAt(engine, ns) == was(ns), "doir.query.changedAt(engine, ns) == was(ns)");
	assert(located(engine, file, c) == "c : T = 4", "located(engine, file, c) == \"c : T = 4\"");
	assert(located(engine, file, second) == "b : T = 2", "located(engine, file, b) == \"b : T = 2\"");
	assert(commit(engine, strings, file, deeper) == 0, "commit(engine, strings, file, deeper) == 0");

	// Inserting a declaration marks its block: lookups through it re-run, and early cutoff stops them when nothing is shadowed.
	enum inserted = deeper[0 .. $ - "\t\t_ : _ = std.block_result(b)\n\t}\n}\n".length] ~ "\t\td : T = 9\n\t\t_ : _ = std.block_result(b)\n\t}\n}\n";
	assert(commit(engine, strings, file, inserted) == 0, "commit(engine, strings, file, inserted) == 0");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, inner).related) == 3, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, inner).related[2] == yield, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(doir.query.changedAt(engine, inner) == engine.revision, "doir.query.changedAt(engine, inner) == engine.revision");
	assert(doir.query.query!UsesLookup(engine, UsesLookup.Key([inner], bName)).related[0] == second, "doir.query.query!UsesLookup(engine, UsesLookup.Key([inner...");
	counts(0, 1, 0, 0);

	// A new name that shadows the one found re-runs the lookup's dependents too (R-Shadow).
	enum shadowing = inserted[0 .. $ - "\t\t_ : _ = std.block_result(b)\n\t}\n}\n".length] ~ "\t\tb : T = 8\n\t\t_ : _ = std.block_result(b)\n\t}\n}\n";
	assert(commit(engine, strings, file, shadowing) == 0, "commit(engine, strings, file, shadowing) == 0");
	immutable shadow = named(engine, strings, root, "ns.inner.b");
	assert(shadow != ecrs.registry.invalidEntity, "shadow != ecrs.registry.invalidEntity");
	assert(shadow != second, "shadow != b");
	assert(doir.query.query!UsesLookup(engine, UsesLookup.Key([inner], bName)).related[0] == shadow, "doir.query.query!UsesLookup(engine, UsesLookup.Key([inner...");
	counts(0, 1, 1, 0);

	// An inserted `_` declaration between two others matches both of them.
	enum statements = shadowing[0 .. "a : T = 5\nf : (x: T, y: T) -> T = {\n".length] ~ "\t_ : _ = std.print(x)\n\t_ : _ = std.log(x)\n\t_ : _ = std.return(y)\n}\n" ~ shadowing["a : T = 5\nf : (x: T, y: T) -> T = {\n\t_ : _ = std.print(x)\n\t_ : _ = std.return(y)\n}\n".length .. $];
	assert(commit(engine, strings, file, statements) == 0, "commit(engine, strings, file, statements) == 0");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related) == 3, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related[0] == print, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related[2] == ret, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(doir.query.changedAt(engine, print) == was(print), "doir.query.changedAt(engine, print) == was(print)");
	assert(doir.query.changedAt(engine, ret) == was(ret), "doir.query.changedAt(engine, ret) == was(ret)");
	assert(doir.query.changedAt(engine, f) == engine.revision, "doir.query.changedAt(engine, f) == engine.revision");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, f).type == functionType, "ecrs.context.getComponent!(doir.core.components.ast.TypeO..."); // f was not rebuilt: its body is not its hash

	// Reordering keeps both ids; one keeps its order key, the moved one gets a new key and is marked changed.
	enum reordered = statements[0 .. "a : T = 5\n".length] ~ "zz : T = 7\n" ~ statements["a : T = 5\n".length .. $];
	assert(commit(engine, strings, file, reordered) == 0, "commit(engine, strings, file, reordered) == 0");
	immutable zz = named(engine, strings, root, "zz");
	enum swapped = "zz : T = 7\n" ~ reordered[0 .. "a : T = 5\n".length] ~ reordered["a : T = 5\nzz : T = 7\n".length .. $];
	assert(commit(engine, strings, file, swapped) == 0, "commit(engine, strings, file, swapped) == 0");
	assert(named(engine, strings, root, "zz") == zz, "named(engine, strings, root, \"zz\") == zz");
	assert(named(engine, strings, root, "a") == first, "named(engine, strings, root, \"a\") == a");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[0] == zz, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[1] == first, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(doir.core.positions.precedes(engine.positions, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, zz).at, ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(store, first).at), "doir.core.positions.precedes(engine.positions, ecrs.conte...");
	assert(doir.query.changedAt(engine, zz) == engine.revision, "doir.query.changedAt(engine, zz) == engine.revision");
	assert(doir.query.changedAt(engine, first) != engine.revision, "doir.query.changedAt(engine, a) != engine.revision");
	assert(doir.query.changedAt(engine, root) == engine.revision, "doir.query.changedAt(engine, root) == engine.revision");

	// Renaming is a new key: the old entity is removed and a new one made; a removed declaration leaves its block.
	enum renamed = "zz : T = 7\nalpha : T = 5\n" ~ swapped["zz : T = 7\na : T = 5\n".length .. $];
	assert(commit(engine, strings, file, renamed) == 0, "commit(engine, strings, file, renamed) == 0");
	assert(named(engine, strings, root, "a") == ecrs.registry.invalidEntity, "named(engine, strings, root, \"a\") == ecrs.registry.invali...");
	assert(named(engine, strings, root, "alpha") != ecrs.registry.invalidEntity, "named(engine, strings, root, \"alpha\") != ecrs.registry.in...");
	enum removed = renamed["zz : T = 7\n".length .. $];
	assert(commit(engine, strings, file, removed) == 0, "commit(engine, strings, file, removed) == 0");
	assert(named(engine, strings, root, "zz") == ecrs.registry.invalidEntity, "named(engine, strings, root, \"zz\") == ecrs.registry.inval...");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related) == 3, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");

	// A parameter edit rebuilds the function's type in its old parts, keeping their ids.
	enum retyped = removed[0 .. "alpha : T = 5\n".length] ~ "f : (x: U, y: T) -> T = {\n" ~ removed["alpha : T = 5\nf : (x: T, y: T) -> T = {\n".length .. $];
	assert(commit(engine, strings, file, retyped) == 0, "commit(engine, strings, file, retyped) == 0");
	assert(named(engine, strings, root, "f") == f, "named(engine, strings, root, \"f\") == f");
	assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, f).type == functionType, "ecrs.context.getComponent!(doir.core.components.ast.TypeO...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[0] == firstDecl, "ecrs.context.getComponent!(doir.core.components.ast.Funct...");
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(store, firstDecl).name) == "U", "doir.core.strings.text(strings, ecrs.context.getComponent...");
	assert(doir.query.changedAt(engine, f) == engine.revision, "doir.query.changedAt(engine, f) == engine.revision");
	assert(doir.query.changedAt(engine, firstDecl) == engine.revision, "doir.query.changedAt(engine, x) == engine.revision");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related) == 3, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, f).related[0] == print, "ecrs.context.getComponent!(doir.core.components.ast.Block..."); // the body was matched, not rebuilt

	// A declaration that changes kind keeps its entity; its new block's contents are new.
	enum kind = "alpha : namespace = {\n\tk : T\n}\n" ~ retyped["alpha : T = 5\n".length .. $];
	immutable alpha = named(engine, strings, root, "alpha");
	assert(commit(engine, strings, file, kind) == 0, "commit(engine, strings, file, kind) == 0");
	assert(named(engine, strings, root, "alpha") == alpha, "named(engine, strings, root, \"alpha\") == alpha");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, alpha), "!ecrs.context.hasComponent!(doir.core.components.ast.Cons...");
	assert(named(engine, strings, root, "alpha.k") != ecrs.registry.invalidEntity, "named(engine, strings, root, \"alpha.k\") != ecrs.registry....");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(store, alpha).flags == doir.core.components.ast.Flags.Namespace, "ecrs.context.getComponent!(doir.core.components.ast.Flags...");

	// A syntax error drops only the broken declaration; fixing it brings it back.
	enum broken = kind[0 .. $ - "}\n".length] ~ "\toops : = 1\n}\n";
	assert(commit(engine, strings, file, broken) == 1, "commit(engine, strings, file, broken) == 1");
	assert(named(engine, strings, root, "ns.b") == second, "named(engine, strings, root, \"ns.b\") == b");
	assert(named(engine, strings, root, "ns.inner.c") == c, "named(engine, strings, root, \"ns.inner.c\") == c");
	assert(commit(engine, strings, file, kind) == 0, "commit(engine, strings, file, kind) == 0");
	assert(named(engine, strings, root, "ns.b") == second, "named(engine, strings, root, \"ns.b\") == b");

	// Dropping a parameter rebuilds the type in fewer parts, removing the one left over.
	immutable secondDecl = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related[1];
	enum unary = "alpha : namespace = {\n\tk : T\n}\nf : (x: U) -> T = {\n" ~ retyped["alpha : T = 5\nf : (x: U, y: T) -> T = {\n".length .. $];
	assert(commit(engine, strings, file, unary) == 0, "commit(engine, strings, file, unary) == 0");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(store, functionType).related) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	assert(!ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, secondDecl), "!ecrs.context.hasComponent!(doir.core.components.ast.Pare...");

	// Removing a declaration removes its parts and everything nested in its block.
	assert(commit(engine, strings, file, "alpha : namespace = {\n\tk : T\n}\n") == 0, "commit(engine, strings, file, \"alpha : namespace = {\\n\\tk...");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	immutable ecrs.registry.EntityId[7] gone = [f, functionType, firstDecl, ns, second, inner, c];
	foreach (entity; gone) {
		assert(!ecrs.context.hasComponent!(doir.components.source.SyntaxHash)(store, entity), "removed entity has no SyntaxHash");
		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, entity), "removed entity has no Parent");
	}
}

@system unittest { // reopened namespaces match by occurrence, and unnamed declarations by alignment
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	immutable file = addFile(engine, strings, "merge.doir");

	assert(commit(engine, strings, file, "m : namespace = {\n\tx : T = 1\n}\nm : namespace = {\n\ty : T = 2\n}\n") == 0, "commit(engine, strings, file, \"m : namespace = {\\n\\tx : T...");
	immutable root = rootOf(engine, file);
	immutable first = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[0], second = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[1];
	immutable secondDecl = ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, second).related[0];
	assert(commit(engine, strings, file, "m : namespace = {\n\tx : T = 1\n}\nm : namespace = {\n\ty : T = 3\n}\n") == 0, "commit(engine, strings, file, \"m : namespace = {\\n\\tx : T...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[0] == first, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, root).related[1] == second, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(ecrs.context.getComponent!(doir.core.components.ast.Block)(*engine.store, second).related[0] == secondDecl, "ecrs.context.getComponent!(doir.core.components.ast.Block...");
	assert(doir.query.changedAt(engine, secondDecl) == engine.revision, "doir.query.changedAt(engine, y) == engine.revision");
	assert(doir.query.changedAt(engine, first) != engine.revision, "doir.query.changedAt(engine, first) != engine.revision");

	// Alignment: unchanged runs at both ends, and the longest common run in the middle.
	fp.dynarray.DynamicArray!(size_t[2]) pairs;
	scope(exit) fp.dynarray.free(pairs);
	static immutable ulong[6] before = [1, 2, 3, 4, 5, 6], after = [1, 3, 9, 4, 6, 7];
	assert(fp.algorithms.commonSubsequence(before[], after[], maxEdits, pairs), "fp.algorithms.commonSubsequence(before[], after[], maxEdi...");
	assert(fp.dynarray.slice(pairs) == cast(size_t[2][]) [[0, 0], [2, 1], [3, 3], [5, 4]], "fp.dynarray.slice(pairs) == cast(size_t[2][]) [[0, 0], [2...");
	fp.dynarray.clear(pairs);
	assert(fp.algorithms.commonSubsequence(before[], before[], maxEdits, pairs), "fp.algorithms.commonSubsequence(before[], before[], maxEd...");
	assert(fp.dynarray.size(pairs) == 6, "fp.dynarray.size(pairs) == 6");
	fp.dynarray.clear(pairs);
	assert(fp.algorithms.commonSubsequence(before[0 .. 0], before[], maxEdits, pairs), "fp.algorithms.commonSubsequence(before[0 .. 0], before[],...");
	assert(fp.dynarray.size(pairs) == 0, "fp.dynarray.size(pairs) == 0");
}

@system unittest { // diagnostics: syntax errors at their position, query diagnostics at their subject, annotations instead of either, each pointed at with a hint
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	engine.diagnostics = &manager;
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	immutable file = addFile(engine, strings, "diag.doir");

	assert(commit(engine, strings, file, "a : T = 1\n\nb : = 2\nc : T = 3 <\"gen.doir\":7:2>\n") == 1, "commit(engine, strings, file, \"a : T = 1\\n\\nb : = 2\\nc : ...");
	assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");
	assert(reportSyntaxErrors(engine, file, manager), "reportSyntaxErrors(engine, file, manager)");
	assert(fp.dynarray.size(manager.diagnostics) == 1, "fp.dynarray.size(manager.diagnostics) == 1");
	assert(manager.diagnostics[0].location.lineColumn.file == "diag.doir", "manager.diagnostics[0].location.lineColumn.file == \"diag....");
	assert(manager.diagnostics[0].location.lineColumn.start == diagnose.LineColumn(3, 5), "manager.diagnostics[0].location.lineColumn.start == diagn...");
	assert(fp.string.slice(manager.diagnostics[0].message) == "syntax error, unexpected '=' where the declared type should be", "fp.string.slice(manager.diagnostics[0].message) == \"synta...");
	assert(fp.dynarray.size(manager.diagnostics[0].annotations) == 1, "fp.dynarray.size(manager.diagnostics[0].annotations) == 1");
	assert(manager.diagnostics[0].annotations[0].range.lineColumn.start == diagnose.LineColumn(3, 5), "manager.diagnostics[0].annotations[0].range.lineColumn.st...");
	assert(fp.string.slice(manager.diagnostics[0].annotations[0].message) == "insert a type or `_` here", "fp.string.slice(manager.diagnostics[0].annotations[0].mes...");
	assert(fp.string.slice(manager.diagnostics[0].note) == "Every declaration names its type between `:` and `=`. Write `_` there to have the compiler work the type out, as in `count : _ = 5`.", "fp.string.slice(manager.diagnostics[0].note) == \"Every de..."); // the explanation is the closing note

	// The hint is drawn at the subject, and each related entity gets an annotation, naming its file when it is another.
	immutable root = rootOf(engine, file);
	immutable first = named(engine, strings, root, "a"), c = named(engine, strings, root, "c");
	immutable doir.core.diagnostics.Related[1] toC = [doir.core.diagnostics.Related([c], "c is involved")], toA = [doir.core.diagnostics.Related([first], "a is involved")];
	assert(doir.query.report(engine, first, diagnose.Kind.warning, "about a", "fix a", toC[]), "doir.query.report(engine, a, diagnose.Kind.warning, \"abou...");
	const aboutA = &manager.diagnostics[1];
	assert(aboutA.location.lineColumn.start == diagnose.LineColumn(1, 1), "aboutA.location.lineColumn.start == diagnose.LineColumn(1...");
	assert(aboutA.location.lineColumn.end == diagnose.LineColumn(1, 10), "aboutA.location.lineColumn.end == diagnose.LineColumn(1, 10)");
	assert(aboutA.note.isNull, "aboutA.note.isNull");
	assert(fp.dynarray.size(aboutA.annotations) == 2, "fp.dynarray.size(aboutA.annotations) == 2");
	assert(aboutA.annotations[0].range.lineColumn.start == diagnose.LineColumn(1, 1), "aboutA.annotations[0].range.lineColumn.start == diagnose....");
	assert(aboutA.annotations[0].range.lineColumn.file is null, "aboutA.annotations[0].range.lineColumn.file is null");
	assert(fp.string.slice(aboutA.annotations[0].message) == "fix a", "fp.string.slice(aboutA.annotations[0].message) == \"fix a\"");
	assert(aboutA.annotations[1].range.lineColumn.start == diagnose.LineColumn(7, 2), "aboutA.annotations[1].range.lineColumn.start == diagnose....");
	assert(aboutA.annotations[1].range.lineColumn.file == "gen.doir", "aboutA.annotations[1].range.lineColumn.file == \"gen.doir\"");
	assert(fp.string.slice(aboutA.annotations[1].message) == "c is involved", "fp.string.slice(aboutA.annotations[1].message) == \"c is i...");
	assert(doir.query.report(engine, c, diagnose.Kind.warning, "about c", "fix c", toA[]), "doir.query.report(engine, c, diagnose.Kind.warning, \"abou...");
	const aboutC = &manager.diagnostics[2];
	assert(aboutC.location.lineColumn.file == "gen.doir", "aboutC.location.lineColumn.file == \"gen.doir\"");
	assert(aboutC.location.lineColumn.start == diagnose.LineColumn(7, 2), "aboutC.location.lineColumn.start == diagnose.LineColumn(7...");
	assert(aboutC.annotations[0].range.lineColumn.start == diagnose.LineColumn(7, 2), "aboutC.annotations[0].range.lineColumn.start == diagnose....");
	assert(aboutC.annotations[1].range.lineColumn.file == "diag.doir", "aboutC.annotations[1].range.lineColumn.file == \"diag.doir\"");
	assert(aboutC.annotations[1].range.lineColumn.start == diagnose.LineColumn(1, 1), "aboutC.annotations[1].range.lineColumn.start == diagnose....");

	// A refused allocation loses the diagnostic whole, never a part of it.
	for (size_t budget = 0;; ++budget) {
		immutable before = fp.dynarray.size(manager.diagnostics);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable reported = doir.query.report(engine, first, diagnose.Kind.warning, "about a", "fix a", toC[]);
		fp.testing.restoreAllocator(allocator);
		if (!reported) {
			assert(fp.dynarray.size(manager.diagnostics) == before, "fp.dynarray.size(manager.diagnostics) == before");
			assert(engine.refused, "engine.refused");
			engine.refused = false;
			continue;
		}
		assert(budget > 0, "budget > 0");
		assert(fp.dynarray.size(manager.diagnostics[before].annotations) == 2, "fp.dynarray.size(manager.diagnostics[before].annotations)...");
		break;
	}

	// A missing closer points at the bracket it would close.
	diagnose.clear(manager);
	immutable open = addFile(engine, strings, "open.doir");
	assert(commit(engine, strings, open, "ns : namespace = {\n\tx : T = 1\n") == 1, "commit(engine, strings, open, \"ns : namespace = {\\n\\tx : ...");
	assert(reportSyntaxErrors(engine, open, manager), "reportSyntaxErrors(engine, open, manager)");
	const unclosed = &manager.diagnostics[0];
	assert(fp.dynarray.size(unclosed.annotations) == 2, "fp.dynarray.size(unclosed.annotations) == 2");
	assert(fp.string.slice(unclosed.annotations[0].message) == "insert `}` here to close the `{` left open", "fp.string.slice(unclosed.annotations[0].message) == \"inse...");
	assert(unclosed.annotations[1].range.lineColumn.start == diagnose.LineColumn(1, 18), "unclosed.annotations[1].range.lineColumn.start == diagnos...");
	assert(fp.string.slice(unclosed.annotations[1].message) == "opened here", "fp.string.slice(unclosed.annotations[1].message) == \"open...");

	// The annotation is the declaration's own: removing it from the text removes it from the entity.
	assert(commit(engine, strings, file, "a : T = 1\nc : T = 3\n") == 0, "commit(engine, strings, file, \"a : T = 1\\nc : T = 3\\n\") == 0");
	assert(!ecrs.context.hasComponent!(doir.core.components.source.SourceAnnotation)(store, named(engine, strings, root, "c")), "!ecrs.context.hasComponent!(doir.core.components.source.S...");
}

@system unittest { // a refused allocation anywhere in a commit rolls the store back to the previous commit and reports nothing
	static import ecrs.serialization;
	static immutable original = "a : T = 1\nns : namespace = {\n\tx : T = 2\n\tf : (p: T = 0) -> T\n}\n_ : _ = std.return(a)\n";
	// Each edit with its syntax errors: `ns` losing its block removes its contents, and an unclosed block points back at its `{`.
	static immutable edits = [
		"a : T = 1\nns : namespace = {\n\tx : U = 2\n\tnew : T\n\tf : (p: T = 1, q: T) -> T <\"g.doir\":1:1>\n}\nb : = 3\n",
		"// moved\nns : namespace = {\n\tf : (p: T = 0) -> T\n}\n_ : _ = std.return(a)\n_ : _ = std.block_result(a)\n",
		"",
		"a : T = 1\nns : T\n_ : _ = std.return(a)\n",
		"a : T = 1\nns : namespace = {\n\tx : T = 2\n",
	];
	static immutable size_t[edits.length] errors = [1, 0, 0, 0, 1];
	// Emptying the file allocates little: the skim, and the root's new entry list.
	static immutable size_t[edits.length] leastRefusals = [50, 50, 5, 25, 25];

	// A file's first commit and the `addFile` before it: a refusal in either leaves the store as it was.
	for (size_t budget = 0;; ++budget) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		const emptyOpt = ecrs.serialization.serialize(store);
		assert(!emptyOpt.isNull, "!emptyOpt.isNull");
		auto empty = emptyOpt.get;
		scope(exit) fp.dynarray.free(empty);

		auto allocator = fp.testing.limitAllocations(budget);
		immutable file = addFile(engine, strings, "r.doir");
		fp.testing.restoreAllocator(allocator);
		if (file == ecrs.registry.invalidEntity) {
			const afterOpt = ecrs.serialization.serialize(store);
			assert(!afterOpt.isNull, "!afterOpt.isNull");
			auto after = afterOpt.get;
			scope(exit) fp.dynarray.free(after);
			assert(fp.dynarray.slice(after) == fp.dynarray.slice(empty), "fp.dynarray.slice(after) == fp.dynarray.slice(empty)");
			continue;
		}
		const beforeOpt = ecrs.serialization.serialize(store);
		assert(!beforeOpt.isNull, "!beforeOpt.isNull");
		auto before = beforeOpt.get;
		scope(exit) fp.dynarray.free(before);
		allocator = fp.testing.limitAllocations(budget);
		immutable result = commit(engine, strings, file, original);
		fp.testing.restoreAllocator(allocator);
		if (result != fp.pointer.allocationRefused) {
			assert(result == 0, "result == 0");
			assert(textIs(engine, file, original), "textIs(engine, file, original)");
			break;
		}
		const afterOpt = ecrs.serialization.serialize(store);
		assert(!afterOpt.isNull, "!afterOpt.isNull");
		auto after = afterOpt.get;
		scope(exit) fp.dynarray.free(after);
		assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "fp.dynarray.slice(after) == fp.dynarray.slice(before)");
		assert(rootOf(engine, file) == ecrs.registry.invalidEntity, "rootOf(engine, file) == ecrs.registry.invalidEntity");
	}

	foreach (i, edit; edits) {
		size_t refusals = 0;
		for (size_t budget = 0;; ++budget) {
			auto store = ecrs.context.create();
			scope(exit) ecrs.context.free(store);
			diagnose.Manager manager;
			scope(exit) diagnose.free(manager);
			auto engine = doir.query.create(store);
			scope(exit) doir.query.free(engine);
			engine.diagnostics = &manager;
			doir.core.strings.Strings strings;
			scope(exit) doir.core.strings.free(strings);
			immutable file = addFile(engine, strings, "r.doir");
			assert(file != ecrs.registry.invalidEntity, "file != ecrs.registry.invalidEntity");
			assert(commit(engine, strings, file, original) == 0, "commit(engine, strings, file, original) == 0");
			const beforeOpt = ecrs.serialization.serialize(store);
			assert(!beforeOpt.isNull, "!beforeOpt.isNull");
			auto before = beforeOpt.get;
			scope(exit) fp.dynarray.free(before);

			auto allocator = fp.testing.limitAllocations(budget);
			immutable result = commit(engine, strings, file, edit);
			fp.testing.restoreAllocator(allocator);
			if (result != fp.pointer.allocationRefused) {
				assert(result == errors[i], "result == errors[i]");
				assert(textIs(engine, file, edit), "textIs(engine, file, edit)");
				break;
			}
			++refusals;
			const afterOpt = ecrs.serialization.serialize(store);
			assert(!afterOpt.isNull, "!afterOpt.isNull");
			auto after = afterOpt.get;
			scope(exit) fp.dynarray.free(after);
			assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "fp.dynarray.slice(after) == fp.dynarray.slice(before)");
			assert(textIs(engine, file, original), "textIs(engine, file, original)");
			assert(fp.dynarray.size(manager.diagnostics) == 0, "fp.dynarray.size(manager.diagnostics) == 0");
			// The rolled-back store still commits, and an unchanged text is still recognised as unchanged.
			immutable firstDecl = named(engine, strings, rootOf(engine, file), "ns.x");
			assert(commit(engine, strings, file, original) == 0, "commit(engine, strings, file, original) == 0");
			assert(named(engine, strings, rootOf(engine, file), "ns.x") == firstDecl, "named(engine, strings, rootOf(engine, file), \"ns.x\") == x");
		}
		assert(refusals >= leastRefusals[i], "refusals >= leastRefusals[i]");
	}
}

version(unittest) {
	// Asserts that `a`, committed by edits into `ea`, and `b`, committed whole into `eb`, are the same tree: names, spans, keys, hashes, parts and revisions.
	private void assertSameTree(ref doir.query.QueryEngine ea, ref doir.core.strings.Strings sa, ecrs.registry.EntityId rootA, ref doir.query.QueryEngine eb, ref doir.core.strings.Strings sb, ecrs.registry.EntityId rootB) {
		auto storeA = ea.store, storeB = eb.store;
		bool sameNode(ecrs.registry.EntityId first, ecrs.registry.EntityId second) {
			static bool sameSpan(ref ecrs.context.Context firstDecl, ecrs.registry.EntityId firstPiece, ref ecrs.context.Context secondDecl, ecrs.registry.EntityId secondPiece) {
				auto slice = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(firstDecl, firstPiece), t = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(secondDecl, secondPiece);
				return (slice is null) == (t is null) && (slice is null || *slice == *t);
			}
			assert(sameSpan(*storeA, first, *storeB, second), "sameSpan(*storeA, a, *storeB, b)");
			assert(doir.query.changedAt(ea, first) == doir.query.changedAt(eb, second), "doir.query.changedAt(ea, a) == doir.query.changedAt(eb, b)");
			auto nameA = ecrs.context.findComponent!(doir.core.components.ast.Name)(*storeA, first), nameB = ecrs.context.findComponent!(doir.core.components.ast.Name)(*storeB, second);
			assert((nameA is null) == (nameB is null), "(nameA is null) == (nameB is null)");
			assert((nameA is null || doir.core.strings.text(sa, nameA.value) == doir.core.strings.text(sb, nameB.value)), "(nameA is null || doir.core.strings.text(sa, nameA.value)...");
			const hashA = ecrs.context.findComponent!(doir.components.source.SyntaxHash)(*storeA, first), hashB = ecrs.context.findComponent!(doir.components.source.SyntaxHash)(*storeB, second);
			assert((hashA is null) == (hashB is null), "(hashA is null) == (hashB is null)");
			assert((hashA is null || hashA.value == hashB.value), "(hashA is null || hashA.value == hashB.value)");
			const pathA = ecrs.context.findComponent!(doir.components.source.PathHash)(*storeA, first), pathB = ecrs.context.findComponent!(doir.components.source.PathHash)(*storeB, second);
			assert((pathA is null) == (pathB is null), "(pathA is null) == (pathB is null)");
			assert((pathA is null || pathA.value == pathB.value), "(pathA is null || pathA.value == pathB.value)");
			auto atA = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*storeA, first), atB = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*storeB, second);
			assert((atA is null) == (atB is null), "(atA is null) == (atB is null)");
			assert((atA is null || doir.core.positions.compare(ea.positions, atA.at, atB.at) == 0 || atA.at.value == atB.at.value), "(atA is null || doir.core.positions.compare(ea.positions,...");
			auto partsA = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*storeA, first), partsB = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*storeB, second);
			assert((partsA is null) == (partsB is null), "(partsA is null) == (partsB is null)");
			if (partsA !is null) {
				assert(fp.dynarray.size(partsA.related) == fp.dynarray.size(partsB.related), "fp.dynarray.size(partsA.related) == fp.dynarray.size(part...");
				foreach (i, part; fp.dynarray.slice(partsA.related)) {
					assert(sameSpan(*storeA, part, *storeB, partsB.related[i]), "sameSpan(*storeA, part, *storeB, partsB.related[i])");
					assert(doir.query.changedAt(ea, part) == doir.query.changedAt(eb, partsB.related[i]), "doir.query.changedAt(ea, part) == doir.query.changedAt(eb...");
				}
			}
			auto errorsA = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(*storeA, first), errorsB = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(*storeB, second);
			assert((errorsA is null) == (errorsB is null), "(errorsA is null) == (errorsB is null)");
			if (errorsA !is null) {
				assert(fp.dynarray.size(errorsA.errors) == fp.dynarray.size(errorsB.errors), "fp.dynarray.size(errorsA.errors) == fp.dynarray.size(erro...");
				foreach (i, error; fp.dynarray.slice(errorsA.errors)) {
					const other = &errorsB.errors[i];
					assert(error.at == other.at, "error.at == other.at");
					assert(error.opening == other.opening, "error.opening == other.opening");
					assert(fp.string.slice(error.message) == fp.string.slice(other.message), "fp.string.slice(error.message) == fp.string.slice(other.m...");
					assert(fp.string.slice(error.hint) == fp.string.slice(other.hint), "fp.string.slice(error.hint) == fp.string.slice(other.hint)");
					assert(fp.string.slice(error.note) == fp.string.slice(other.note), "fp.string.slice(error.note) == fp.string.slice(other.note)");
				}
			}
			assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(*storeA, first) == ecrs.context.hasComponent!(doir.core.components.ast.Block)(*storeB, second), "ecrs.context.hasComponent!(doir.core.components.ast.Block...");
			return true;
		}
		immutable same = fp.tree.equal!sameNode(BlockTree(storeA), rootA, BlockTree(storeB), rootB);
		assert(!same.isNull, "trees of different shapes");
		assert(same.get, "trees of different shapes");
	}
}

@system unittest { // edits: an edit inside a block reparses that declaration alone and writes what a whole-file commit of the edited text would
	static import doir.printer;

	// Each case: the text, the edit, and whether it stays inside one declaration's block.
	static struct Case { string text; size_t start, end; string replacement; bool inBlock; }
	static immutable nested = "outer : namespace = {\n\tinner : namespace = {\n\t\tx : T = 1\n\t}\n\ty : T = 2\n}\nz : T = 3\n";
	static immutable Case[] cases = [
		Case(nested, 55, 56, "7", true), // x's value
		Case(nested, 60, 60, "\tw : T = 4\n", true), // a declaration added to outer
		Case(nested, 8, 8, "/* c */ ", true), // trivia inside outer's header: rebuilt, unchanged
		Case(nested, 47, 47, "/*", false), // an unclosed comment swallows the braces
		Case(nested, 58, 59, "", false), // inner's `}` removed
		Case(nested, 50, 65, "", false), // across inner's end
		Case(nested, 0, 5, "renamed", false), // outer's name: its hash changes
		Case(nested, 73, 73, "q : T = 1\n", false), // at the top level
		Case(nested, 55, 55, "r\"\"\"", false), // a raw string's quotes, whose end is searched for past the block
		Case(nested ~ "s : p = \"\"\"\n", 55, 55, "\"\"\"", false), // which pairs here with an unclosed one below it
		Case(nested, 55, 56, "", true), // x loses its value: an error inside a block
	];
	foreach (k, test; cases) {
		auto storeA = ecrs.context.create(), storeB = ecrs.context.create();
		scope(exit) { ecrs.context.free(storeA); ecrs.context.free(storeB); }
		auto ea = doir.query.create(storeA), eb = doir.query.create(storeB);
		scope(exit) { doir.query.free(ea); doir.query.free(eb); }
		doir.core.strings.Strings sa, sb;
		scope(exit) { doir.core.strings.free(sa); doir.core.strings.free(sb); }
		immutable fa = addFile(ea, sa, "a.doir"), fb = addFile(eb, sb, "a.doir");
		immutable errors = commit(ea, sa, fa, test.text);
		assert(errors != fp.pointer.allocationRefused, "errors != fp.pointer.allocationRefused");
		assert(commit(eb, sb, fb, test.text) == errors, "commit(eb, sb, fb, test.text) == errors");
		immutable thirdDecl = named(ea, sa, rootOf(ea, fa), "z");
		immutable before = blockCommits;
		assert(commitEdit(ea, sa, fa, test.start, test.end, test.replacement) != fp.pointer.allocationRefused, "commitEdit(ea, sa, fa, test.start, test.end, test.replace...");
		assert((blockCommits > before) == test.inBlock, "(blockCommits > before) == test.inBlock");
		auto edited = fp.string.joined(test.text[0 .. test.start], test.replacement, test.text[test.end .. $]).get(fp.string.String.init);
		scope(exit) fp.string.free(edited);
		assert(commit(eb, sb, fb, fp.string.slice(edited)) != fp.pointer.allocationRefused, "commit(eb, sb, fb, fp.string.slice(edited)) != fp.pointer...");
		assert(textIs(ea, fa, fp.string.slice(edited)), "textIs(ea, fa, fp.string.slice(edited))");
		assertSameTree(ea, sa, rootOf(ea, fa), eb, sb, rootOf(eb, fb));
		// A declaration outside the edited one keeps its entity and its revision.
		if (test.inBlock) {
			assert(named(ea, sa, rootOf(ea, fa), "z") == thirdDecl, "named(ea, sa, rootOf(ea, fa), \"z\") == z");
			assert(doir.query.changedAt(ea, thirdDecl) < ea.revision, "doir.query.changedAt(ea, z) < ea.revision");
		}
	}

	// Random edits over the corpus, each compared with a whole-file commit of the same text.
	size_t inBlock = 0, total = 0;
	// Typing-like replacements, and ones that unbalance a block or swallow what follows, which are rarer since the file stays broken after them.
	static immutable string[] replacements = ["", "x", "\n", " ", "1", "q : T = 1\n", "//c\n", "_ : T = 1\n", "n : namespace = {\n\ta : T = 1\n}\n", "f : (p: T) -> T\n"];
	static immutable string[] breaking = ["}", "{", "/*", "*/", "\"", "\"\"\""];
	auto random = fp.algorithms.createRandom(7);
	size_t next() { return cast(size_t) fp.algorithms.nextRandom(random); }
	foreach (path; ["std/standard.doir", "tests/legacy/test.doir", "tests/legacy/test_call.doir"]) {
		auto read = fp.io.readFile(path).get;
		scope(exit) fp.string.free(read);
		auto storeA = ecrs.context.create(), storeB = ecrs.context.create();
		scope(exit) { ecrs.context.free(storeA); ecrs.context.free(storeB); }
		auto ea = doir.query.create(storeA), eb = doir.query.create(storeB);
		scope(exit) { doir.query.free(ea); doir.query.free(eb); }
		doir.core.strings.Strings sa, sb;
		scope(exit) { doir.core.strings.free(sa); doir.core.strings.free(sb); }
		immutable fa = addFile(ea, sa, path), fb = addFile(eb, sb, path);
		auto model = fp.string.clone(fp.string.slice(read)).get(fp.string.String.init);
		scope(exit) fp.string.free(model);
		assert(commit(ea, sa, fa, fp.string.slice(model)) != fp.pointer.allocationRefused, "commit(ea, sa, fa, fp.string.slice(model)) != fp.pointer....");
		assert(commit(eb, sb, fb, fp.string.slice(model)) != fp.pointer.allocationRefused, "commit(eb, sb, fb, fp.string.slice(model)) != fp.pointer....");
		foreach (round; 0 .. 150) {
			immutable size = fp.string.size(model);
			immutable start = next() % (size + 1);
			immutable span = round % 10 == 0 ? next() % 200 : next() % 6;
			immutable end = start + span > size ? size : start + span;
			const(char)[] replacement = round % 10 == 9 ? breaking[next() % breaking.length] : replacements[next() % replacements.length];
			size_t from = start, to = end;
			// Back to the original now and then, as a whole-text edit.
			if (round % 25 == 24) {
				from = 0;
				to = size;
				replacement = fp.string.slice(read);
			}
			immutable before = blockCommits;
			assert(commitEdit(ea, sa, fa, from, to, replacement) != fp.pointer.allocationRefused, "commitEdit(ea, sa, fa, from, to, replacement) != fp.point...");
			inBlock += blockCommits - before;
			++total;
			assert(fp.string.replaceRange(model, from, to - from, replacement) || fp.string.size(model) == 0, "fp.string.replaceRange(model, from, to - from, replacemen...");
			assert(commit(eb, sb, fb, fp.string.slice(model)) != fp.pointer.allocationRefused, "commit(eb, sb, fb, fp.string.slice(model)) != fp.pointer....");
			assert(textIs(ea, fa, fp.string.slice(model)), "textIs(ea, fa, fp.string.slice(model))");
			assertSameTree(ea, sa, rootOf(ea, fa), eb, sb, rootOf(eb, fb));
			auto printedA = doir.printer.print(*ea.store, sa, rootOf(ea, fa)).get, printedB = doir.printer.print(*eb.store, sb, rootOf(eb, fb)).get;
			scope(exit) { fp.string.free(printedA); fp.string.free(printedB); }
			assert(fp.string.slice(printedA) == fp.string.slice(printedB), "fp.string.slice(printedA) == fp.string.slice(printedB)");
			// The errors kept per block report as a whole-file parse finds them.
			assert(syntaxErrorCount(ea, fa) == syntaxErrorCount(eb, fb), "syntaxErrorCount(ea, fa) == syntaxErrorCount(eb, fb)");
			diagnose.Manager ma, mb;
			scope(exit) { diagnose.free(ma); diagnose.free(mb); }
			assert(reportSyntaxErrors(ea, fa, ma), "reportSyntaxErrors(ea, fa, ma)");
			assert(reportSyntaxErrors(eb, fb, mb), "reportSyntaxErrors(eb, fb, mb)");
			assert(fp.dynarray.size(ma.diagnostics) == fp.dynarray.size(mb.diagnostics), "fp.dynarray.size(ma.diagnostics) == fp.dynarray.size(mb.d...");
			foreach (i, declaration; fp.dynarray.slice(ma.diagnostics)) {
				const other = &mb.diagnostics[i];
				assert(declaration.location.lineColumn.start == other.location.lineColumn.start, "d.location.lineColumn.start == other.location.lineColumn....");
				assert(fp.string.slice(declaration.message) == fp.string.slice(other.message), "fp.string.slice(d.message) == fp.string.slice(other.message)");
				assert(fp.dynarray.size(declaration.annotations) == fp.dynarray.size(other.annotations), "fp.dynarray.size(d.annotations) == fp.dynarray.size(other...");
				foreach (j, annotation; fp.dynarray.slice(declaration.annotations)) {
					assert(annotation.range.lineColumn == other.annotations[j].range.lineColumn, "annotation ranges match");
					assert(fp.string.slice(annotation.message) == fp.string.slice(other.annotations[j].message), "annotation messages match");
				}
			}
		}
	}
	// Both paths were taken often enough to mean something.
	assert(inBlock > total / 5, "inBlock > total / 5");
	assert(inBlock < total, "inBlock < total");
}

@system unittest { // a refused allocation anywhere in an edit, reparsed alone or whole, rolls the store back to the previous commit
	static import ecrs.serialization;
	// The error after `ns` is the root's, which an edit inside `ns` moves.
	static immutable original = "a : T = 1\nns : namespace = {\n\tx : T = 2\n\tf : (p: T = 0) -> T\n}\nb : = 3\n";
	static struct Edit { size_t start, end; string replacement; }
	static immutable Edit[] edits = [Edit(37, 38, "3\n\ty : T = 4"), Edit(30, 30, "/*")];
	foreach (edit; edits) {
		for (size_t budget = 0;; ++budget) {
			auto store = ecrs.context.create();
			scope(exit) ecrs.context.free(store);
			auto engine = doir.query.create(store);
			scope(exit) doir.query.free(engine);
			doir.core.strings.Strings strings;
			scope(exit) doir.core.strings.free(strings);
			immutable file = addFile(engine, strings, "r.doir");
			assert(file != ecrs.registry.invalidEntity, "file != ecrs.registry.invalidEntity");
			assert(commit(engine, strings, file, original) == 1, "commit(engine, strings, file, original) == 1");
			const beforeOpt = ecrs.serialization.serialize(store);
			assert(!beforeOpt.isNull, "!beforeOpt.isNull");
			auto before = beforeOpt.get;
			scope(exit) fp.dynarray.free(before);

			auto allocator = fp.testing.limitAllocations(budget);
			immutable result = commitEdit(engine, strings, file, edit.start, edit.end, edit.replacement);
			fp.testing.restoreAllocator(allocator);
			if (result != fp.pointer.allocationRefused) break;
			const afterOpt = ecrs.serialization.serialize(store);
			assert(!afterOpt.isNull, "!afterOpt.isNull");
			auto after = afterOpt.get;
			scope(exit) fp.dynarray.free(after);
			assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "fp.dynarray.slice(after) == fp.dynarray.slice(before)");
			assert(textIs(engine, file, original), "textIs(engine, file, original)");
		}
	}
}

@system unittest { // syntax errors are kept on the block that holds them: an edit replaces its own block's, moves the rest, and they report in source order
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	immutable file = addFile(engine, strings, "e.doir");
	static immutable text = "a : namespace = {\n\tx : = 1\n}\nb : namespace = {\n\ty : = 2\n}\nz : = 3\n";
	assert(commit(engine, strings, file, text) == 3, "commit(engine, strings, file, text) == 3");
	immutable first = named(engine, strings, rootOf(engine, file), "a"), second = named(engine, strings, rootOf(engine, file), "b");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(store, first).errors) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(store, rootOf(engine, file)).errors) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");

	// Fixing `a`'s error inside it removes its errors and leaves `b`'s and the root's; a line added above moves them down.
	immutable before = blockCommits;
	assert(commitEdit(engine, strings, file, 23, 23, "T ") == 2, "commitEdit(engine, strings, file, 23, 23, \"T \") == 2");
	assert(blockCommits == before + 1, "blockCommits == before + 1");
	assert(!ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(store, first), "!ecrs.context.hasComponent!(doir.core.components.source.S...");
	assert(commitEdit(engine, strings, file, 18, 18, "\tw : T = 0\n") == 2, "commitEdit(engine, strings, file, 18, 18, \"\\tw : T = 0\\n\"...");
	assert(blockCommits == before + 2, "blockCommits == before + 2");
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	assert(reportSyntaxErrors(engine, file, manager), "reportSyntaxErrors(engine, file, manager)");
	assert(fp.dynarray.size(manager.diagnostics) == 2, "fp.dynarray.size(manager.diagnostics) == 2");
	assert(manager.diagnostics[0].location.lineColumn.start == diagnose.LineColumn(6, 6), "manager.diagnostics[0].location.lineColumn.start == diagn...");
	assert(manager.diagnostics[1].location.lineColumn.start == diagnose.LineColumn(8, 5), "manager.diagnostics[1].location.lineColumn.start == diagn...");
	assert(fp.string.slice(manager.diagnostics[0].annotations[0].message) == "insert a type or `_` here", "fp.string.slice(manager.diagnostics[0].annotations[0].mes...");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.source.SyntaxErrors)(store, second).errors) == 1, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.com...");

	// Errors at one offset report in their holders' order, then their own.
	static immutable LocatedError[4] ties = [LocatedError(5, 2, 1), LocatedError(5, 2, 0), LocatedError(5, 0, 3), LocatedError(4, 3, 9)];
	assert(foundBefore(ties[1], ties[0]), "foundBefore(ties[1], ties[0])");
	assert(!foundBefore(ties[0], ties[1]), "!foundBefore(ties[0], ties[1])");
	assert(!foundBefore(ties[0], ties[0]), "!foundBefore(ties[0], ties[0])");
	assert(foundBefore(ties[2], ties[0]), "foundBefore(ties[2], ties[0])");
	assert(!foundBefore(ties[0], ties[2]), "!foundBefore(ties[0], ties[2])");
	assert(foundBefore(ties[3], ties[2]), "foundBefore(ties[3], ties[2])");

	// A refused allocation reports nothing.
	for (size_t budget = 0;; ++budget) {
		diagnose.Manager rationed;
		scope(exit) diagnose.free(rationed);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable reported = reportSyntaxErrors(engine, file, rationed);
		fp.testing.restoreAllocator(allocator);
		if (!reported) {
			assert(fp.dynarray.size(rationed.diagnostics) == 0, "fp.dynarray.size(rationed.diagnostics) == 0");
			continue;
		}
		assert(fp.dynarray.size(rationed.diagnostics) == 2, "fp.dynarray.size(rationed.diagnostics) == 2");
		break;
	}

	// An error pointing back at its opening bracket reports both or neither.
	immutable unclosed = addFile(engine, strings, "u.doir");
	assert(commit(engine, strings, unclosed, "ns : namespace = {\n\tf : (x: T\n") == 1, "commit(engine, strings, unclosed, \"ns : namespace = {\\n\\t...");
	for (size_t budget = 0;; ++budget) {
		diagnose.Manager rationed;
		scope(exit) diagnose.free(rationed);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable reported = reportSyntaxErrors(engine, unclosed, rationed);
		fp.testing.restoreAllocator(allocator);
		if (!reported) {
			assert(fp.dynarray.size(rationed.diagnostics) == 0, "fp.dynarray.size(rationed.diagnostics) == 0");
			continue;
		}
		assert(fp.dynarray.size(rationed.diagnostics) == 1, "fp.dynarray.size(rationed.diagnostics) == 1");
		assert(fp.dynarray.size(rationed.diagnostics[0].annotations) == 2, "fp.dynarray.size(rationed.diagnostics[0].annotations) == 2");
		assert(fp.string.slice(rationed.diagnostics[0].annotations[1].message) == "opened here", "fp.string.slice(rationed.diagnostics[0].annotations[1].me...");
		break;
	}
}

@system unittest { // chunked whole-file commits write what unchunked ones do, large declarations included, through edits and broken text
	static import doir.printer;
	immutable saved = chunkBytes;
	scope(exit) chunkBytes = saved;
	// Nested namespaces, and what a cut must not split: raw strings, `language` bodies, carried statements, function types, `;`-separated and failed statements, unnamed blocks, trailing annotations.
	static immutable crafted = "outer : namespace = {\n\tinner : namespace = {\n\t\tx : T = 1\n\t\ty : T = \"\"\"\nz : T = 2\n\t\t\"\"\"\n\t\tbad : = 3\n\t}\n\tf : (a: T,\n\t\tb: T) -> T\n\tg : T\n\t\t= 4\n\th : T = 5; i : T = 6\n\t_ : block = {\n\t\tw : T = 7\n\t}\n\tlanguage \"c\" {\nk : T = 8\n\t}\n\tblk : block = {\n\t\tv : T = 9\n\t} <\"gen.doir\":3:1>\n}\nafter : T = 10\nlast : namespace = {\n\tm : T = 11\n}\n";
	auto craftedText = fp.string.clone(crafted).get(fp.string.String.init);
	scope(exit) fp.string.free(craftedText);
	// Unfinished blocks cannot be cut between statements and fall back to one piece.
	static immutable unfinished = "n : namespace = {\n\ta : T = 1\n\tb : T = 2\n\tc : T =\n}\nafter : T = 3\n";
	static immutable string[] replacements = ["", "x", "\n", "q : T = 1\n", "n : namespace = {\n\ta : T = 1\n}\n", "}", "{", "/*", "\"\"\"", "_ : T = 1\n"];
	auto random = fp.algorithms.createRandom(11);
	size_t next() { return cast(size_t) fp.algorithms.nextRandom(random); }
	// Half the chunked commits skim, describe and rebuild on workers, which must not change what they write.
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);
	deferBuilds = true;
	scope(exit) deferBuilds = false;
	foreach (source; ["std/standard.doir", "tests/legacy/test_call.doir", "crafted", "unfinished"]) {
		auto original = source == "crafted" ? fp.string.clone(crafted).get(fp.string.String.init) : source == "unfinished" ? fp.string.clone(unfinished).get(fp.string.String.init) : fp.io.readFile(source).get;
		scope(exit) fp.string.free(original);
		foreach (size; [1, 40, 600]) {
			auto storeA = ecrs.context.create(), storeB = ecrs.context.create();
			scope(exit) { ecrs.context.free(storeA); ecrs.context.free(storeB); }
			auto ea = doir.query.create(storeA), eb = doir.query.create(storeB);
			scope(exit) { doir.query.free(ea); doir.query.free(eb); }
			doir.core.strings.Strings sa, sb;
			scope(exit) { doir.core.strings.free(sa); doir.core.strings.free(sb); }
			immutable fa = addFile(ea, sa, "c.doir"), fb = addFile(eb, sb, "c.doir");
			if (size != 40) ea.workers = pool;
			auto model = fp.string.clone(fp.string.slice(original)).get(fp.string.String.init);
			scope(exit) fp.string.free(model);
			foreach (round; 0 .. 40) {
				if (round) {
					immutable length = fp.string.size(model);
					immutable start = next() % (length + 1);
					immutable span = next() % 8;
					immutable end = start + span > length ? length : start + span;
					// Breaking edits leave the file broken for good, so most rounds put the original back first.
					if (round % 4 == 0) {
						assert(fp.string.replaceRange(model, 0, length, fp.string.slice(original)), "fp.string.replaceRange(model, 0, length, fp.string.slice(...");
					}
					else assert(fp.string.replaceRange(model, start, end - start, replacements[next() % replacements.length]) || fp.string.size(model) == 0, "fp.string.replaceRange(model, start, end - start, re...");
				}
				chunkBytes = size;
				immutable chunked = commit(ea, sa, fa, fp.string.slice(model));
				chunkBytes = size_t.max;
				immutable whole = commit(eb, sb, fb, fp.string.slice(model));
				assert(chunked != fp.pointer.allocationRefused, "chunked != fp.pointer.allocationRefused");
				assert(chunked == whole, "chunked == whole");
				assertSameTree(ea, sa, rootOf(ea, fa), eb, sb, rootOf(eb, fb));
				auto printedA = doir.printer.print(*ea.store, sa, rootOf(ea, fa)).get, printedB = doir.printer.print(*eb.store, sb, rootOf(eb, fb)).get;
				scope(exit) { fp.string.free(printedA); fp.string.free(printedB); }
				assert(fp.string.slice(printedA) == fp.string.slice(printedB), "fp.string.slice(printedA) == fp.string.slice(printedB)");
			}
		}
	}
	assert(largeCommits, "largeCommits");
	assert(mergedPieces, "mergedPieces");
	assert(largeFallbacks, "largeFallbacks");

	// A refused allocation anywhere in a chunked commit, first or not, rolls the store back.
	static import ecrs.serialization;
	chunkBytes = 1;
	foreach (workers; [null, pool])
	foreach (first; [true, false]) {
		for (size_t budget = 0;; ++budget) {
			auto store = ecrs.context.create();
			scope(exit) ecrs.context.free(store);
			auto engine = doir.query.create(store);
			scope(exit) doir.query.free(engine);
			engine.workers = workers;
			doir.core.strings.Strings strings;
			scope(exit) doir.core.strings.free(strings);
			immutable file = addFile(engine, strings, "r.doir");
			assert(file != ecrs.registry.invalidEntity, "file != ecrs.registry.invalidEntity");
			if (!first) {
				assert(commit(engine, strings, file, "outer : namespace = {\n\tinner : namespace = {\n\t\tx : T = 1\n\t}\n}\n") == 0, "commit(engine, strings, file, \"outer : namespace = {\\n\\ti...");
			}
			const beforeOpt = ecrs.serialization.serialize(store);
			assert(!beforeOpt.isNull, "!beforeOpt.isNull");
			auto before = beforeOpt.get;
			scope(exit) fp.dynarray.free(before);
			auto allocator = fp.testing.limitAllocations(budget);
			immutable result = commit(engine, strings, file, crafted);
			fp.testing.restoreAllocator(allocator);
			if (result != fp.pointer.allocationRefused) break;
			const afterOpt = ecrs.serialization.serialize(store);
			assert(!afterOpt.isNull, "!afterOpt.isNull");
			auto after = afterOpt.get;
			scope(exit) fp.dynarray.free(after);
			assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "fp.dynarray.slice(after) == fp.dynarray.slice(before)");
		}
	}

	// So does one in a worker's rebuild of a block that keeps its contents, or in removing the parts a rebuild left over.
	static immutable rebuilt = ["n : namespace = {\n\tx : T = 1\n}\nf : (a: T, b: T) -> T\n", "n : block = {\n\tx : T = 1\n}\nf : (a: T) -> T\n"];
	// One worker, so the allocations are made in one order and each budget refuses the same one every run.
	auto one = bc.threadpool.create(1);
	assert(one !is null, "one !is null");
	scope(exit) bc.threadpool.free(one);
	foreach (workers; [pool, one])
	for (size_t budget = 0;; ++budget) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		engine.workers = pool;
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		immutable file = addFile(engine, strings, "w.doir");
		assert(file != ecrs.registry.invalidEntity, "file != ecrs.registry.invalidEntity");
		assert(commit(engine, strings, file, rebuilt[0]) == 0, "commit(engine, strings, file, rebuilt[0]) == 0");
		engine.workers = workers;
		const beforeOpt = ecrs.serialization.serialize(store);
		assert(!beforeOpt.isNull, "!beforeOpt.isNull");
		auto before = beforeOpt.get;
		scope(exit) fp.dynarray.free(before);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable result = commit(engine, strings, file, rebuilt[1]);
		fp.testing.restoreAllocator(allocator);
		if (result != fp.pointer.allocationRefused) {
			assert(result == 0, "result == 0");
			assert(textIs(engine, file, rebuilt[1]), "textIs(engine, file, rebuilt[1])");
			break;
		}
		const afterOpt = ecrs.serialization.serialize(store);
		assert(!afterOpt.isNull, "!afterOpt.isNull");
		auto after = afterOpt.get;
		scope(exit) fp.dynarray.free(after);
		assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "fp.dynarray.slice(after) == fp.dynarray.slice(before)");
	}
}

@system unittest { // commitFiles skims multiple files in parallel, agrees with serial commit, keeps ids on edit, and rolls back whole-batch refusals
	static import ecrs.serialization;
	auto pool = bc.threadpool.create(2);
	assert(pool !is null, "pool !is null");
	scope(exit) bc.threadpool.free(pool);

	immutable oldChunk = chunkBytes;
	chunkBytes = 40;
	scope(exit) chunkBytes = oldChunk;
	static immutable string[3] first = [
		"a : T = 1\nns : namespace = {\n\tb : T = 2\n}\n",
		"c : = 3\nd : T = 4\n",
		"big : namespace = {\n\tp : T = 10\n\tq : T = 20\n\tr : T = 30\n}\n", // larger than 40-byte chunkBytes
	];
	static immutable string[3] second = [
		"a : T = 9\nns : namespace = {\n\tb : T = 2\n}\n",
		"c : T = 3\nd : T = 4\n",
		"big : namespace = {\n\tp : T = 10\n\tq : T = 25\n\tr : T = 30\n}\n",
	];
	static immutable string[3] names = ["first.doir", "second.doir", "third.doir"];

	auto batchStore = ecrs.context.create(), serialStore = ecrs.context.create();
	scope(exit) { ecrs.context.free(batchStore); ecrs.context.free(serialStore); }
	auto batchEngine = doir.query.create(batchStore), serialEngine = doir.query.create(serialStore);
	scope(exit) { doir.query.free(batchEngine); doir.query.free(serialEngine); }
	batchEngine.workers = pool;
	doir.core.strings.Strings batchStrings, serialStrings;
	scope(exit) { doir.core.strings.free(batchStrings); doir.core.strings.free(serialStrings); }

	ecrs.registry.EntityId[3] batchFiles, serialFiles;
	FileCommit[3] initial, edited;
	foreach (i; 0 .. 3) {
		batchFiles[i] = addFile(batchEngine, batchStrings, names[i]);
		serialFiles[i] = addFile(serialEngine, serialStrings, names[i]);
		initial[i] = FileCommit(batchFiles[i], first[i]);
		edited[i] = FileCommit(batchFiles[i], second[i]);
	}
	assert(commitFiles(batchEngine, batchStrings, initial[]) == 1, "one syntax error in the batch");
	foreach (i; 0 .. 3) assert(commit(serialEngine, serialStrings, serialFiles[i], first[i]) != fp.pointer.allocationRefused, "serial commit succeeds");
	foreach (i; 0 .. 3) assert(sameDeclarations(batchStore, rootOf(batchEngine, batchFiles[i]), serialStore, rootOf(serialEngine, serialFiles[i])), "batch commit matches serial");
	immutable keptB = named(batchEngine, batchStrings, rootOf(batchEngine, batchFiles[0]), "ns.b");
	immutable keptD = named(batchEngine, batchStrings, rootOf(batchEngine, batchFiles[1]), "d");

	assert(commitFiles(batchEngine, batchStrings, edited[]) == 0, "edited batch fixes the error");
	foreach (i; 0 .. 3) assert(commit(serialEngine, serialStrings, serialFiles[i], second[i]) == 0, "serial edit succeeds");
	foreach (i; 0 .. 3) assert(sameDeclarations(batchStore, rootOf(batchEngine, batchFiles[i]), serialStore, rootOf(serialEngine, serialFiles[i])), "edited batch matches serial");
	assert(named(batchEngine, batchStrings, rootOf(batchEngine, batchFiles[0]), "ns.b") == keptB, "unchanged nested entity keeps its id");
	assert(named(batchEngine, batchStrings, rootOf(batchEngine, batchFiles[1]), "d") == keptD, "unchanged sibling entity keeps its id");

	// A refused allocation anywhere in the batch leaves every file at its previous commit.
	chunkBytes = oldChunk;
	auto one = bc.threadpool.create(1);
	assert(one !is null, "one !is null");
	scope(exit) bc.threadpool.free(one);
	for (size_t budget = 0;; ++budget) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		engine.workers = one;
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		immutable fileA = addFile(engine, strings, "a.doir"), fileB = addFile(engine, strings, "b.doir");
		FileCommit[2] baseBatch = [FileCommit(fileA, "x : T = 1\n"), FileCommit(fileB, "y : T = 2\n")];
		FileCommit[2] nextBatch = [FileCommit(fileA, "x : T = 3\nz : T = 4\n"), FileCommit(fileB, "y : T = 5\n")];
		assert(commitFiles(engine, strings, baseBatch[]) == 0, "base batch commits");
		auto before = ecrs.serialization.serialize(store).get;
		scope(exit) fp.dynarray.free(before);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable count = commitFiles(engine, strings, nextBatch[]);
		fp.testing.restoreAllocator(allocator);
		if (count != fp.pointer.allocationRefused) {
			assert(count == 0, "committed batch succeeds cleanly");
			assert(textIs(engine, fileA, nextBatch[0].text), "first file updated");
			assert(textIs(engine, fileB, nextBatch[1].text), "second file updated");
			break;
		}
		auto after = ecrs.serialization.serialize(store).get;
		scope(exit) fp.dynarray.free(after);
		assert(fp.dynarray.slice(after) == fp.dynarray.slice(before), "refused batch leaves store unchanged");
	}
}
