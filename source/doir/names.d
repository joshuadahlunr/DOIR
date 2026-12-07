/// A block's named entries indexed by name (`WF-Unique`, `R-Unqual`), so finding the entry a name reaches costs a binary search instead of a scan of the block.
/// The index is a query keyed by the block (`EntriesByName`): it re-runs when the block's entries change, and keeps its old `ChangedAt` when they change without changing which entity each name reaches (early cutoff), so a lookup through it is not re-run by an edit that adds or replaces only `_` entries.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.source;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x : T = 1\ny : T = 2\n") == 0);
/// immutable root = doir.source.rootOf(engine, file);
/// assert(entryNamed(engine, root, doir.core.strings.intern(strings, "y")) != ecrs.registry.invalidEntity);
/// ---
module doir.names;

static import doir.core.components.ast;
static import doir.core.strings;
static import doir.query;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import std.algorithm.sorting;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// A block's named entries, sorted by name, one per name: the last, as `doir_check` keeps it, if a block breaks `WF-Unique`.
struct Entries {
	mixin ecrs.relation.Relates;
}

// A named entry and where it stands in its block, for sorting.
private struct Named {
	doir.core.strings.StringId name;
	uint index;
	ecrs.registry.EntityId entity;
}

// The name of `e`, or `unnamed` for `_`.
// Reparse matches a named entry by name, so its name never changes in place.
private doir.core.strings.StringId nameOf(ref doir.query.QueryEngine engine, ecrs.registry.EntityId entity) {
	auto count = ecrs.context.findComponent!(doir.core.components.ast.Name)(*engine.store, entity);
	return count is null ? doir.core.strings.unnamed : count.value;
}


// --- queries -----------------------------------------------------------------

/// The query of a block's `Entries`, keyed by the block.
/// It reads the block but none of its entries, since an entry's name never changes in place.
struct EntriesByName {
	alias Key = ecrs.relation.Relation!1; /// The block: a file's root, a block-valued declaration or a namespace.
	alias Value = Entries; /// Its named entries, sorted by name.

	/// Whether two indexes reach the same entity by every name.
	///
	/// Params:
	///   first = Input `first`.
	///   second = Input `second`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// Entries first, second;
	/// assert(EntriesByName.valueEqual(first, second));
	/// ---
	static bool valueEqual(ref const Entries first, ref const Entries second) @nogc nothrow {
		return Entries.equal(first, second);
	}

	/// Builds it; a refused allocation fails the query, as `doir.query.fail` does.
	///
	/// Params:
	///   engine = Input `engine`.
	///   key = Input `key`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import fp.dynarray;
	/// static import doir.query;
	/// static import doir.source;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// engine.strings = &strings;
	/// immutable file = doir.source.addFile(engine, strings, "a.doir");
	/// assert(doir.source.commit(engine, strings, file, "x : T = 1\n_ : T = 2\n") == 0);
	/// auto entries = doir.query.query!EntriesByName(engine, EntriesByName.Key([doir.source.rootOf(engine, file)]));
	/// assert(fp.dynarray.size(entries.related) == 1); // `_` has no name
	/// ---
	static Entries compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow @trusted {
		immutable block = key.related[0];
		Entries out_;
		if (!doir.query.read(engine, block)) return out_;
		auto second = ecrs.context.findComponent!(doir.core.components.ast.Block)(*engine.store, block);
		if (second is null) return out_;
		fp.dynarray.DynamicArray!Named named;
		scope(exit) fp.dynarray.free(named);
		foreach (i, entity; fp.dynarray.slice(second.related)) {
			immutable name = nameOf(engine, entity);
			if (name != doir.core.strings.unnamed && !fp.dynarray.pushBack(named, Named(name, cast(uint) i, entity))) {
				doir.query.fail(engine);
				return out_;
			}
		}
		immutable count = fp.dynarray.size(named);
		if (count == 0) return out_;
		std.algorithm.sorting.sort!((ref first, ref second) => first.name.value != second.name.value ? first.name.value < second.name.value : first.index < second.index)(fp.dynarray.slice(named));
		if (!fp.dynarray.reserve(out_.related, count)) {
			doir.query.fail(engine);
			return out_;
		}
		foreach (i, ref entry; fp.dynarray.slice(named))
			if (i + 1 == count || named[i + 1].name != entry.name) cast(void) fp.dynarray.pushBack(out_.related, entry.entity); // reserved
		return out_;
	}
}

/// The entry of `block` named `name`, found through the block's `EntriesByName`, so the running query depends on the index rather than on the block.
/// `ecrs.registry.invalidEntity` if none is, or if the index could not be built, which fails the running queries (`doir.query.fail`).
///
/// Params:
///   engine = Input `engine`.
///   block = Input `block`.
///   name = Input `name`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.query;
/// static import doir.source;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// engine.strings = &strings;
/// immutable file = doir.source.addFile(engine, strings, "a.doir");
/// assert(doir.source.commit(engine, strings, file, "x : T = 1\n") == 0);
/// assert(entryNamed(engine, doir.source.rootOf(engine, file), doir.core.strings.intern(strings, "z")) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId entryNamed(ref doir.query.QueryEngine engine, ecrs.registry.EntityId block, doir.core.strings.StringId name) {
	if (name == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
	auto entries = doir.query.query!EntriesByName(engine, EntriesByName.Key([block]));
	if (entries is null) return ecrs.registry.invalidEntity;
	auto sorted = fp.dynarray.slice(entries.related);
	size_t low = 0, high = sorted.length;
	while (low < high) {
		immutable middle = (low + high) / 2;
		if (nameOf(engine, sorted[middle]).value < name.value) low = middle + 1;
		else high = middle;
	}
	if (low < sorted.length && nameOf(engine, sorted[low]) == name) return sorted[low];
	return ecrs.registry.invalidEntity;
}


@system unittest { // the last entry of a name wins; an edit that replaces only `_` entries leaves the index's ChangedAt alone
	static import doir.components.query;
	static import doir.query;
	static import doir.source;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;
	immutable file = doir.source.addFile(engine, strings, "a.doir");
	assert(doir.source.commit(engine, strings, file, "b : T = 1\n_ : T = 2\na : T = 3\nb : T = 4\n") == 0, "doir.source.commit(engine, strings, file, \"b : T = 1\\n_ :...");
	immutable root = doir.source.rootOf(engine, file);
	immutable first = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[2];
	immutable second = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[3];
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "a")) == first, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "b")) == second, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "c")) == ecrs.registry.invalidEntity, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(entryNamed(engine, root, doir.core.strings.unnamed) == ecrs.registry.invalidEntity, "entryNamed(engine, root, doir.core.strings.unnamed) == ec...");
	immutable index = doir.query.find!EntriesByName(engine, EntriesByName.Key([root]));
	immutable changed = ecrs.context.getComponent!(doir.components.query.ChangedAt)(store, index).revision;
	assert(doir.source.commit(engine, strings, file, "b : T = 1\n_ : T = 5\na : T = 3\nb : T = 4\n") == 0, "doir.source.commit(engine, strings, file, \"b : T = 1\\n_ :...");
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "a")) == first, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(ecrs.context.getComponent!(doir.components.query.ChangedAt)(store, index).revision == changed, "ecrs.context.getComponent!(doir.components.query.ChangedA...");
	assert(doir.source.commit(engine, strings, file, "b : T = 1\n_ : T = 5\nc : T = 3\nb : T = 4\n") == 0, "doir.source.commit(engine, strings, file, \"b : T = 1\\n_ :...");
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "a")) == ecrs.registry.invalidEntity, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(entryNamed(engine, root, doir.core.strings.intern(strings, "c")) != ecrs.registry.invalidEntity, "entryNamed(engine, root, doir.core.strings.intern(strings...");
	assert(ecrs.context.getComponent!(doir.components.query.ChangedAt)(store, index).revision != changed, "ecrs.context.getComponent!(doir.components.query.ChangedA...");

	// A refused allocation fails the index, which the next demand builds.
	static import fp.testing;
	for (size_t budget = 0;; ++budget) {
		auto rationedStore = ecrs.context.create();
		scope(exit) ecrs.context.free(rationedStore);
		auto rationed = doir.query.create(rationedStore);
		scope(exit) doir.query.free(rationed);
		rationed.strings = &strings;
		immutable rationedFile = doir.source.addFile(rationed, strings, "r.doir");
		assert(doir.source.commit(rationed, strings, rationedFile, "b : T = 1\n_ : T = 2\na : T = 3\nb : T = 4\nc : T = 5\nd : T = 6\ne : T = 7\nf : T = 8\ng : T = 9\n") == 0, "doir.source.commit(rationed, strings, rationedFile, \"b : ...");
		immutable rationedRoot = doir.source.rootOf(rationed, rationedFile);
		auto allocator = fp.testing.limitAllocations(budget);
		auto built = doir.query.query!EntriesByName(rationed, EntriesByName.Key([rationedRoot]));
		fp.testing.restoreAllocator(allocator);
		if (built is null) {
			assert(rationed.refused, "rationed.refused");
			rationed.refused = false;
			assert(entryNamed(rationed, rationedRoot, doir.core.strings.intern(strings, "g")) != ecrs.registry.invalidEntity, "entryNamed(rationed, rationedRoot, doir.core.strings.inte...");
			continue;
		}
		assert(fp.dynarray.size(built.related) == 7, "fp.dynarray.size(built.related) == 7");
		break;
	}
}
