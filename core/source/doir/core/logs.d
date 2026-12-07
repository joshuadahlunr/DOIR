/// Positioned, owner-tagged log entries: the storage behind positioned effect logs (`C-Order`, `M-Lexical`) and behind components that several writers write parts of.
/// Each entry names the entity that wrote it, so a writer's effects can be stripped or hashed apart from everyone else's: DOIR's queries own their entries, and the core's evaluation tags each with the declaration being evaluated.
///
/// Entries are kept in position order, an entry at a position following every entry at or before it, so a fold visits them in lexical order however demand ordered their writes (`R-Order`).
///
/// Examples:
/// ---
/// struct Marks {
/// 	mixin Log!uint;
/// }
/// Marks marks;
/// marks.finalize();
/// ---
module doir.core.logs;

static import doir.core.positions;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.lifecycle;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// One effect: the entity that wrote it, `owner`, where it applies (`doir.core.positions.end` for an unpositioned one), and what it is.
/// An effect that names entities is an `ecrs.relation.Relation`, renumbered with the entry.
///
/// Params:
///   E = The effect payload type.
/// Examples:
/// ---
/// auto entry = Entry!uint([3], doir.core.positions.root, 1);
/// assert(entry.owner == 3);
/// assert(entry.effect == 1);
/// ---
struct Entry(E) {
	mixin ecrs.relation.Relates!"owner";
	doir.core.positions.Position at; /// Where it takes effect.
	E effect; /// What it does.
}

/// The body of a log component of effects `E`: its entries in position order, with the `E-Remap`, lifetime, `equal` and `contentHash` hooks of `ecrs.relation.RelatesEach`.
/// An `E` that mixes in `ecrs.relation.Relates` is remapped too, and one that owns memory is released with its entry.
///
/// Params:
///   E = The effect payload type.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// static import ecrs.relation;
/// alias Member = ecrs.relation.Relation!1;
/// struct Members {
/// 	mixin Log!Member;
/// }
/// Members members;
/// scope(exit) members.finalize();
/// assert(fp.dynarray.pushBack(members.entries, Entry!Member([1], doir.core.positions.end, Member([2]))));
/// immutable ecrs.registry.EntityId[3] remap = [0, 2, 1];
/// Members.remapEntities(members, remap[]);
/// assert(members.entries[0].owner == 2);
/// assert(members.entries[0].effect.related[0] == 1);
/// ---
mixin template Log(E) {
	static import doir.core.logs;
	static import ecrs.relation;

	mixin ecrs.relation.RelatesEach!(doir.core.logs.Entry!E, "entries");
}


// --- order -------------------------------------------------------------------

/// Whether an entry at `entry` is visible to a read at `at`: it comes strictly before it, or `at` is `doir.core.positions.end`, which sees every effect (`C-Order`, `L-Freeze`).
///
/// Params:
///   positions = The lexical position table.
///   entry = The log entry.
///   at = The lexical position or byte offset.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable firstPos = doir.core.positions.between(positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
/// assert(visible(positions, firstPos, doir.core.positions.end));
/// assert(!visible(positions, firstPos, firstPos));
/// ---
bool visible(ref const doir.core.positions.Positions positions, doir.core.positions.Position entry, doir.core.positions.Position at) {
	return at == doir.core.positions.end || doir.core.positions.precedes(positions, entry, at);
}

/// Inserts `entry` into `entries` after every entry at or before its position, keeping them in position order.
/// Returns false on a refused allocation, leaving `entries` as it was.
///
/// Params:
///   positions = The lexical position table.
///   entries = The log entry array.
///   entry = The log entry.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import fp.dynarray;
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable firstPos = doir.core.positions.between(positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
/// fp.dynarray.DynamicArray!(Entry!uint) entries;
/// scope(exit) fp.dynarray.free(entries);
/// assert(insertInOrder(positions, entries, Entry!uint([1], doir.core.positions.end, 2)));
/// assert(insertInOrder(positions, entries, Entry!uint([1], firstPos, 1)));
/// assert(entries[0].effect == 1);
/// assert(entries[1].effect == 2);
/// ---
bool insertInOrder(A, E)(ref const doir.core.positions.Positions positions, ref A entries, E entry) if (is(A == fp.dynarray.DynamicArray!E)) {
	size_t i = fp.dynarray.size(entries);
	while (i > 0 && doir.core.positions.precedes(positions, entry.at, entries[i - 1].at)) --i;
	return fp.dynarray.insert(entries, i, entry);
}

/// Calls `visit` with every effect of log component `L` on `e` visible to a read at `at`, in position order (`C-Order`).
/// The core's fold, which brings no writer up to date: in lexical order every writer before `at` has already run.
/// It cannot fail; an `e` with no log visits nothing.
///
/// Params:
///   L = The log component type.
///   E = The effect payload type.
///   store = The ECRS entity store.
///   positions = The lexical position table.
///   entity = The target entity id.
///   at = The lexical position or byte offset.
///   visit = The `visit` argument.
/// Examples:
/// ---
/// static import ecrs.context;
/// struct Marks {
/// 	mixin Log!uint;
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// uint seen = 0;
/// fold!(Marks, uint)(store, positions, ecrs.context.addEntity(store), doir.core.positions.end, (ref const uint effect) { seen |= effect; });
/// assert(seen == 0);
/// ---
void fold(L, E)(ref const ecrs.context.Context store, ref const doir.core.positions.Positions positions, ecrs.registry.EntityId entity, doir.core.positions.Position at, scope void delegate(ref const E effect) @nogc nothrow visit) {
	auto log = ecrs.context.findComponent!L(store, entity);
	if (log is null) return;
	foreach (ref entry; fp.dynarray.slice(log.entries)) {
		if (!visible(positions, entry.at, at)) break;
		visit(entry.effect);
	}
}


// --- owners ------------------------------------------------------------------

/// Removes `owner`'s entries from log component `L` on `e`, keeping the others in order; DOIR's `StripFunction` for a query's entries.
/// It cannot fail; an `e` with no log is left alone.
///
/// Params:
///   L = The log component type.
///   store = The ECRS entity store.
///   entity = The target entity id.
///   component = The ECRS component id.
///   owner = The owning entity id.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// struct Marks {
/// 	mixin Log!uint;
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// auto marks = ecrs.context.addComponent!Marks(store, entity);
/// assert(fp.dynarray.pushBack(marks.entries, Entry!uint([5], doir.core.positions.end, 1)));
/// assert(fp.dynarray.pushBack(marks.entries, Entry!uint([6], doir.core.positions.end, 2)));
/// removeOwnerEntries!Marks(store, entity, ecrs.registry.componentId!Marks(), 5);
/// assert(fp.dynarray.size(marks.entries) == 1);
/// assert(marks.entries[0].effect == 2);
/// ---
void removeOwnerEntries(L)(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) component;
	auto log = ecrs.context.findForWriting!L(store, entity);
	if (log is null) return;
	cast(void) fp.dynarray.retain!((ref const entry) => entry.owner != owner)(log.entries);
}

/// Hashes `owner`'s entries of log component `L` on `e`, their positions and effects, in order; DOIR's `HashFunction` for a query's early cutoff.
/// An `e` with no log hashes to 0.
///
/// Params:
///   L = The log component type.
///   store = The ECRS entity store.
///   entity = The target entity id.
///   component = The ECRS component id.
///   owner = The owning entity id.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// struct Marks {
/// 	mixin Log!uint;
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(ownerHash!Marks(store, entity, ecrs.registry.componentId!Marks(), 5) == 0);
/// ---
size_t ownerHash(L)(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @trusted {
	cast(void) component;
	auto log = ecrs.context.findComponent!L(store, entity);
	if (log is null) return 0;
	ulong hashValue = 0;
	foreach (ref entry; fp.dynarray.slice(log.entries))
		if (entry.owner == owner) {
			hashValue = fp.algorithms.combine(hashValue, entry.at.value);
			hashValue = fp.algorithms.combine(hashValue, fp.lifecycle.contentHash(entry.effect));
		}
	return cast(size_t) hashValue;
}


version(unittest) {
	private struct TestMarks {
		mixin Log!uint;
	}
}

@system unittest { // seeded: position-ordered inserts, OOM rollback, and owner stripping preserve order
	static import fp.algorithms;
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	doir.core.positions.Position[8] keys;
	keys[0] = doir.core.positions.between(positions, doir.core.positions.root, doir.core.positions.end, doir.core.positions.end);
	foreach (i; 1 .. keys.length) keys[i] = doir.core.positions.between(positions, doir.core.positions.root, keys[i - 1], doir.core.positions.end);
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto random = fp.algorithms.createRandom(0x10C5);
	foreach (round; 0 .. 64) {
		immutable entity = ecrs.context.addEntity(store);
		assert(ecrs.context.addComponent!TestMarks(store, entity) !is null, "ecrs.context.addComponent!TestMarks(store, e) !is null");

		uint[keys.length] model = 0;
		foreach (step; 0 .. 24) {
			immutable k = cast(uint) fp.algorithms.randomBelow(random, keys.length);
			immutable owner = cast(ecrs.registry.EntityId) (1 + fp.algorithms.randomBelow(random, 3));
			immutable effect = cast(uint) (owner << 8 | k);
			auto log = &ecrs.context.getForWriting!TestMarks(store, entity);
			immutable before = fp.dynarray.size(log.entries);
			auto allocator = fp.testing.limitAllocations(fp.algorithms.randomBelow(random, 4) == 0 ? 0 : size_t.max);
			immutable inserted = insertInOrder(positions, log.entries, Entry!uint([owner], keys[k], effect));
			fp.testing.restoreAllocator(allocator);
			assert(fp.dynarray.size(log.entries) == before + inserted, "fp.dynarray.size(log.entries) == before + inserted");

			if (inserted) model[k] = model[k] * 31 + effect;
		}
		// A read at keys[j] sees exactly the entries before it, in position order.
		foreach (j; 0 .. keys.length) {
			uint[keys.length] seen = 0;
			size_t last = 0;
			fold!(TestMarks, uint)(store, positions, entity, keys[j], (ref const uint effect) {
				immutable k = effect & 0xFF;
				assert(k < j, "k < j");
				assert(k >= last, "k >= last");

				last = k;
				seen[k] = seen[k] * 31 + effect;
			});
			foreach (k; 0 .. j) assert(seen[k] == model[k], "folded log matches model");
		}
		immutable stripped = cast(ecrs.registry.EntityId) (1 + fp.algorithms.randomBelow(random, 3));
		size_t owned = 0;
		immutable total = fp.dynarray.size(ecrs.context.getComponent!TestMarks(store, entity).entries);
		foreach (ref entry; fp.dynarray.slice(ecrs.context.getComponent!TestMarks(store, entity).entries)) owned += entry.owner == stripped;
		assert((owned == 0) == (ownerHash!TestMarks(store, entity, ecrs.registry.componentId!TestMarks(), stripped) == 0), "(owned == 0) == (ownerHash!TestMarks(store, e, ecrs.registry....");

		removeOwnerEntries!TestMarks(store, entity, ecrs.registry.componentId!TestMarks(), stripped);
		assert(ownerHash!TestMarks(store, entity, ecrs.registry.componentId!TestMarks(), stripped) == 0, "ownerHash!TestMarks(store, e, ecrs.registry.componentId!TestM...");

		auto entries = ecrs.context.getComponent!TestMarks(store, entity).entries;
		assert(fp.dynarray.size(entries) == total - owned, "fp.dynarray.size(entries) == total - owned");

		foreach (i, ref entry; fp.dynarray.slice(entries)) {
			assert(entry.owner != stripped, "entry.owner != stripped");

			if (i > 0) assert(!doir.core.positions.precedes(positions, entry.at, entries[i - 1].at), "remaining entries stay in position order");
		}
	}
}
