/// Whole-file and incremental block commits, reconciliation, and chunked skimming.
module doir.source.commits;

static import bc.threadpool;
static import diagnose;
static import doir.components.query;
static import doir.components.source;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.lexer;
static import doir.core.syntax.parser;
static import doir.engine.locations;
static import doir.query;
static import doir.source.files;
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


private alias addFile = doir.source.files.addFile;
private alias BlockTree = doir.source.files.BlockTree;
private alias reportSyntaxErrors = doir.source.files.reportSyntaxErrors;
private alias rootOf = doir.source.files.rootOf;
private alias syntaxErrorCount = doir.source.files.syntaxErrorCount;
private alias textOf = doir.source.files.textOf;
private alias validateInvariants = doir.source.files.validateInvariants;

version(unittest) {
	package(doir.source) __gshared size_t blockCommits;
	package(doir.source) __gshared size_t largeCommits;
	package(doir.source) __gshared size_t mergedPieces;
	package(doir.source) __gshared size_t largeFallbacks;
}

// --- the commit --------------------------------------------------------------

// The state of one commit.
// It runs in a store transaction, so slices of components it removes or replaces stay valid until it ends.
private struct Commit {
	doir.query.QueryEngine* engine;
	ecrs.context.Context* store;
	doir.core.strings.Strings* strings;
	doir.core.syntax.parser.Syntax* syntax;
	const(char)[] fileText; // the new text whole, for a whole-file commit
	const(char)[] text; // what `syntax` was skimmed from: the file, a chunk of it, or one declaration
	fp.rope.Rope oldText; // borrowed from the `SourceText` the commit replaces
	bool hadText;
	const(char)[] path;
	size_t base; // where `text` starts in the file
	fp.dynarray.DynamicArray!HeldError owned; // each syntax error with the record whose block holds it, ordered by record
	fp.dynarray.DynamicArray!(doir.core.syntax.parser.Description) described; // descriptions of `describedSyntax`'s records, made on workers, which `rebuild` applies
	const(doir.core.syntax.parser.Syntax)* describedSyntax;
	fp.dynarray.DynamicArray!Deferred deferred; // rebuilds `commitRecord` leaves to workers, while it is collecting them
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) removed; // entities removed in the transaction, notified once it commits
	bool deferring;
}

// A rebuild `commitRecord` leaves for a worker, which also writes what the rebuild would clear: `entity`'s name, parent and block, and its change marks.
private struct Deferred {
	size_t record;
	ecrs.registry.EntityId entity, block;
	doir.core.strings.StringId name;
	bool mark;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fresh; // part entities made for it on the commit's thread, beyond its old ones
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) leftover; // old parts it no longer uses, which the commit's thread removes
}

/// A block's contents are skimmed in chunks of about this many bytes, so a whole-file commit holds no whole file's tokens; tests make it small.
package(doir.source) __gshared size_t chunkBytes = 1 << 18;

/// Rebuilds on workers; off, the million-line file was slower (1.47 against 1.27 s), storages and interning costing more than spread writes.
/// Tests enable it.
package(doir.source) __gshared bool deferBuilds = false;

// A syntax error and the record whose block holds it directly, `rootOwner` for the root.
private struct HeldError {
	uint owner;
	uint error;
}

private enum uint rootOwner = uint.max;

// Removes `e`, first marking stale the queries that read it, since its id may be handed out again.
// False on refusal.
private bool remove(ref Commit commitState, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "removing no entity");
	assert(ecrs.context.inTransaction(*commitState.store), "removing an entity outside the commit's transaction");
	if (commitState.engine.onEntityRemoved !is null && !fp.dynarray.pushBack(commitState.removed, entity)) return false;
	doir.query.markReadersStale(*commitState.engine, entity);
	return ecrs.context.removeEntity(*commitState.store, entity);
}

// Removes `e`, its parts, and nested declarations postorder; false on refusal (rolled back by transaction).
private bool removeTree(ref Commit commitState, ecrs.registry.EntityId entity) {
	auto nested = fp.tree.nodes!(fp.tree.Order.postorder)(BlockTree(commitState.store), entity);
	foreach (node; nested) {
		if (auto parts = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*commitState.store, node))
			foreach (part; fp.dynarray.slice(parts.related))
				if (!remove(commitState, part)) return false;
		if (!remove(commitState, node)) return false;
	}
	assert(nested.walk.status == fp.tree.Status.ok, "removing blocks nested deeper than a commit builds (IL-Nest)");
	return true;
}

// Builds record `r` into `e`, reusing old parts then `fresh`, and removing leftovers or appending them to `leftover`.
// False on refusal.
private bool rebuild(ref Commit commitState, size_t record, ecrs.registry.EntityId entity, const(ecrs.registry.EntityId)[] fresh = null, fp.dynarray.DynamicArray!(ecrs.registry.EntityId)* leftover = null) {
	assert(record < fp.dynarray.size(commitState.syntax.records), "rebuilding a record the syntax does not have");
	assert(entity != ecrs.registry.invalidEntity, "rebuilding into no entity");
	const(ecrs.registry.EntityId)[] old = null;
	if (auto parts = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*commitState.store, entity)) {
		old = fp.dynarray.slice(parts.related);
		if (!ecrs.context.removeComponent!(doir.components.source.ParsedParts)(*commitState.store, entity)) return false;
	}
	if (!doir.core.syntax.parser.removeParsed(*commitState.store, entity)) return false;
	foreach (part; old)
		if (!doir.core.syntax.parser.removeParsed(*commitState.store, part)) return false;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reuse;
	scope(exit) fp.dynarray.free(reuse);
	if (fresh.length && (!fp.dynarray.concatenate(reuse, old) || !fp.dynarray.concatenate(reuse, fresh))) return false;
	auto blockEntity = doir.core.syntax.parser.Builder(commitState.store, commitState.strings, entity, fresh.length ? fp.dynarray.slice(reuse) : old);
	doir.components.source.ParsedParts built;
	scope(exit) built.finalize();
	immutable useDescribed = !commitState.described.isNull && commitState.describedSyntax is commitState.syntax;
	immutable ok = useDescribed ? doir.core.syntax.parser.apply(commitState.described[record], blockEntity) : doir.core.syntax.parser.build(*commitState.syntax, commitState.text, record, blockEntity);
	built.related = blockEntity.parts;
	if (!ok) return false;
	immutable used = fp.dynarray.size(blockEntity.parts) < old.length ? fp.dynarray.size(blockEntity.parts) : old.length;
	assert(used <= old.length, "reused more old parts than there were");
	foreach (part; old[used .. $])
		if (leftover !is null ? !fp.dynarray.pushBack(*leftover, part) : !remove(commitState, part)) return false;
	if (blockEntity.annotated && !ecrs.context.setComponent!(doir.core.components.source.SourceAnnotation)(*commitState.store, entity, doir.core.components.source.SourceAnnotation(blockEntity.annotation))) return false;
	if (built.related.isNull) return true;
	auto moved = built;
	built.related = typeof(built.related).init;
	return ecrs.context.setComponent!(doir.components.source.ParsedParts)(*commitState.store, entity, moved);
}

/// How many insertions and deletions apart a block's old and new entries may be before matching gives up on their middle.
package(doir.source) enum size_t maxEdits = 1024;

private struct Keyed {
	ulong key;
	ecrs.registry.EntityId entity;
}

// The `fp.hashtable` view of `Keyed` slots, found by their key, which is already a hash.
private struct ByKey {
	alias Slot = Keyed;
	alias Key = ulong;
	ulong keyOf(ref const Keyed slot) const @nogc nothrow { return slot.key; }
	size_t hash(ulong key) const @nogc nothrow { return cast(size_t) key; }
}

// The old entities a block's new entries match, or `ecrs.registry.invalidEntity`: each entry is its name, `unnamed` for `_`, and its hash.
// False on refusal.
private bool match(ref Commit commitState, const(ecrs.registry.EntityId)[] old, const(doir.core.strings.StringId)[] names, const(ulong)[] hashes, ulong parentPath, ecrs.registry.EntityId[] matched, ulong[] paths) {
	assert(names.length == hashes.length, "entries whose names and hashes disagree in number");
	assert(matched.length == names.length, "matching into nowhere");
	assert(paths.length == names.length, "matching into nowhere");
	auto byPath = fp.hashtable.create!Keyed();
	if (byPath.isNull) return false;
	scope(exit) fp.hashtable.free(byPath);
	foreach (entity; old)
		if (auto path = ecrs.context.findComponent!(doir.components.source.PathHash)(*commitState.store, entity))
			if (fp.hashtable.insert(ByKey(), byPath, Keyed(path.value, entity)) is null) return false;

	// Named: the name path, with the occurrence index among same-named siblings.
	auto occurrences = fp.hashtable.create!Keyed();
	if (occurrences.isNull) return false;
	scope(exit) fp.hashtable.free(occurrences);
	foreach (i, name; names) {
		matched[i] = ecrs.registry.invalidEntity;
		paths[i] = 0;
		if (name == doir.core.strings.unnamed) continue;
		immutable nameHash = fp.algorithms.hashBytes(cast(const(ubyte)[]) doir.core.strings.text(*commitState.strings, name));
		auto seen = fp.hashtable.find(ByKey(), occurrences, nameHash);
		immutable occurrence = seen is null ? 0 : seen.entity + 1;
		if (seen is null) {
			if (fp.hashtable.insert(ByKey(), occurrences, Keyed(nameHash, 0)) is null) return false;
		} else seen.entity = occurrence;
		paths[i] = fp.algorithms.combine(fp.algorithms.combine(parentPath, nameHash), occurrence);
		auto found = fp.hashtable.find(ByKey(), byPath, paths[i]);
		if (found is null) continue;
		const oldName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*commitState.store, found.entity);
		if (oldName !is null && oldName.value == name) {
			matched[i] = found.entity;
			fp.hashtable.remove(ByKey(), byPath, paths[i]);
		}
	}

	// Unnamed: aligned by hash.
	fp.dynarray.DynamicArray!ulong oldHashes, newHashes;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) oldUnnamed;
	fp.dynarray.DynamicArray!size_t newIndex;
	fp.dynarray.DynamicArray!(size_t[2]) pairs;
	scope(exit) { fp.dynarray.free(oldHashes); fp.dynarray.free(newHashes); fp.dynarray.free(oldUnnamed); fp.dynarray.free(newIndex); fp.dynarray.free(pairs); }
	foreach (entity; old) {
		if (ecrs.context.hasComponent!(doir.components.source.PathHash)(*commitState.store, entity)) continue;
		if (!fp.dynarray.pushBack(oldUnnamed, entity) || !fp.dynarray.pushBack(oldHashes, ecrs.context.getComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity).value)) return false;
	}
	foreach (i, name; names) {
		if (name != doir.core.strings.unnamed) continue;
		if (!fp.dynarray.pushBack(newIndex, i) || !fp.dynarray.pushBack(newHashes, hashes[i])) return false;
	}
	if (!fp.algorithms.commonSubsequence(fp.dynarray.slice(oldHashes), fp.dynarray.slice(newHashes), maxEdits, pairs)) return false;
	foreach (pair; fp.dynarray.slice(pairs)) {
		assert(names[newIndex[pair[1]]] == doir.core.strings.unnamed, "an unnamed match over a named entry, or matched twice");
		assert(matched[newIndex[pair[1]]] == ecrs.registry.invalidEntity, "an unnamed match over a named entry, or matched twice");
		matched[newIndex[pair[1]]] = oldUnnamed[pair[0]];
	}
	return true;
}

// Order keys for a block's new entries: matched ones keep theirs along a longest increasing run, the rest go between neighbours.
// False on refusal.
private bool assignPositions(ref Commit commitState, doir.core.positions.Position parent, const(ecrs.registry.EntityId)[] matched, bool rekey, doir.core.positions.Position[] out_) {
	immutable count = matched.length;
	assert(out_.length == count, "positions assigned into nowhere");
	fp.dynarray.DynamicArray!(doir.core.positions.Position) old;
	fp.dynarray.DynamicArray!size_t tails, previous;
	fp.dynarray.DynamicArray!bool keep;
	scope(exit) { fp.dynarray.free(old); fp.dynarray.free(tails); fp.dynarray.free(previous); fp.dynarray.free(keep); }
	foreach (i; 0 .. count) {
		immutable keepPos = matched[i] != ecrs.registry.invalidEntity && !rekey;
		auto at = keepPos ? ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, matched[i]) : null;
		if (!fp.dynarray.pushBack(old, at is null ? doir.core.positions.end : at.at)
			|| !fp.dynarray.pushBack(previous, fp.pointer.notFound)
			|| !fp.dynarray.pushBack(keep, false))
			return false;
	}
	foreach (i; 0 .. count) {
		if (old[i] == doir.core.positions.end) continue;
		immutable at = fp.algorithms.lowerBound!((token, key) => doir.core.positions.precedes(commitState.engine.positions, old[token], old[key]))(fp.dynarray.slice(tails), i);
		if (at > 0) previous[i] = tails[at - 1];
		if (at == fp.dynarray.size(tails)) {
			if (!fp.dynarray.pushBack(tails, i)) return false;
		} else tails[at] = i;
	}
	if (fp.dynarray.size(tails))
		for (size_t i = tails[fp.dynarray.size(tails) - 1]; i != fp.pointer.notFound; i = previous[i]) keep[i] = true;

	size_t nextKept = 0;
	doir.core.positions.Position before = doir.core.positions.end;
	foreach (i; 0 .. count) {
		if (keep[i]) {
			out_[i] = before = old[i];
			continue;
		}
		if (nextKept <= i) {
			nextKept = i + 1;
			while (nextKept < count && !keep[nextKept]) ++nextKept;
		}
		immutable after = nextKept < count ? old[nextKept] : doir.core.positions.end;
		out_[i] = before = doir.core.positions.between(commitState.engine.positions, parent, before, after);
		if (before == doir.core.positions.refused) return false;
	}
	foreach (i; 1 .. count) assert(doir.core.positions.precedes(commitState.engine.positions, out_[i - 1], out_[i]), "a block's entries given positions out of order (C-Order)");
	return true;
}

// Whether `e`'s old text, starting at `oldStart`, equals `record`'s up to `end`; `whole` also requires the same length.
private bool sameText(ref Commit commitState, size_t oldStart, uint oldLength, ref const doir.core.syntax.parser.Record record, size_t end, bool whole) {
	assert(record.spanStart <= end, "comparing text past the commit's");
	assert(end <= commitState.text.length, "comparing text past the commit's");
	immutable length = end - record.spanStart;
	if (!commitState.hadText || (whole && length != oldLength) || length > oldLength) return false;
	return fp.rope.equalAt(commitState.oldText, oldStart, commitState.text[record.spanStart .. end]);
}

// --- syntax errors -----------------------------------------------------------

// Fills `c.owned`: each error's innermost record whose block holds its token, the closing brace included, ordered by that record.
// False on refusal.
private bool assignErrors(ref Commit commitState) @trusted {
	auto records = fp.dynarray.slice(commitState.syntax.records);
	auto errors = fp.dynarray.slice(commitState.syntax.errors);
	if (errors.length == 0) return true;
	fp.dynarray.DynamicArray!uint parents;
	fp.dynarray.DynamicArray!uint open;
	scope(exit) { fp.dynarray.free(parents); fp.dynarray.free(open); }
	if (records.length && fp.dynarray.growToSize(parents, records.length) is null) return false;
	foreach (recordIndex, record; records) {
		while (fp.dynarray.size(open) && records[open[fp.dynarray.size(open) - 1]].end <= recordIndex) cast(void) fp.dynarray.removeLast(open);
		parents[recordIndex] = fp.dynarray.size(open) ? open[fp.dynarray.size(open) - 1] : rootOwner;
		if (!fp.dynarray.pushBack(open, cast(uint) recordIndex)) return false;
	}
	if (fp.dynarray.growToSize(commitState.owned, errors.length) is null) return false;
	foreach (i, error; errors) {
		// The last record starting at or before the token, then out through its parents to one whose block holds it.
		immutable after = fp.algorithms.lowerBound!((record, token) => record.first <= token)(records, error.token);
		uint record = after == 0 ? rootOwner : cast(uint) (after - 1);
		while (record != rootOwner && !(records[record].blockOpen != doir.core.syntax.parser.noBlock && records[record].blockOpen < error.token && error.token <= records[record].blockClose))
			record = parents[record];
		commitState.owned[i] = HeldError(record, cast(uint) i);
	}
	std.algorithm.sorting.sort!((ref annotation, ref blockEntity) => annotation.owner != blockEntity.owner ? annotation.owner < blockEntity.owner : annotation.error < blockEntity.error)(commitState.owned[0 .. errors.length]);
	foreach (i; 0 .. errors.length) assert(commitState.owned[i].owner == rootOwner || commitState.owned[i].owner < records.length, "an error held by a record the syntax does not have");
	return true;
}

// Appends to `list` the errors of `owner`'s block in `c.syntax`, offsets taken from `holderStart` in the file.
// False on refusal.
private bool gatherErrors(ref Commit commitState, uint owner, size_t holderStart, ref doir.core.components.source.SyntaxErrors list) {
	auto owned = fp.dynarray.slice(commitState.owned);
	immutable first = fp.algorithms.lowerBound!((offset, key) => offset.owner < key)(owned, owner);
	size_t end = first;
	while (end < owned.length && owned[end].owner == owner) ++end;
	immutable before = fp.dynarray.size(list.errors);
	foreach (offset; owned[first .. end]) {
		immutable error = commitState.syntax.errors[offset.error];
		assert(commitState.base + error.at >= holderStart, "an error before the block that holds it");
		doir.core.components.source.StoredError stored;
		stored.at = cast(uint) (commitState.base + error.at - holderStart);
		immutable open = doir.core.syntax.parser.opening(*commitState.syntax, error);
		if (open != fp.pointer.notFound) stored.opening = cast(uint) (commitState.base + open - holderStart);
		stored.message = doir.core.syntax.parser.describe(*commitState.syntax, commitState.text, error);
		stored.hint = doir.core.syntax.parser.hint(*commitState.syntax, commitState.text, error);
		stored.note = doir.core.syntax.parser.explain(*commitState.syntax, commitState.text, error);
		stored.fixes = doir.core.syntax.parser.fixes(*commitState.syntax, commitState.text, error);
		if (stored.message.isNull || stored.hint.isNull || stored.note.isNull) {
			fp.string.free(stored.message);
			fp.string.free(stored.hint);
			fp.string.free(stored.note);
			return false;
		}
		if (!fp.dynarray.pushBack(list.errors, stored)) return false;
	}
	assert(fp.dynarray.size(list.errors) == before + (end - first), "gathered other than the block's errors");
	return true;
}

// Makes `list`, which it takes over, `e`'s `SyntaxErrors`, or removes the component if `list` is empty.
// False on refusal.
private bool setErrors(ref Commit commitState, ecrs.registry.EntityId entity, ref doir.core.components.source.SyntaxErrors list) {
	if (fp.dynarray.size(list.errors) == 0) {
		list.finalize();
		return !ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, entity) || ecrs.context.removeComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, entity);
	}
	auto moved = list;
	list.errors = typeof(list.errors).init;
	assert(fp.dynarray.size(moved.errors) > 0, "setting an empty error list rather than removing it");
	return ecrs.context.setComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, entity, moved);
}

// Replaces `e`'s `SyntaxErrors` with `owner`'s block's from `c.syntax`, offset by `holderStart`, removing the component when empty.
// False on refusal.
private bool storeErrors(ref Commit commitState, uint owner, ecrs.registry.EntityId entity, size_t holderStart) {
	doir.core.components.source.SyntaxErrors list;
	scope(exit) list.finalize();
	return gatherErrors(commitState, owner, holderStart, list) && setErrors(commitState, entity, list);
}

// Moves `holder`'s errors at or after `from`, bytes from its start, by `delta`, writing a copy so a rollback restores them.
// False on refusal.
private bool shiftErrors(ref Commit commitState, ecrs.registry.EntityId holder, size_t from, ptrdiff_t delta) {
	auto held = ecrs.context.findComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, holder);
	if (held is null) return true;
	assert(ecrs.context.inTransaction(*commitState.store), "shifting errors outside the commit's transaction, which no rollback would restore");
	doir.core.components.source.SyntaxErrors list;
	scope(exit) list.finalize();
	foreach (error; fp.dynarray.slice(held.errors)) {
		auto copy = doir.core.components.source.StoredError(error.at, error.opening);
		copy.fixes = error.fixes;
		if (copy.at >= from) copy.at = cast(uint) (copy.at + delta);
		if (copy.opening != doir.core.components.source.noOpening && copy.opening >= from) copy.opening = cast(uint) (copy.opening + delta);
		copy.message = fp.string.clone(fp.string.slice(error.message)).get(fp.string.String.init);
		copy.hint = fp.string.clone(fp.string.slice(error.hint)).get(fp.string.String.init);
		copy.note = fp.string.clone(fp.string.slice(error.note)).get(fp.string.String.init);
		if (copy.message.isNull || copy.hint.isNull || copy.note.isNull) {
			fp.string.free(copy.message);
			fp.string.free(copy.hint);
			fp.string.free(copy.note);
			return false;
		}
		if (!fp.dynarray.pushBack(list.errors, copy)) return false;
	}
	auto moved = list;
	list.errors = typeof(list.errors).init;
	return ecrs.context.setComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, holder, moved);
}


// --- the commit, continued ---------------------------------------------------

// Queues record `r`'s rebuild into `e`, an entry of `block` named `name`, making here the part entities its description needs.
// False on refusal.
private bool defer(ref Commit commitState, size_t record, ecrs.registry.EntityId entity, ecrs.registry.EntityId block, doir.core.strings.StringId name) {
	assert(commitState.deferring, "deferring a rebuild with nothing to apply on a worker");
	assert(!commitState.described.isNull, "deferring a rebuild with nothing to apply on a worker");
	assert(entity != ecrs.registry.invalidEntity, "deferring a rebuild into no entity or block");
	assert(block != ecrs.registry.invalidEntity, "deferring a rebuild into no entity or block");
	auto old = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*commitState.store, entity);
	immutable have = old is null ? 0 : fp.dynarray.size(old.related);
	Deferred declaration = Deferred(record, entity, block, name);
	foreach (i; have .. commitState.described[record].parts) {
		immutable part = ecrs.context.addEntity(*commitState.store);
		if (part == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(declaration.fresh, part)) {
			fp.dynarray.free(declaration.fresh);
			return false;
		}
	}
	assert(have + fp.dynarray.size(declaration.fresh) >= commitState.described[record].parts, "a deferred rebuild with too few part entities");
	if (fp.dynarray.pushBack(commitState.deferred, declaration)) return true;
	fp.dynarray.free(declaration.fresh);
	return false;
}

// Runs `d` on a worker: the rebuild, then what it cleared.
// False on refusal.
private bool runDeferred(ref Commit commitState, ref Deferred declaration) {
	assert(declaration.record < fp.dynarray.size(commitState.syntax.records), "a deferred rebuild of no record or entity");
	assert(declaration.entity != ecrs.registry.invalidEntity, "a deferred rebuild of no record or entity");
	auto store = commitState.store;
	doir.core.components.ast.Block list;
	// Only a declaration that still has a block keeps the list its contents wrote; a rebuild clears any other.
	auto block = commitState.syntax.records[declaration.record].blockOpen == doir.core.syntax.parser.noBlock ? null : ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, declaration.entity);
	if (block !is null) {
		list.related = fp.dynarray.clone(block.related);
		if (list.related.isNull && fp.dynarray.size(block.related)) return false;
	}
	if (!rebuild(commitState, declaration.record, declaration.entity, fp.dynarray.slice(declaration.fresh), &declaration.leftover)
		|| (declaration.name != doir.core.strings.unnamed && !ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, declaration.entity, doir.core.components.ast.Name(declaration.name)))
		|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, declaration.entity, doir.core.components.ast.Parent([declaration.block]))) {
		fp.dynarray.free(list.related);
		return false;
	}
	if (block !is null && !ecrs.context.setComponent!(doir.core.components.ast.Block)(*store, declaration.entity, list)) return false;
	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(*store, declaration.entity).parent == declaration.block, "a deferred rebuild that lost its parent (WF-Par)");
	return !declaration.mark || markChangedWithParts(commitState, declaration.entity);
}

// A worker's share of the deferred rebuilds.
private struct DeferredShare {
	Commit* commit;
	Deferred[] deferred;
}

private bool runShare(ref doir.query.QueryEngine, ref DeferredShare share) {
	assert(share.commit !is null, "a share of no commit");
	foreach (ref declaration; share.deferred)
		if (!runDeferred(*share.commit, declaration)) return false;
	return true;
}

// Runs the rebuilds `commitRecord` deferred, split among the workers, removing the old parts left over and emptying the queue.
// False on refusal.
private bool flushDeferred(ref Commit commitState) @trusted {
	auto all = fp.dynarray.slice(commitState.deferred);
	scope(exit) {
		foreach (ref declaration; all) {
			fp.dynarray.free(declaration.fresh);
			fp.dynarray.free(declaration.leftover);
		}
		fp.dynarray.clear(commitState.deferred);
	}
	if (all.length == 0) return true;
	// Each entity a rebuild writes gains each component at most once, so that many slots per storage are made beforehand.
	size_t entities = 0;
	foreach (ref declaration; all) entities += 1 + commitState.described[declaration.record].parts;
	// A refused reservation gives back the ones before it, which ordinary additions would otherwise take.
	static foreach (C; imported!"std.meta".AliasSeq!(doir.core.syntax.parser.ParsedComponents, doir.components.source.ParsedParts, doir.core.components.source.SourceSpan, doir.components.query.ChangedAt))
		if (!ecrs.context.reserveConcurrentAdds!C(*commitState.store, entities)) {
			ecrs.context.cancelConcurrentAdds(*commitState.store);
			return false;
		}
	auto pool = commitState.engine.workers;
	immutable workers = bc.threadpool.workerCount(pool);
	immutable share = (all.length + workers - 1) / workers;
	immutable count = (all.length + share - 1) / share; // at most `workers`
	mixin fp.pointer.allocateOnStack!(DeferredShare, "shares", "count");
	assert(count >= 1, "more shares than workers, or one with nothing to do");
	assert(count <= workers, "more shares than workers, or one with nothing to do");
	assert((count - 1) * share < all.length, "more shares than workers, or one with nothing to do");
	foreach (i; 0 .. count)
		shares[i] = DeferredShare(&commitState, all[i * share .. (i + 1) * share < all.length ? (i + 1) * share : all.length]);
	if (!ecrs.schedules.concurrentWrites(*commitState.engine, ecrs.schedules.parallel!runShare(pool, shares[0 .. count]))) return false;
	foreach (ref declaration; all)
		foreach (part; fp.dynarray.slice(declaration.leftover))
			if (!remove(commitState, part)) return false;
	return true;
}

private bool buildRecordEntity(ref Commit commitState, ecrs.registry.EntityId block, size_t recordIndex, ecrs.registry.EntityId entity, ref const doir.core.syntax.parser.Record record, bool deferred) {
	immutable name = record.name == doir.core.syntax.parser.unnamed ? doir.core.strings.unnamed : doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(commitState.syntax.tokens[record.name], commitState.text), *commitState.strings);
	if (record.name != doir.core.syntax.parser.unnamed && name == doir.core.strings.refused) return false;
	if (deferred) return defer(commitState, recordIndex, entity, block, name);
	if (!rebuild(commitState, recordIndex, entity)) return false;
	if (name != doir.core.strings.unnamed && !ecrs.context.setComponent!(doir.core.components.ast.Name)(*commitState.store, entity, doir.core.components.ast.Name(name))) return false;
	return ecrs.context.setComponent!(doir.core.components.ast.Parent)(*commitState.store, entity, doir.core.components.ast.Parent([block]));
}

// Writes record `recordIndex` of `commitState.syntax`, an entry of `block`, into `entity` (or `invalidEntity`), appending it to `entries`.
private bool commitRecord(ref Commit commitState, ecrs.registry.EntityId block, size_t recordIndex, ecrs.registry.EntityId entity, ulong path, doir.core.positions.Position key, size_t parentStart, size_t oldBase, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries) {
	assert(recordIndex < fp.dynarray.size(commitState.syntax.records), "committing a record the syntax does not have");
	immutable record = commitState.syntax.records[recordIndex];
	immutable start = commitState.base + record.spanStart;
	assert(start >= parentStart, "a record before its parent, or ending before it starts");
	assert(record.spanEnd >= record.spanStart, "a record before its parent, or ending before it starts");
	if (!fp.dynarray.pushBack(entries, entity)) return false;
	immutable span = doir.core.components.source.SourceSpan(cast(uint) (start - parentStart), record.spanEnd - record.spanStart);
	bool changed = false, built = false;
	size_t oldStart = 0;
	const(ecrs.registry.EntityId)[] oldChildren = null;
	if (entity != ecrs.registry.invalidEntity) {
		immutable oldSpan = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity);
		oldStart = oldBase + oldSpan.offset;
		immutable kept = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity).at == key;
		// Unchanged text, nested declarations included, at an unchanged key: nothing below it can differ but where it starts.
		if (kept && sameText(commitState, oldStart, oldSpan.length, record, record.spanEnd, true))
			return ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity, span);
		if (auto inner = ecrs.context.findComponent!(doir.core.components.ast.Block)(*commitState.store, entity)) oldChildren = fp.dynarray.slice(inner.related);
		immutable header = record.blockOpen == doir.core.syntax.parser.noBlock ? record.spanEnd : commitState.syntax.tokens[record.blockOpen].start;
		if (ecrs.context.getComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity).value != record.hash) changed = built = true;
		else if (!sameText(commitState, oldStart, oldSpan.length, record, header, record.blockOpen == doir.core.syntax.parser.noBlock))
			built = true; // only trivia moved in its own text: rebuilt for its parts' spans, unchanged
	} else {
		entity = ecrs.context.addEntity(*commitState.store);
		if (entity == ecrs.registry.invalidEntity) return false;
		entries[fp.dynarray.size(entries) - 1] = entity;
		changed = built = true;
	}

	immutable deferred = built && commitState.deferring && !commitState.described.isNull && commitState.describedSyntax is commitState.syntax;
	if (built && !buildRecordEntity(commitState, block, recordIndex, entity, record, deferred)) return false;
	if (record.name != doir.core.syntax.parser.unnamed && !ecrs.context.setComponent!(doir.components.source.PathHash)(*commitState.store, entity, doir.components.source.PathHash(path))) return false;
	if (!ecrs.context.setComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity, doir.components.source.SyntaxHash(record.hash))) return false;
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity, span)) return false;

	const at = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity);
	immutable moved = at is null || at.at != key;
	if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity, doir.core.components.source.LexicalPosition(key))) return false;
	if (changed || moved) {
		// A deferred rebuild has not made the parts yet, so the worker marks them.
		if (deferred) commitState.deferred[fp.dynarray.size(commitState.deferred) - 1].mark = true;
		else if (!markChangedWithParts(commitState, entity)) return false;
	}

	assert(ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity) == span, "a committed record with another span");
	if (record.blockOpen == doir.core.syntax.parser.noBlock) {
		if (ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, entity) && !ecrs.context.removeComponent!(doir.core.components.source.SyntaxErrors)(*commitState.store, entity)) return false;
		foreach (child; oldChildren)
			if (!removeTree(commitState, child)) return false;
		return true;
	}
	return storeErrors(commitState, cast(uint) recordIndex, entity, start)
		&& commitBlock(commitState, entity, oldChildren, recordIndex + 1, record.end, path ? path : record.hash, key, start, oldStart, moved);
}

// Marks `e` and the parts the parse made for it changed.
// False on refusal.
private bool markChangedWithParts(ref Commit commitState, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "marking no entity changed");
	if (!doir.query.markChanged(*commitState.engine, entity)) return false;
	if (auto all = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*commitState.store, entity))
		foreach (part; fp.dynarray.slice(all.related))
			if (!doir.query.markChanged(*commitState.engine, part)) return false;
	return true;
}

// Gives `block` its new `entries`, removing the `old` ones `matched` kept none of, and marks it if the list changed.
// False on refusal.
private bool finishBlock(ref Commit commitState, ecrs.registry.EntityId block, const(ecrs.registry.EntityId)[] old, const(ecrs.registry.EntityId)[] matched, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries) {
	// Searched sorted, so a block of many entries costs no more than sorting them.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) kept;
	scope(exit) fp.dynarray.free(kept);
	if (!fp.dynarray.concatenate(kept, matched)) return false;
	std.algorithm.sorting.sort(fp.dynarray.slice(kept));
	foreach (entity; old) {
		immutable at = fp.algorithms.lowerBound!((annotation, blockEntity) => annotation < blockEntity)(fp.dynarray.slice(kept), entity);
		if ((at == fp.dynarray.size(kept) || kept[at] != entity) && !removeTree(commitState, entity)) return false;
	}
	// Compared with `old`, not the list in the store, which a rebuild of `block` emptied.
	immutable differs = old != fp.dynarray.slice(entries);
	foreach (entity; fp.dynarray.slice(entries)) {
		assert(entity != ecrs.registry.invalidEntity, "a block entry is invalidEntity");
		assert(entity != block, "a block entry is the block itself");
	}
	doir.core.components.ast.Block list;
	list.related = entries;
	entries = typeof(entries).init;
	if (!ecrs.context.setComponent!(doir.core.components.ast.Block)(*commitState.store, block, list)) return false;
	if (!differs) return true;
	// The names indexed from the old entries no longer describe the block; the next lookup indexes it again (R-Unqual).
	if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*commitState.store, block)) cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*commitState.store, block); // removal outside a transaction cannot fail
	return doir.query.markChanged(*commitState.engine, block);
}

// Matches records `low` to `high` of `c.syntax`, `block`'s contents, against `old` and writes them, recursing; `parentStart` and `oldBase` locate the block.
// False on refusal.
private bool commitBlock(ref Commit commitState, ecrs.registry.EntityId block, const(ecrs.registry.EntityId)[] old, size_t low, size_t high, ulong parentPath, doir.core.positions.Position parentAt, size_t parentStart, size_t oldBase, bool rekey) {
	assert(low <= high, "a block's records past the syntax");
	assert(high <= fp.dynarray.size(commitState.syntax.records), "a block's records past the syntax");
	assert(block != ecrs.registry.invalidEntity, "committing the contents of no block");
	auto records = commitState.syntax.records;
	fp.dynarray.DynamicArray!uint newRecords;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) names;
	fp.dynarray.DynamicArray!ulong hashes, paths;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) matched, entries;
	fp.dynarray.DynamicArray!(doir.core.positions.Position) keys;
	scope(exit) { fp.dynarray.free(newRecords); fp.dynarray.free(names); fp.dynarray.free(hashes); fp.dynarray.free(matched); fp.dynarray.free(entries); fp.dynarray.free(paths); fp.dynarray.free(keys); }
	for (size_t record = low; record < high; record = records[record].end) {
		immutable name = records[record].name == doir.core.syntax.parser.unnamed ? doir.core.strings.unnamed : doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(commitState.syntax.tokens[records[record].name], commitState.text), *commitState.strings);
		if ((records[record].name != doir.core.syntax.parser.unnamed && name == doir.core.strings.refused)
			|| !fp.dynarray.pushBack(newRecords, cast(uint) record) || !fp.dynarray.pushBack(names, name) || !fp.dynarray.pushBack(hashes, records[record].hash))
			return false;
	}
	immutable count = fp.dynarray.size(newRecords);
	if (count) {
		if (fp.dynarray.growToSize(matched, count) is null || fp.dynarray.growToSize(paths, count) is null || fp.dynarray.growToSize(keys, count) is null) return false;
		if (!match(commitState, old, fp.dynarray.slice(names), fp.dynarray.slice(hashes), parentPath, fp.dynarray.slice(matched), fp.dynarray.slice(paths))) return false;
		if (!assignPositions(commitState, parentAt, fp.dynarray.slice(matched), rekey, fp.dynarray.slice(keys))) return false;
	}
	foreach (i, record; fp.dynarray.slice(newRecords))
		if (!commitRecord(commitState, block, record, matched[i], paths[i], keys[i], parentStart, oldBase, entries)) return false;
	assert(fp.dynarray.size(entries) == count, "a block written with another number of entries");
	return finishBlock(commitState, block, old, fp.dynarray.slice(matched), entries);
}


// --- chunks ------------------------------------------------------------------

// Bytes of `Commit.fileText` skimmed together; or, when `large`, one large named block-valued declaration whose contents are chunked in turn, its braces at `blockOpen` and `blockClose`.
private struct Piece {
	size_t start, end;
	size_t blockOpen, blockClose;
	bool large;
}

// An entry of a chunked block as `survey` found it: its text, its name (`unnamed` for `_`), its hash, and its piece.
private struct Child {
	size_t start, end;
	doir.core.strings.StringId name;
	ulong hash;
	size_t piece;
}

// What `survey` found: pieces and entries, the block's own syntax errors, and, if `hashed`, its hash carried through them.
// Plain data, released by `free`.
private struct Survey {
	fp.dynarray.DynamicArray!Piece pieces;
	fp.dynarray.DynamicArray!Child children;
	doir.core.components.source.SyntaxErrors errors;
	bool hashed; // a file's root has no hash to carry
	ulong hash;
}

private void free(ref Survey surveyState) {
	foreach (ref child; fp.dynarray.slice(surveyState.children)) assert(child.piece < fp.dynarray.size(surveyState.pieces), "an entry of a piece the survey does not have");
	fp.dynarray.free(surveyState.pieces);
	fp.dynarray.free(surveyState.children);
	surveyState.errors.finalize();
}

// The bytes `cut` stops at; it skips every other byte without looking at it.
private immutable bool[256] structural = () {
	bool[256] table;
	foreach (commitState; "\n\r{}()\"'/#") table[commitState] = true;
	return table;
}();

// Whether the pieces from `first` on run without gap or overlap from `low` to `high`.
private bool piecesCover(const(Piece)[] pieces, size_t first, size_t low, size_t high) {
	auto run = pieces[first .. $];
	if (low == high) return true;
	if (run.length == 0 || run[0].start != low || run[$ - 1].end != high) return false;
	foreach (k; 1 .. run.length) {
		if (run[k - 1].end != run[k].start) return false;
	}
	return true;
}

private size_t skipStringOrComment(const(char)[] text, size_t i, size_t high) {
	immutable commitState = text[i];
	if ((commitState == '/' && i + 1 < high && text[i + 1] == '/') || commitState == '#') {
		while (i < high && text[i] != '\n' && text[i] != '\r') ++i;
		return i;
	}
	if (commitState == '/' && i + 1 < high && text[i + 1] == '*') {
		i += 2;
		while (i + 1 < high && !(text[i] == '*' && text[i + 1] == '/')) ++i;
		return i + 2;
	}
	if (commitState == '"') {
		size_t quotes = 0;
		while (i < high && text[i] == '"') {
			++quotes;
			++i;
		}
		if (quotes >= 3) {
			// A raw string closes at the next run of as many quotes.
			for (size_t run = 0; i < high && run < quotes; ++i) run = text[i] == '"' ? run + 1 : 0;
		} else if (quotes == 1) {
			while (i < high && text[i] != '"' && text[i] != '\n' && text[i] != '\r') i += text[i] == '\\' ? 2 : 1;
			++i;
		}
		return i;
	}
	++i;
	while (i < high && text[i] != '\'' && text[i] != '\n' && text[i] != '\r') i += text[i] == '\\' ? 2 : 1;
	return i + 1;
}

private void updateCutBrackets(const(char)[] text, size_t low, size_t i, ref size_t braces, ref size_t parens, ref size_t open, ref size_t close) {
	immutable commitState = text[i];
	if (commitState == '(') {
		++parens;
	} else if (commitState == ')') {
		if (parens) --parens;
	} else if (commitState == '{') {
		if (braces == 0 && parens == 0 && open == fp.pointer.notFound) {
			// A block value follows `=`, perhaps across whitespace and newlines.
			size_t j = i;
			while (j > low && (text[j - 1] == ' ' || text[j - 1] == '\t' || text[j - 1] == '\n' || text[j - 1] == '\r')) --j;
			if (j > low && text[j - 1] == '=') open = i;
		}
		++braces;
	} else if (commitState == '}' && braces && --braces == 0 && open != fp.pointer.notFound && close == fp.pointer.notFound) {
		close = i;
	}
}

private bool cut(const(char)[] text, size_t low, size_t high, ref fp.dynarray.DynamicArray!Piece pieces) {
	immutable before = fp.dynarray.size(pieces);
	size_t from = low, statement = low, open = fp.pointer.notFound, close = fp.pointer.notFound;
	size_t braces = 0, parens = 0;
	// A statement starts at `at`, or the contents end there.
	bool boundary(size_t at) {
		bool ok = true;
		if (open != fp.pointer.notFound && close != fp.pointer.notFound && close - open > chunkBytes) {
			if (statement > from) ok = fp.dynarray.pushBack(pieces, Piece(from, statement));
			ok = ok && fp.dynarray.pushBack(pieces, Piece(statement, at, open, close, true));
			from = at;
		} else if (at > from && (at - from >= chunkBytes || at == high)) {
			ok = fp.dynarray.pushBack(pieces, Piece(from, at));
			from = at;
		}
		statement = at;
		open = close = fp.pointer.notFound;
		return ok;
	}
	size_t i = low;
	while (i < high) {
		while (i < high && !structural[text[i]]) ++i;
		if (i == high) break;
		immutable commitState = text[i];
		if (commitState == '\n' || commitState == '\r') {
			++i;
			if (braces || parens) continue;
			size_t j = i;
			while (j < high && (text[j] == ' ' || text[j] == '\t')) ++j;
			if (j < high) {
				immutable declaration = text[j];
				if (((declaration >= 'a' && declaration <= 'z') || (declaration >= 'A' && declaration <= 'Z') || declaration == '_' || declaration == '%' || declaration >= 0x80) && !boundary(i)) return false;
			}
		} else if (commitState == '#' || commitState == '"' || commitState == '\'' || (commitState == '/' && i + 1 < high && (text[i + 1] == '/' || text[i + 1] == '*'))) {
			i = skipStringOrComment(text, i, high);
		} else {
			updateCutBrackets(text, low, i, braces, parens, open, close);
			++i;
		}
	}
	immutable cutAll = boundary(high);
	assert(!cutAll || piecesCover(fp.dynarray.slice(pieces), before, low, high), "pieces that do not cover the text cut, or overlap");
	return cutAll;
}

// Whether a piece in `syntax` ends between statements: no unterminated token, no error at its end, and no statement closed there unless the file ends.
private bool endsBetweenStatements(ref const doir.core.syntax.parser.Syntax syntax, bool atEnd) {
	if (atEnd) return true;
	assert(fp.dynarray.size(syntax.tokens) > 0, "a skimmed piece without its end token");
	immutable last = fp.dynarray.size(syntax.tokens) - 1;
	foreach (token; fp.dynarray.slice(syntax.tokens)) {
		if (token.kind == doir.core.syntax.lexer.TokenKind.unterminated) return false;
	}
	foreach (error; fp.dynarray.slice(syntax.errors)) {
		if (error.token == last) return false;
	}
	auto records = fp.dynarray.slice(syntax.records);
	for (size_t record = 0; record < records.length; record = records[record].end) {
		if (records[record].terminator == last) return false;
	}
	return true;
}

// Skims `piece`, a large declaration, leaving out its contents: header, empty block and what follows, into `syntax` and caller-freed `text`.
// False on refusal.
private bool skimHeader(ref Commit commitState, ref const Piece piece, uint depth, ref doir.core.syntax.parser.Syntax syntax, ref fp.string.String text) {
	doir.core.syntax.parser.free(syntax);
	fp.string.free(text);
	assert(piece.large, "a header of a piece that is not a large declaration");
	assert(piece.start <= piece.blockOpen, "a header of a piece that is not a large declaration");
	assert(piece.blockOpen < piece.blockClose, "a header of a piece that is not a large declaration");
	assert(piece.blockClose < piece.end, "a header of a piece that is not a large declaration");
	text = fp.string.joined(commitState.fileText[piece.start .. piece.blockOpen], "{}", commitState.fileText[piece.blockClose + 1 .. piece.end]).get(fp.string.String.init);
	assert(text.isNull || fp.string.size(text) == piece.end - piece.start - (piece.blockClose - piece.blockOpen - 1), "a header that kept some of its contents");
	return !text.isNull && doir.core.syntax.parser.skim(fp.string.slice(text), syntax, depth);
}

// How many pieces each worker skims ahead: enough to keep it busy while the store is written, few enough to keep tokens small.
private enum size_t aheadPerWorker = 2;

// One piece for a worker to skim and, if `strings` is set, describe fully, reading only its text and interning into `strings`.
private struct SkimJob {
	const(char)[] text;
	uint depth;
	size_t piece;
	doir.core.strings.Strings* strings;
	doir.core.syntax.parser.Syntax syntax;
	fp.dynarray.DynamicArray!(doir.core.syntax.parser.Description) described; // one per record
	bool skimmed;
}

private void freeDescribed(ref fp.dynarray.DynamicArray!(doir.core.syntax.parser.Description) described) {
	foreach (ref declaration; fp.dynarray.slice(described)) doir.core.syntax.parser.free(declaration);
	fp.dynarray.free(described);
}

// False if the piece could not be skimmed or described, which `SkimJob.skimmed` also records.
private bool skimJob(ref doir.query.QueryEngine, ref SkimJob j) @trusted {
	j.skimmed = doir.core.syntax.parser.skim(j.text, j.syntax, j.depth);
	if (!j.skimmed || j.strings is null) return j.skimmed;
	immutable count = fp.dynarray.size(j.syntax.records);
	if (count && fp.dynarray.growToSize(j.described, count) is null) return j.skimmed = false;
	foreach (record; 0 .. count) {
		j.described[record] = doir.core.syntax.parser.Description.init;
		if (!doir.core.syntax.parser.describe(j.syntax, j.text, record, *j.strings, j.described[record])) return j.skimmed = false;
	}
	assert(fp.dynarray.size(j.described) == count, "a description per record, it is not");
	return true;
}

// Pieces skimmed ahead, handed out in order.
// Plain data, released by `free`.
private struct SkimmedAhead {
	fp.dynarray.DynamicArray!SkimJob jobs;
	size_t next;
}

private void free(ref SkimmedAhead ahead) {
	foreach (ref job; fp.dynarray.slice(ahead.jobs)) {
		doir.core.syntax.parser.free(job.syntax);
		freeDescribed(job.described);
	}
	fp.dynarray.free(ahead.jobs);
	ahead = SkimmedAhead.init;
}

// Skims piece `p` into empty `syntax`, from `ahead` or a fresh batch on the workers; with `described`, describes records ahead for `rebuild`.
// False on refusal.
private bool skimPiece(ref Commit commitState, ref SkimmedAhead ahead, const(Piece)[] pieces, const(bool)[] wanted, size_t pieceIndex, uint depth, ref doir.core.syntax.parser.Syntax syntax, fp.dynarray.DynamicArray!(doir.core.syntax.parser.Description)* described = null) @trusted {
	if (ahead.next == fp.dynarray.size(ahead.jobs) || ahead.jobs[ahead.next].piece != pieceIndex) {
		free(ahead);
		auto pool = commitState.engine.workers;
		immutable batch = pool is null ? 1 : bc.threadpool.workerCount(pool) * aheadPerWorker;
		for (size_t nextPiece = pieceIndex; nextPiece < pieces.length && fp.dynarray.size(ahead.jobs) < batch; ++nextPiece) {
			if (nextPiece == pieceIndex || wanted[nextPiece]) {
				immutable serial = described is null || pool is null;
				if (!fp.dynarray.pushBack(ahead.jobs, SkimJob(commitState.fileText[pieces[nextPiece].start .. pieces[nextPiece].end], depth, nextPiece, serial ? null : commitState.strings))) return false;
			}
		}
		// A piece that fails is seen below, through its `skimmed`, only when it is the one wanted.
		cast(void) ecrs.schedules.parallel!skimJob(*commitState.engine, pool, fp.dynarray.slice(ahead.jobs));
	}
	auto job = &ahead.jobs[ahead.next++];
	assert(job.piece == pieceIndex, "handed a piece skimmed for another");
	if (!job.skimmed) return false;
	syntax = job.syntax;
	job.syntax = doir.core.syntax.parser.Syntax.init;
	if (described !is null) {
		*described = job.described;
		job.described = typeof(job.described).init;
	}
	return true;
}

// Surveys contents from `low` to `high`: cuts and skims pieces, merges unsafe cuts, records entries, errors and `s.hash`'s hash; false when uncuttable, null on refusal.
private std.typecons.Nullable!bool survey(ref Commit commitState, size_t low, size_t high, uint depth, bool atEnd, size_t holderStart, ref Survey surveyState) {
	if (!cut(commitState.fileText, low, high, surveyState.pieces)) return typeof(return).init;
	doir.core.syntax.parser.Syntax syntax;
	fp.string.String header;
	SkimmedAhead ahead;
	fp.dynarray.DynamicArray!bool wanted;
	scope(exit) { doir.core.syntax.parser.free(syntax); fp.string.free(header); free(ahead); fp.dynarray.free(wanted); }
	foreach (piece; fp.dynarray.slice(surveyState.pieces))
		if (!fp.dynarray.pushBack(wanted, !piece.large)) return typeof(return).init;
	for (size_t pieceIndex = 0; pieceIndex < fp.dynarray.size(surveyState.pieces);) {
		immutable piece = surveyState.pieces[pieceIndex];
		immutable last = pieceIndex + 1 == fp.dynarray.size(surveyState.pieces);
		if (piece.large) {
			if (!skimHeader(commitState, piece, depth, syntax, header)) return typeof(return).init;
			auto records = fp.dynarray.slice(syntax.records);
			if (!endsBetweenStatements(syntax, atEnd && last) || fp.dynarray.size(syntax.errors) || records.length != 1 || records[0].blockOpen == doir.core.syntax.parser.noBlock || records[0].name == doir.core.syntax.parser.unnamed) {
				surveyState.pieces[pieceIndex].large = false; // taken as an ordinary piece instead
				wanted[pieceIndex] = true;
				continue;
			}
			immutable name = doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(syntax.tokens[records[0].name], fp.string.slice(header)), *commitState.strings);
			if (name == doir.core.strings.refused) return typeof(return).init;
			// Past the empty block, the header's offsets are the file's less the contents left out.
			immutable start = piece.start + records[0].spanStart, end = piece.start + records[0].spanEnd + (piece.blockClose - piece.blockOpen - 1);
			if (!fp.dynarray.pushBack(surveyState.children, Child(start, end, name, 0, pieceIndex))) return typeof(return).init;
			if (surveyState.hashed) surveyState.hash = doir.core.syntax.parser.hashTokens(surveyState.hash, syntax, fp.string.slice(header), 0, fp.dynarray.size(syntax.tokens) - 1, 0);
			++pieceIndex;
			continue;
		}
		commitState.text = commitState.fileText[piece.start .. piece.end];
		commitState.base = piece.start;
		doir.core.syntax.parser.free(syntax);
		if (!skimPiece(commitState, ahead, fp.dynarray.slice(surveyState.pieces), fp.dynarray.slice(wanted), pieceIndex, depth, syntax)) return typeof(return).init;
		if (!endsBetweenStatements(syntax, atEnd && last)) {
			if (last) return typeof(return)(false);
			version(unittest) ++mergedPieces;
			surveyState.pieces[pieceIndex + 1].start = piece.start;
			surveyState.pieces[pieceIndex + 1].large = false;
			cast(void) fp.dynarray.removeRange(surveyState.pieces, pieceIndex, 1);
			cast(void) fp.dynarray.removeRange(wanted, pieceIndex, 1);
			wanted[pieceIndex] = true;
			// The pieces skimmed ahead are numbered as they were, and the merged one must be skimmed again.
			free(ahead);
			continue;
		}
		commitState.syntax = &syntax;
		fp.dynarray.free(commitState.owned);
		immutable gathered = assignErrors(commitState) && gatherErrors(commitState, rootOwner, holderStart, surveyState.errors);
		fp.dynarray.free(commitState.owned);
		if (!gathered) return typeof(return).init;
		auto records = fp.dynarray.slice(syntax.records);
		for (size_t record = 0; record < records.length; record = records[record].end) {
			immutable name = records[record].name == doir.core.syntax.parser.unnamed ? doir.core.strings.unnamed : doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(syntax.tokens[records[record].name], commitState.text), *commitState.strings);
			if (records[record].name != doir.core.syntax.parser.unnamed && name == doir.core.strings.refused) return typeof(return).init;
			if (!fp.dynarray.pushBack(surveyState.children, Child(piece.start + records[record].spanStart, piece.start + records[record].spanEnd, name, records[record].hash, pieceIndex))) return typeof(return).init;
		}
		if (surveyState.hashed) surveyState.hash = doir.core.syntax.parser.hashTokens(surveyState.hash, syntax, commitState.text, 0, fp.dynarray.size(syntax.tokens) - 1, records.length ? 0 : doir.core.syntax.parser.noToken);
		++pieceIndex;
	}
	foreach (k; 1 .. fp.dynarray.size(surveyState.children)) assert(surveyState.children[k - 1].end <= surveyState.children[k].start, "surveyed entries out of order or overlapping");
	return typeof(return)(true);
}

// Whether `child`, matched to `e`, has its old text and order key `key`, so a commit only moves it; `oldBase` is its block's old start.
private bool onlyMoved(ref Commit commitState, ref const Child child, ecrs.registry.EntityId entity, doir.core.positions.Position key, size_t oldBase) {
	if (entity == ecrs.registry.invalidEntity || !commitState.hadText || ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity).at != key) return false;
	immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity);
	assert(child.start <= child.end, "an entry past the file");
	assert(child.end <= commitState.fileText.length, "an entry past the file");
	return span.length == child.end - child.start && fp.rope.equalAt(commitState.oldText, oldBase + span.offset, commitState.fileText[child.start .. child.end]);
}

// Writes `piece`, a large declaration whose contents cannot be cut between statements, into `e` as `commitRecord` does, skimmed in one piece.
// False on refusal.
private bool commitWhole(ref Commit commitState, ecrs.registry.EntityId block, ref const Piece piece, ecrs.registry.EntityId entity, ulong path, doir.core.positions.Position key, uint depth, size_t parentStart, size_t oldBase, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries) {
	version(unittest) ++largeFallbacks;
	doir.core.syntax.parser.Syntax whole;
	scope(exit) doir.core.syntax.parser.free(whole);
	commitState.text = commitState.fileText[piece.start .. piece.end];
	commitState.base = piece.start;
	if (!doir.core.syntax.parser.skim(commitState.text, whole, depth)) return false;
	assert(fp.dynarray.size(whole.records) >= 1, "a large declaration that skimmed to no record");
	commitState.syntax = &whole;
	fp.dynarray.free(commitState.owned);
	scope(exit) fp.dynarray.free(commitState.owned);
	return assignErrors(commitState) && commitRecord(commitState, block, 0, entity, path, key, parentStart, oldBase, entries);
}

// Writes `piece`, a large declaration, into `e` (its match or `ecrs.registry.invalidEntity`) as `commitRecord` does: header, chunked contents and hash.
// False on refusal.
private bool commitLarge(ref Commit commitState, ecrs.registry.EntityId block, ref const Piece piece, ref const Child child, ecrs.registry.EntityId entity, ulong path, doir.core.positions.Position key, uint depth, size_t parentStart, size_t oldBase, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries) {
	immutable span = doir.core.components.source.SourceSpan(cast(uint) (child.start - parentStart), cast(uint) (child.end - child.start));
	if (onlyMoved(commitState, child, entity, key, oldBase))
		return fp.dynarray.pushBack(entries, entity) && ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity, span);

	doir.core.syntax.parser.Syntax header;
	fp.string.String headerText;
	Survey inner;
	scope(exit) { doir.core.syntax.parser.free(header); fp.string.free(headerText); free(inner); }
	if (!skimHeader(commitState, piece, depth, header, headerText)) return false;
	assert(fp.dynarray.size(header.records) == 1, "a large declaration's header that is not one block-valued record");
	assert(header.records[0].blockOpen != doir.core.syntax.parser.noBlock, "a large declaration's header that is not one block-valued record");
	immutable record = header.records[0];
	inner.hashed = true;
	inner.hash = doir.core.syntax.parser.hashTokens(doir.core.syntax.parser.hashStart, header, fp.string.slice(headerText), record.first, record.blockOpen + 1);
	immutable surveyed = survey(commitState, piece.blockOpen + 1, piece.blockClose, depth + 1, false, child.start, inner);
	if (surveyed.isNull) return false;
	if (!surveyed.get) return commitWhole(commitState, block, piece, entity, path, key, depth, parentStart, oldBase, entries);

	version(unittest) ++largeCommits;
	size_t oldStart = 0;
	const(ecrs.registry.EntityId)[] oldChildren = null;
	bool headerMoved = true;
	ulong oldHash = 0;
	if (entity != ecrs.registry.invalidEntity) {
		immutable oldSpan = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity);
		oldStart = oldBase + oldSpan.offset;
		if (auto inside = ecrs.context.findComponent!(doir.core.components.ast.Block)(*commitState.store, entity)) oldChildren = fp.dynarray.slice(inside.related);
		oldHash = ecrs.context.getComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity).value;
		immutable headerLength = piece.blockOpen - child.start;
		headerMoved = !commitState.hadText || oldSpan.length < headerLength || !fp.rope.equalAt(commitState.oldText, oldStart, commitState.fileText[child.start .. piece.blockOpen]);
	}
	immutable fresh = entity == ecrs.registry.invalidEntity;
	if (fresh) {
		entity = ecrs.context.addEntity(*commitState.store);
		if (entity == ecrs.registry.invalidEntity) return false;
	}
	if (!fp.dynarray.pushBack(entries, entity)) return false;
	if (!ecrs.context.setComponent!(doir.components.source.PathHash)(*commitState.store, entity, doir.components.source.PathHash(path))) return false;
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*commitState.store, entity, span)) return false;
	const at = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity);
	immutable moved = at is null || at.at != key;
	if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*commitState.store, entity, doir.core.components.source.LexicalPosition(key))) return false;

	if (!commitRegion(commitState, entity, oldChildren, inner, depth + 1, path, key, child.start, oldStart, moved)) return false;
	immutable hash = doir.core.syntax.parser.hashTokens(inner.hash, header, fp.string.slice(headerText), record.blockClose, record.terminator);
	// Only now is the hash known, so the declaration is rebuilt after its contents; the rebuild empties their `Block`, which is put back.
	if (fresh || headerMoved || hash != oldHash) {
		doir.core.components.ast.Block list;
		list.related = fp.dynarray.clone(ecrs.context.getComponent!(doir.core.components.ast.Block)(*commitState.store, entity).related);
		if (list.related.isNull && fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*commitState.store, entity).related)) return false;
		commitState.syntax = &header;
		commitState.text = fp.string.slice(headerText);
		commitState.base = piece.start;
		if (!rebuild(commitState, 0, entity)
			|| !ecrs.context.setComponent!(doir.core.components.ast.Name)(*commitState.store, entity, doir.core.components.ast.Name(child.name))
			|| !ecrs.context.setComponent!(doir.core.components.ast.Parent)(*commitState.store, entity, doir.core.components.ast.Parent([block]))) {
			fp.dynarray.free(list.related);
			return false;
		}
		if (!ecrs.context.setComponent!(doir.core.components.ast.Block)(*commitState.store, entity, list)) return false;
	}
	if (!ecrs.context.setComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity, doir.components.source.SyntaxHash(hash))) return false;
	assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(*commitState.store, entity).parent == block || !(fresh || headerMoved || hash != oldHash), "a rebuilt large declaration under another parent (WF-Par)");
	return !(fresh || moved || hash != oldHash) || markChangedWithParts(commitState, entity);
}

// Writes the entries `s` found into `block`, as `commitBlock` does: matched and keyed together, pieces re-skimmed only when changed, errors stored.
// False on refusal.
private bool commitRegion(ref Commit commitState, ecrs.registry.EntityId block, const(ecrs.registry.EntityId)[] old, ref Survey surveyState, uint depth, ulong parentPath, doir.core.positions.Position parentAt, size_t parentStart, size_t oldBase, bool rekey) {
	auto children = fp.dynarray.slice(surveyState.children);
	immutable count = children.length;
	assert(block != ecrs.registry.invalidEntity, "committing a region into no block");
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) names;
	fp.dynarray.DynamicArray!ulong hashes, paths;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) matched, entries;
	fp.dynarray.DynamicArray!(doir.core.positions.Position) keys;
	doir.core.syntax.parser.Syntax syntax;
	scope(exit) { fp.dynarray.free(names); fp.dynarray.free(hashes); fp.dynarray.free(matched); fp.dynarray.free(entries); fp.dynarray.free(paths); fp.dynarray.free(keys); doir.core.syntax.parser.free(syntax); }
	foreach (child; children)
		if (!fp.dynarray.pushBack(names, child.name) || !fp.dynarray.pushBack(hashes, child.hash)) return false;
	if (count) {
		if (fp.dynarray.growToSize(matched, count) is null || fp.dynarray.growToSize(paths, count) is null || fp.dynarray.growToSize(keys, count) is null) return false;
		if (!match(commitState, old, fp.dynarray.slice(names), fp.dynarray.slice(hashes), parentPath, fp.dynarray.slice(matched), fp.dynarray.slice(paths))) return false;
		if (!assignPositions(commitState, parentAt, fp.dynarray.slice(matched), rekey, fp.dynarray.slice(keys))) return false;
	}

	// Which pieces have something changed, and so are skimmed again: workers can skim them ahead.
	fp.dynarray.DynamicArray!bool wanted;
	SkimmedAhead ahead;
	scope(exit) { fp.dynarray.free(wanted); free(ahead); }
	for (size_t pieceIndex = 0, k = 0; pieceIndex < fp.dynarray.size(surveyState.pieces); ++pieceIndex) {
		bool want = false;
		for (; k < count && children[k].piece == pieceIndex; ++k)
			if (!onlyMoved(commitState, children[k], matched[k], keys[k], oldBase)) want = true;
		if (!fp.dynarray.pushBack(wanted, want && !surveyState.pieces[pieceIndex].large)) return false;
	}

	size_t i = 0;
	foreach (pieceIndex, piece; fp.dynarray.slice(surveyState.pieces)) {
		size_t j = i;
		while (j < count && children[j].piece == pieceIndex) ++j;
		if (piece.large) {
			assert(j == i + 1, "a large piece holding other than one declaration");
			if (!commitLarge(commitState, block, piece, children[i], matched[i], paths[i], keys[i], depth, parentStart, oldBase, entries)) return false;
			i = j;
			continue;
		}
		if (!wanted[pieceIndex]) {
			foreach (k; i .. j) {
				immutable span = doir.core.components.source.SourceSpan(cast(uint) (children[k].start - parentStart), cast(uint) (children[k].end - children[k].start));
				if (!fp.dynarray.pushBack(entries, matched[k]) || !ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*commitState.store, matched[k], span)) return false;
			}
			i = j;
			continue;
		}
		commitState.text = commitState.fileText[piece.start .. piece.end];
		commitState.base = piece.start;
		doir.core.syntax.parser.free(syntax);
		fp.dynarray.DynamicArray!(doir.core.syntax.parser.Description) described;
		scope(exit) freeDescribed(described);
		if (!skimPiece(commitState, ahead, fp.dynarray.slice(surveyState.pieces), fp.dynarray.slice(wanted), pieceIndex, depth, syntax, &described)) return false;
		commitState.syntax = &syntax;
		commitState.described = described;
		commitState.describedSyntax = &syntax;
		// Described pieces may have their rebuilds deferred to the workers, which run them before the piece's syntax goes.
		commitState.deferring = deferBuilds && !described.isNull;
		scope(exit) { commitState.described = typeof(commitState.described).init; commitState.deferring = false; }
		fp.dynarray.free(commitState.owned);
		if (!assignErrors(commitState)) return false;
		auto records = fp.dynarray.slice(syntax.records);
		for (size_t record = 0; record < records.length; record = records[record].end, ++i)
			if (!commitRecord(commitState, block, record, matched[i], paths[i], keys[i], parentStart, oldBase, entries)) return false;
		assert(i == j, "a piece re-skimmed to another number of declarations than surveyed");
		if (commitState.deferring && !flushDeferred(commitState)) return false;
		fp.dynarray.free(commitState.owned);
	}
	assert(i == count, "a region that committed another number of entries than it surveyed");
	return finishBlock(commitState, block, old, fp.dynarray.slice(matched), entries) && setErrors(commitState, block, surveyState.errors);
}

// Makes `made` `file`'s text, which the store takes over even on refusal, keeping the old version in `c` to compare against.
// False on refusal.
private bool replaceText(ref Commit commitState, ecrs.registry.EntityId file, fp.rope.Rope made) {
	assert(ecrs.context.inTransaction(*commitState.store), "replacing a file's text outside the commit's transaction");
	commitState.hadText = ecrs.context.hasComponent!(doir.components.source.SourceText)(*commitState.store, file);
	if (commitState.hadText) commitState.oldText = ecrs.context.getForWriting!(doir.components.source.SourceText)(*commitState.store, file).text;
	commitState.path = doir.core.strings.text(*commitState.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*commitState.store, file).path);
	return ecrs.context.setComponent!(doir.components.source.SourceText)(*commitState.store, file, doir.components.source.SourceText(commitState.path, made));
}

// Replaces `file`'s text, ensures its root exists, and sets its root span; returns root or `invalidEntity` on refusal.
private ecrs.registry.EntityId prepareFile(ref Commit commitState, ecrs.registry.EntityId file, fp.rope.Rope made) {
	auto store = commitState.store;
	if (!replaceText(commitState, file, made)) return ecrs.registry.invalidEntity;
	immutable same = commitState.hadText && fp.rope.equal(commitState.oldText, commitState.fileText);
	if (!same && !doir.query.markChanged(*commitState.engine, file)) return ecrs.registry.invalidEntity;

	ecrs.registry.EntityId root = rootOf(*commitState.engine, file);
	if (root == ecrs.registry.invalidEntity) {
		root = ecrs.context.addEntity(*store);
		if (root == ecrs.registry.invalidEntity
			|| ecrs.context.addComponent!(doir.core.components.ast.Block)(*store, root) is null
			|| !ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*store, root, doir.core.components.source.LexicalPosition(doir.core.positions.root))
			|| !ecrs.context.setComponent!(doir.components.source.InFile)(*store, root, doir.components.source.InFile([file]))
			|| !ecrs.context.setComponent!(doir.components.source.FileRoot)(*store, file, doir.components.source.FileRoot([root]))
			|| !doir.query.markChanged(*commitState.engine, root))
			return ecrs.registry.invalidEntity;
	}
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, root, doir.core.components.source.SourceSpan(0, cast(uint) commitState.fileText.length))) return ecrs.registry.invalidEntity;
	assert(ecrs.context.getComponent!(doir.components.source.InFile)(*store, root).file == file, "a root of another file");
	return root;
}

// Everything a whole-file commit writes to the store, inside its transaction.
// False on refusal.
private bool applyFile(ref Commit commitState, ecrs.registry.EntityId file, fp.rope.Rope made) {
	immutable root = prepareFile(commitState, file, made);
	if (root == ecrs.registry.invalidEntity) return false;
	auto oldEntries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*commitState.store, root).related);
	Survey contents;
	scope(exit) free(contents);
	immutable surveyed = survey(commitState, 0, commitState.fileText.length, 0, true, 0, contents);
	if (surveyed.isNull) return false;
	assert(surveyed.get, "a file's end always ends its last piece");
	return commitRegion(commitState, root, oldEntries, contents, 0, fp.algorithms.hashBytes(cast(const(ubyte)[]) commitState.path), doir.core.positions.root, 0, 0, false);
}

// Writes one already-skimmed whole file into the store inside an open transaction; false on refusal.
private bool applyPreskimmed(ref Commit commitState, ecrs.registry.EntityId file, fp.rope.Rope made) {
	immutable root = prepareFile(commitState, file, made);
	if (root == ecrs.registry.invalidEntity || !assignErrors(commitState)) return false;
	auto oldEntries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*commitState.store, root).related);
	return storeErrors(commitState, rootOwner, root, 0)
		&& commitBlock(commitState, root, oldEntries, 0, fp.dynarray.size(commitState.syntax.records), fp.algorithms.hashBytes(cast(const(ubyte)[]) commitState.path), doir.core.positions.root, 0, 0, false);
}

// Everything a commit of the chain's last declaration writes, as `applyFile`: text `c.text` from `c.base`, later spans moved by `delta`.
// False on refusal.
private bool applyBlock(ref Commit commitState, ecrs.registry.EntityId file, fp.rope.Rope made, const(ecrs.registry.EntityId)[] chain, ptrdiff_t delta, bool changed) {
	auto store = commitState.store;
	assert(chain.length > 0, "committing a block at the end of no chain");
	if (!replaceText(commitState, file, made) || !assignErrors(commitState)) return false;
	if (changed && !doir.query.markChanged(*commitState.engine, file)) return false;
	immutable root = rootOf(*commitState.engine, file);
	assert(root != ecrs.registry.invalidEntity, "committing a block of a file never committed whole");
	immutable total = fp.rope.size(ecrs.context.getComponent!(doir.components.source.SourceText)(*store, file).text);
	if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, root, doir.core.components.source.SourceSpan(0, cast(uint) total))) return false;

	ecrs.registry.EntityId parent = root;
	uint oldLength;
	foreach (entity; chain) {
		auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, parent).related);
		assert(fp.algorithms.contains(entries, entity), "a chain entry missing from its parent's block (WF-Par)");
		size_t i = 0;
		while (entries[i] != entity) ++i;
		foreach (sibling; entries[i + 1 .. $]) {
			immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*store, sibling);
			if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, sibling, doir.core.components.source.SourceSpan(cast(uint) (span.offset + delta), span.length))) return false;
		}
		immutable own = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*store, entity);
		// The enclosing block's own errors after `e` move with the text, as its later declarations do.
		if (!shiftErrors(commitState, parent, own.offset + own.length, delta)) return false;
		oldLength = own.length;
		if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, entity, doir.core.components.source.SourceSpan(own.offset, cast(uint) (own.length + delta)))) return false;
		if (entity != chain[$ - 1]) parent = entity;
	}

	immutable entity = chain[$ - 1];
	immutable record = commitState.syntax.records[0];
	auto oldChildren = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, entity).related);
	// As `commitBlock` treats a matched declaration: a new hash is a change, and trivia moved before the block a rebuild alone.
	immutable hashChanged = ecrs.context.getComponent!(doir.components.source.SyntaxHash)(*store, entity).value != record.hash;
	if (hashChanged || !sameText(commitState, commitState.base, oldLength, record, commitState.syntax.tokens[record.blockOpen].start, false)) {
		if (!rebuild(commitState, 0, entity)) return false;
		if (record.name != doir.core.syntax.parser.unnamed) {
			immutable name = doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(commitState.syntax.tokens[record.name], commitState.text), *commitState.strings);
			if (name == doir.core.strings.refused || !ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, entity, doir.core.components.ast.Name(name))) return false;
		}
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, entity, doir.core.components.ast.Parent([parent]))) return false;
	}
	if (hashChanged) {
		if (!ecrs.context.setComponent!(doir.components.source.SyntaxHash)(*store, entity, doir.components.source.SyntaxHash(record.hash))) return false;
		if (!doir.query.markChanged(*commitState.engine, entity)) return false;
		if (auto all = ecrs.context.findComponent!(doir.components.source.ParsedParts)(*store, entity))
			foreach (part; fp.dynarray.slice(all.related))
				if (!doir.query.markChanged(*commitState.engine, part)) return false;
	}
	auto path = ecrs.context.findComponent!(doir.components.source.PathHash)(*store, entity);
	immutable at = ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(*store, entity).at;
	return storeErrors(commitState, 0, entity, commitState.base) && commitBlock(commitState, entity, oldChildren, 1, record.end, path is null ? record.hash : path.value, at, commitState.base, commitState.base, false);
}


private void freeCommitState(ref Commit commitState) {
	fp.dynarray.free(commitState.owned);
	foreach (ref declaration; fp.dynarray.slice(commitState.deferred)) {
		fp.dynarray.free(declaration.fresh);
		fp.dynarray.free(declaration.leftover);
	}
	fp.dynarray.free(commitState.deferred);
	fp.dynarray.free(commitState.removed);
}

private void notifyRemoved(ref Commit commitState) {
	if (commitState.engine.onEntityRemoved is null) return;
	foreach (entity; fp.dynarray.slice(commitState.removed)) commitState.engine.onEntityRemoved(*commitState.engine, entity);
}

private size_t transact(alias apply, Args...)(ref Commit commitState, ecrs.registry.EntityId file, Args arguments) {
	scope(exit) freeCommitState(commitState);
	assert(commitState.engine !is null, "a commit missing its engine, store or strings");
	assert(commitState.store is commitState.engine.store, "a commit missing its engine, store or strings");
	assert(commitState.strings !is null, "a commit missing its engine, store or strings");
	ecrs.context.beginTransaction(*commitState.store);
	if (!apply(commitState, file, arguments)) {
		ecrs.context.rollbackTransaction(*commitState.store);
		assert(validateInvariants(*commitState.engine, file), "rolled-back commit left a broken tree");
		return fp.pointer.allocationRefused;
	}
	ecrs.context.commitTransaction(*commitState.store);
	notifyRemoved(commitState);
	assert(validateInvariants(*commitState.engine, file), "commit wrote a broken tree (WF-Par)");
	return syntaxErrorCount(*commitState.engine, file);
}

/// One file and its new contents for `commitFiles`.
struct FileCommit {
	ecrs.registry.EntityId file; /// Target file entity.
	const(char)[] text; /// Source text to commit.
}

private struct FileSkim {
	ecrs.registry.EntityId file;
	const(char)[] text;
	doir.core.syntax.parser.Syntax syntax;
	bool preskimmed;
	bool ok;
}

private bool skimFile(ref doir.query.QueryEngine, ref FileSkim job) @trusted {
	if (job.text.length > chunkBytes) return job.ok = true;
	job.ok = doir.core.syntax.parser.skim(job.text, job.syntax, 0);
	job.preskimmed = job.ok;
	return job.ok;
}

// Applies one batch job inside an open store transaction, reusing `commitState.removed` across the batch; false on refusal.
private bool applyBatchJob(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ref FileSkim job, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) removed) {
	auto made = fp.rope.create(job.text);
	if (made.isNull) return false;
	Commit commitState;
	commitState.engine = &engine;
	commitState.store = engine.store;
	commitState.strings = &strings;
	commitState.fileText = job.text;
	commitState.removed = removed;
	removed = typeof(removed).init;
	scope(exit) {
		removed = commitState.removed;
		commitState.removed = typeof(commitState.removed).init;
		freeCommitState(commitState);
	}
	if (!job.preskimmed) return applyFile(commitState, job.file, made.get);
	commitState.syntax = &job.syntax;
	commitState.text = job.text;
	return applyPreskimmed(commitState, job.file, made.get);
}

/// Commits every file in `files` in one revision and one store transaction: skims the files in parallel on `engine.workers` (files larger than `chunkBytes` skim chunked), then matches and writes each file serially (`roadmap.md` Phase 7b).
/// Returns the total syntax errors across `files`, or `fp.pointer.allocationRefused` on allocation refusal, rolling the entire batch back.
///
/// Params:
///   engine = The query engine, with no query running and no transaction open.
///   strings = The interned string table.
///   files = Distinct source files and their new texts.
///
/// Returns: Total syntax error count across `files`, or `fp.pointer.allocationRefused` on refusal.
/// Examples:
/// ---
/// import doir.source;
/// static import doir.core.strings;
/// static import doir.query;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable first = addFile(engine, strings, "a.doir"), second = addFile(engine, strings, "b.doir");
/// immutable FileCommit[2] batch = [FileCommit(first, "a : T = 1\n"), FileCommit(second, "b : = 2\n")];
/// assert(commitFiles(engine, strings, batch[]) == 1);
/// ---
size_t commitFiles(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, const(FileCommit)[] files) @trusted {
	if (files.length == 0) return 0;
	foreach (i, ref item; files) {
		assert(ecrs.context.hasComponent!(doir.components.source.SourceFile)(*engine.store, item.file), "committing into an entity that is not a file");
		foreach (ref earlier; files[0 .. i]) assert(earlier.file != item.file, "committing the same file twice in one batch");
		if (item.text.length >= uint.max) return fp.pointer.allocationRefused;
	}
	fp.dynarray.DynamicArray!FileSkim jobs;
	scope(exit) {
		foreach (ref job; fp.dynarray.slice(jobs)) doir.core.syntax.parser.free(job.syntax);
		fp.dynarray.free(jobs);
	}
	foreach (ref item; files)
		if (!fp.dynarray.pushBack(jobs, FileSkim(item.file, item.text))) return fp.pointer.allocationRefused;
	cast(void) ecrs.schedules.parallel!skimFile(engine, engine.workers, fp.dynarray.slice(jobs));
	foreach (ref job; fp.dynarray.slice(jobs))
		if (!job.ok) return fp.pointer.allocationRefused;

	doir.query.beginRevision(engine);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) removed;
	scope(exit) fp.dynarray.free(removed);
	ecrs.context.beginTransaction(*engine.store);
	foreach (ref job; fp.dynarray.slice(jobs)) {
		if (applyBatchJob(engine, strings, job, removed)) continue;
		ecrs.context.rollbackTransaction(*engine.store);
		foreach (ref item; files) assert(validateInvariants(engine, item.file), "rolled-back batch commit left a broken tree");
		return fp.pointer.allocationRefused;
	}
	ecrs.context.commitTransaction(*engine.store);
	if (engine.onEntityRemoved !is null)
		foreach (entity; fp.dynarray.slice(removed)) engine.onEntityRemoved(engine, entity);
	size_t errors = 0;
	foreach (ref item; files) {
		assert(validateInvariants(engine, item.file), "batch commit wrote a broken tree (WF-Par)");
		errors += syntaxErrorCount(engine, item.file);
	}
	return errors;
}

/// Commits `text` as the new contents of `file`, one input commit in a revision of its own: lexes and parses it, matches its declarations against the previous commit's, builds the new and changed ones into the store, assigns order keys, writes the spans of what moved, and marks what changed.
/// A declaration whose text is unchanged, nested declarations included, is skipped with everything inside it.
/// Locations are derived from the spans only when asked for (`doir.engine.locations.locate`).
/// A failed declaration is skipped, so the rest of the file still commits, and its syntax error is kept on the block holding it (`SyntaxErrors`) until that block is parsed again; `reportSyntaxErrors` reports them.
/// No query may be running, and no store transaction may be open: the commit runs in one of its own.
///
/// Returns the number of syntax errors in the file, or `fp.pointer.allocationRefused` if allocation fails, having rolled the store back to the previous commit.
/// Only the revision count, order keys and interned strings it made are left behind, none of which a later commit or query observes.
///
/// Params:
///   engine = Input `engine`.
///   strings = Input `strings`.
///   file = Input `file`.
///   text = Input `text`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import fp.dynarray;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(commit(engine, strings, file, "a : T = 1\nb : = 2\nc : T = 3\n") == 1);
/// assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, rootOf(engine, file)).related) == 2);
/// ---
size_t commit(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId file, const(char)[] text) {
	assert(ecrs.context.hasComponent!(doir.components.source.SourceFile)(*engine.store, file), "committing into an entity that is not a file");
	if (text.length >= uint.max) return fp.pointer.allocationRefused;
	doir.query.beginRevision(engine);
	// The commit reads `text` while it runs; the store keeps a copy, and the transaction keeps the old one alive until it ends.
	auto made = fp.rope.create(text);
	if (made.isNull) return fp.pointer.allocationRefused;

	Commit commitState;
	commitState.engine = &engine;
	commitState.store = engine.store;
	commitState.strings = &strings;
	commitState.fileText = text;
	return transact!applyFile(commitState, file, made.get);
}

// The block-valued declarations whose braces may enclose bytes `start` to `end` of the committed text, outermost first, and where each starts.
// False on refusal.
private bool enclosing(ref ecrs.context.Context store, ecrs.registry.EntityId root, size_t start, size_t end, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) chain, ref fp.dynarray.DynamicArray!size_t starts) {
	assert(root != ecrs.registry.invalidEntity, "enclosing a range of no file, or one that ends before it starts");
	assert(start <= end, "enclosing a range of no file, or one that ends before it starts");
	ecrs.registry.EntityId parent = root;
	size_t base = 0;
	for (;;) {
		assert(fp.dynarray.size(chain) <= doir.core.limits.maxNesting, "a chain of blocks deeper than maxNesting (IL-Nest)");
		auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parent).related);
		immutable after = fp.algorithms.lowerBound!((entry, key) => base + ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, entry).offset <= key)(entries, start);
		if (after == 0) return true;
		immutable entity = entries[after - 1];
		immutable span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(store, entity);
		immutable at = base + span.offset;
		// Strictly inside, so the declaration still starts where it did and keeps its closing brace.
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity) || at >= start || end >= at + span.length) return true;
		if (!fp.dynarray.pushBack(chain, entity) || !fp.dynarray.pushBack(starts, at)) return false;
		assert(fp.dynarray.size(chain) == fp.dynarray.size(starts), "a chain and its starts that disagree in length");
		parent = entity;
		base = at;
	}
}

// Whether `syntax`, skimmed from `source`, is still all of `e`: one declaration with a block and no outside error.
// False on refusal.
private bool reparsesInPlace(ref Commit commitState, ecrs.registry.EntityId entity, const(char)[] source) {
	assert(entity != ecrs.registry.invalidEntity, "reparsing in place what has no block");
	assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(*commitState.store, entity), "reparsing in place what has no block");
	auto records = fp.dynarray.slice(commitState.syntax.records);
	if (records.length == 0) return false;
	immutable record = records[0];
	if (record.end != records.length || record.spanStart != 0 || record.spanEnd != source.length || record.blockOpen == doir.core.syntax.parser.noBlock) return false;
	foreach (error; fp.dynarray.slice(commitState.syntax.errors))
		if (error.token <= record.blockOpen || error.token > record.blockClose) return false;
	if (record.hash == ecrs.context.getComponent!(doir.components.source.SyntaxHash)(*commitState.store, entity).value) return true;
	if (record.name == doir.core.syntax.parser.unnamed || !ecrs.context.hasComponent!(doir.components.source.PathHash)(*commitState.store, entity)) return false;
	immutable name = doir.core.syntax.parser.internSpelling(doir.core.syntax.lexer.text(commitState.syntax.tokens[record.name], source), *commitState.strings);
	return name != doir.core.strings.refused && name == ecrs.context.getComponent!(doir.core.components.ast.Name)(*commitState.store, entity).value;
}

/// Commits one edit to `file`, which must have been committed: bytes `start` to `end` of its text replaced by `replacement`.
/// It writes what `commit` of the edited text would, but reparses only the innermost declaration whose braces enclose the edit and still parse as its block, with its hash unchanged, retrying outwards and falling back to a whole-file commit when none does, as when the edit crosses or unbalances a block.
/// An edit inside a block therefore costs in proportion to that block, not the file.
/// The syntax errors of every block it reparses replace that block's, and those elsewhere stay as they were.
///
/// Returns the number of syntax errors in the file, or `fp.pointer.allocationRefused` if allocation fails, having rolled the store back to the previous commit, as `commit` does.
///
/// Params:
///   engine = Input `engine`.
///   strings = Input `strings`.
///   file = Input `file`.
///   start = Input `start`.
///   end = Input `end`.
///   replacement = Input `replacement`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import doir.core.strings;
/// static import doir.query;
/// static import fp.rope;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(commit(engine, strings, file, "ns : namespace = {\n\tx : T = 1\n}\n") == 0);
/// assert(commitEdit(engine, strings, file, 28, 29, "2") == 0);
/// assert(fp.rope.equalAt(textOf(engine, file), 20, "x : T = 2"));
/// ---
size_t commitEdit(ref doir.query.QueryEngine engine, ref doir.core.strings.Strings strings, ecrs.registry.EntityId file, size_t start, size_t end, const(char)[] replacement) {
	auto store = engine.store;
	auto source = ecrs.context.findForWriting!(doir.components.source.SourceText)(*store, file);
	assert(source !is null, "the file has no text, or the range is outside it");
	assert(start <= end, "the file has no text, or the range is outside it");
	assert(end <= fp.rope.size(source.text), "the file has no text, or the range is outside it");
	doir.query.beginRevision(engine);
	auto made = fp.rope.edit(source.text, start, end, replacement);
	if (made.isNull) return fp.pointer.allocationRefused;
	auto text = made.get;
	made.nullify();
	bool handed = false;
	scope(exit) if (!handed) fp.rope.free(text);
	if (fp.rope.size(text) >= uint.max) return fp.pointer.allocationRefused;
	immutable delta = cast(ptrdiff_t) replacement.length - cast(ptrdiff_t) (end - start);
	immutable changed = end - start != replacement.length || !fp.rope.equalAt(source.text, start, replacement);

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) chain;
	fp.dynarray.DynamicArray!size_t starts;
	fp.dynarray.DynamicArray!char flat;
	scope(exit) { fp.dynarray.free(chain); fp.dynarray.free(starts); fp.dynarray.free(flat); }
	if (!enclosing(*store, rootOf(engine, file), start, end, chain, starts)) return fp.pointer.allocationRefused;
	foreach (k; 1 .. fp.dynarray.size(starts)) assert(starts[k - 1] < starts[k], "an enclosing declaration that starts no later than its parent");
	// Raw strings can close past any block, so edits touching `"""` re-lex the whole file.
	bool rawEdited = false;
	foreach (edited; 0 .. 2) {
		const around = edited ? text : source.text;
		immutable last = edited ? start + replacement.length : end;
		immutable from = start < 2 ? 0 : start - 2, to = last + 2 > fp.rope.size(around) ? fp.rope.size(around) : last + 2;
		if (fp.dynarray.growToSize(flat, to - from + 1) is null) return fp.pointer.allocationRefused;
		fp.rope.copy(around, from, to, flat[0 .. to - from]);
		rawEdited = rawEdited || fp.string.contains(flat[0 .. to - from], `"""`);
	}

	doir.core.syntax.parser.Syntax syntax;
	scope(exit) doir.core.syntax.parser.free(syntax);
	Commit commitState;
	commitState.engine = &engine;
	commitState.store = store;
	commitState.strings = &strings;
	commitState.syntax = &syntax;
	for (size_t depth = rawEdited ? 0 : fp.dynarray.size(chain); depth > 0; --depth) {
		immutable entity = chain[depth - 1];
		immutable length = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(*store, entity).length + delta;
		if (fp.dynarray.growToSize(flat, length) is null) return fp.pointer.allocationRefused;
		fp.rope.copy(text, starts[depth - 1], starts[depth - 1] + length, flat[0 .. length]);
		if (fp.string.contains(flat[0 .. length], `"""`)) break;
		doir.core.syntax.parser.free(syntax);
		if (!doir.core.syntax.parser.skim(flat[0 .. length], syntax, cast(uint) (depth - 1))) return fp.pointer.allocationRefused;
		if (!reparsesInPlace(commitState, entity, flat[0 .. length])) continue;
		version(unittest) ++blockCommits;
		commitState.text = flat[0 .. length];
		commitState.base = starts[depth - 1];
		handed = true;
		return transact!applyBlock(commitState, file, text, fp.dynarray.slice(chain)[0 .. depth], delta, changed);
	}

	immutable length = fp.rope.size(text);
	if (fp.dynarray.growToSize(flat, length ? length : 1) is null) return fp.pointer.allocationRefused;
	fp.rope.copy(text, 0, length, flat[0 .. length]);
	commitState.fileText = flat[0 .. length];
	handed = true;
	return transact!applyFile(commitState, file, text);
}

/// An input commit of `text` as `file`'s new contents, as a schedule over the engine, from `committing(strings, file, text)`: it commits as `commit` does, then reports the file's syntax errors to `engine.diagnostics`, if set, so an edit's commit is a step of an `ecrs.schedules` schedule before the checks that read it.
/// `strings` and `text` must outlive it.
/// It returns false if allocation fails, as `commit` and `reportSyntaxErrors` report it.
///
/// Examples:
/// ---
/// import doir.source;
/// static import doir.core.strings;
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// Committing edit = committing(strings, 1, "a : T = 1\n");
/// auto copy = edit;
/// ---
struct Committing {
	doir.core.strings.Strings* strings; /// Interned string table for the commit.
	const(char)[] text; /// Source text to commit.
	ecrs.registry.EntityId file; /// Target file entity.

	@nogc nothrow:
	/// Commits the text and reports its syntax errors.
	///
	/// Params:
	///   engine = Input `engine`.
	///
	/// Returns: Result of the operation.
	///
	/// Examples:
	/// ---
	/// import doir.source;
	/// static import fp.dynarray;
	/// static import ecrs.context;
	/// static import diagnose;
	/// static import doir.query;
	/// static import doir.core.strings;
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = doir.query.create(store);
	/// scope(exit) doir.query.free(engine);
	/// doir.core.strings.Strings strings;
	/// scope(exit) doir.core.strings.free(strings);
	/// diagnose.Manager manager;
	/// scope(exit) diagnose.free(manager);
	/// engine.diagnostics = &manager;
	/// immutable file = addFile(engine, strings, "a.doir");
	/// assert(committing(strings, file, "a : T = 1\nb : = 2\n")(engine));
	/// assert(fp.dynarray.size(manager.diagnostics) == 1);
	/// ---
	bool opCall(ref doir.query.QueryEngine engine) {
		assert(strings !is null, "committing with no strings or into no file");
		assert(file != ecrs.registry.invalidEntity, "committing with no strings or into no file");
		if (commit(engine, *strings, file, text) == fp.pointer.allocationRefused) return false;
		return engine.diagnostics is null || reportSyntaxErrors(engine, file, *engine.diagnostics);
	}
}

/// Ditto
///
/// Params:
///   strings = Input `strings`.
///   file = Input `file`.
///   text = Input `text`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// import doir.source;
/// static import ecrs.context;
/// static import ecrs.schedules;
/// static import doir.query;
/// static import doir.core.strings;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable file = addFile(engine, strings, "a.doir");
/// assert(ecrs.schedules.sequential(engine, committing(strings, file, "a : T = 1\n"), committing(strings, file, "a : T = 2\n")));
/// ---
Committing committing(ref doir.core.strings.Strings strings, ecrs.registry.EntityId file, const(char)[] text) @trusted {
	return Committing(&strings, text, file);
}

