/// Package-internal binary codec, component staging, `StringId`/`Position`/`Unique` remapping, and external symbolic reference resolution for `.bin.doir` modules (`doir.core.modules`).
module doir.core.modules_codec;

static import bc.spinlock;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.logs;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- binary buffer helpers ---------------------------------------------------

// wrapper: typed POD writer over raw byte concatenation for binary container serialization
/// Appends raw POD value `value` in native byte order into `buffer`.
package(doir.core) bool writePod(T)(ref fp.dynarray.DynamicArray!ubyte buffer, T value) @trusted {
	return fp.dynarray.concatenate(buffer, (cast(const(ubyte)*) &value)[0 .. T.sizeof]);
}

/// Reads a POD value of type `T` from `cursor` and advances `cursor`, returning null if truncated.
package(doir.core) std.typecons.Nullable!T readPod(T)(ref const(ubyte)[] cursor) @trusted {
	if (cursor.length < T.sizeof) return typeof(return).init;
	T value = void;
	fp.lifecycle.copy((cast(ubyte*) &value)[0 .. T.sizeof], cursor[0 .. T.sizeof]);
	cursor = cursor[T.sizeof .. $];
	return typeof(return)(value);
}

/// Result of reading a length-prefixed byte slice from a binary cursor.
package(doir.core) struct BytesView {
	bool ok = false; /// True if the length prefix and payload were within bounds.
	const(ubyte)[] data; /// Borrowed view into the input buffer.
}

/// Result of reading a length-prefixed UTF-8 text slice from a binary cursor.
package(doir.core) struct TextView {
	bool ok = false; /// True if the length prefix and UTF-8 bytes were within bounds.
	const(char)[] text; /// Borrowed view into the input buffer.
}

/// Appends a `uint`-length-prefixed byte slice into `buffer`.
package(doir.core) bool writeBytes(ref fp.dynarray.DynamicArray!ubyte buffer, const(ubyte)[] data) {
	if (data.length > uint.max) return false;
	return writePod!uint(buffer, cast(uint) data.length) && (data.length == 0 || fp.dynarray.concatenate(buffer, data));
}

// wrapper: UTF-8 slice cast over `writeBytes` for length-prefixed binary text encoding
/// Appends a `uint`-length-prefixed UTF-8 string into `buffer`.
package(doir.core) bool writeText(ref fp.dynarray.DynamicArray!ubyte buffer, const(char)[] text) @trusted {
	return writeBytes(buffer, cast(const(ubyte)[]) text);
}

/// Reads a `uint`-length-prefixed byte slice view from `cursor`.
package(doir.core) BytesView readBytesView(ref const(ubyte)[] cursor) {
	immutable length = readPod!uint(cursor);
	if (length.isNull || cursor.length < length.get) return BytesView.init;
	const data = cursor[0 .. length.get];
	cursor = cursor[length.get .. $];
	return BytesView(true, data);
}

/// Reads a `uint`-length-prefixed UTF-8 slice view from `cursor`.
package(doir.core) TextView readTextView(ref const(ubyte)[] cursor) @trusted {
	const raw = readBytesView(cursor);
	if (!raw.ok) return TextView.init;
	return TextView(true, cast(const(char)[]) raw.data);
}

/// Computes a deterministic 64-bit hash over `data`.
package(doir.core) ulong hashSlice(const(ubyte)[] data) {
	ulong hash = fp.algorithms.chainStart;
	foreach (byteValue; data) hash = fp.algorithms.combine(hash, byteValue);
	return fp.algorithms.combine(hash, data.length);
}


// --- local string, position, and unique tables -------------------------------

private struct KeyValue(KeyType, ValueType) {
	KeyType key;
	ValueType value;
}

private struct ByKey(KeyType, ValueType) {
	alias Slot = KeyValue!(KeyType, ValueType);
	alias Key = KeyType;

	@nogc nothrow:
	ref const(KeyType) keyOf(return ref const Slot slot) const { return slot.key; }
	size_t hash(ref const KeyType key) const { return cast(size_t) (cast(ulong) key * 0x9e37_79b9_7f4a_7c15UL); }
	bool equal(ref const KeyType first, ref const KeyType second) const { return first == second; }
}

/// Collects dense local string, position, and distinct-type-unique indices for canonical serialization.
package(doir.core) struct LocalTables {
	const(doir.core.strings.Strings)* hostStrings = null;
	const(doir.core.positions.Positions)* hostPositions = null;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) stringIds; /// Local index -> host StringId.
	fp.dynarray.DynamicArray!(doir.core.positions.Position) positionIds; /// Local index -> host Position (non-root, non-end).
	fp.dynarray.DynamicArray!size_t freshUniques; /// Local unique offset -> host fresh unique (>= firstFresh).
	fp.hashtable.HashTable!(KeyValue!(uint, uint)) stringIndex; /// Host StringId -> local index.
	fp.hashtable.HashTable!(KeyValue!(uint, uint)) positionIndex; /// Host Position -> local index + 1.
	fp.hashtable.HashTable!(KeyValue!(size_t, size_t)) uniqueIndex; /// Host unique -> local unique.
	bool failed = false;
}

/// Releases arrays owned by `tables`.
package(doir.core) void free(ref LocalTables tables) {
	fp.dynarray.free(tables.stringIds);
	fp.dynarray.free(tables.positionIds);
	fp.dynarray.free(tables.freshUniques);
	fp.hashtable.free(tables.stringIndex);
	fp.hashtable.free(tables.positionIndex);
	fp.hashtable.free(tables.uniqueIndex);
}

/// Maps a host `StringId` to a dense local `StringId` (preserving `unnamed`).
package(doir.core) doir.core.strings.StringId mapString(ref LocalTables tables, doir.core.strings.StringId hostId) {
	if (hostId == doir.core.strings.unnamed || hostId == doir.core.strings.refused) return hostId;
	if (!tables.stringIndex.isNull) {
		if (const found = fp.hashtable.find(ByKey!(uint, uint)(), tables.stringIndex, hostId.value))
			return doir.core.strings.StringId(found.value);
	} else {
		tables.stringIndex = fp.hashtable.create!(KeyValue!(uint, uint))();
		if (tables.stringIndex.isNull) {
			tables.failed = true;
			return doir.core.strings.unnamed;
		}
	}
	immutable nextIndex = fp.dynarray.size(tables.stringIds);
	if (nextIndex >= uint.max - 2
		|| !fp.dynarray.pushBack(tables.stringIds, hostId)
		|| fp.hashtable.insert(ByKey!(uint, uint)(), tables.stringIndex, KeyValue!(uint, uint)(hostId.value, cast(uint) nextIndex)) is null) {
		tables.failed = true;
		return doir.core.strings.unnamed;
	}
	return doir.core.strings.StringId(cast(uint) nextIndex);
}

/// Maps a host `Position` to a dense local `Position` (preserving `root` and `end`).
package(doir.core) doir.core.positions.Position mapPosition(ref LocalTables tables, doir.core.positions.Position hostPos) {
	if (hostPos == doir.core.positions.root || hostPos == doir.core.positions.end || hostPos == doir.core.positions.refused)
		return hostPos;
	if (!tables.positionIndex.isNull) {
		if (const found = fp.hashtable.find(ByKey!(uint, uint)(), tables.positionIndex, hostPos.value))
			return doir.core.positions.Position(found.value);
	} else {
		tables.positionIndex = fp.hashtable.create!(KeyValue!(uint, uint))();
		if (tables.positionIndex.isNull) {
			tables.failed = true;
			return doir.core.positions.end;
		}
	}
	immutable nextIndex = fp.dynarray.size(tables.positionIds);
	immutable mappedValue = cast(uint) (nextIndex + 1);
	if (nextIndex >= uint.max - 3
		|| !fp.dynarray.pushBack(tables.positionIds, hostPos)
		|| fp.hashtable.insert(ByKey!(uint, uint)(), tables.positionIndex, KeyValue!(uint, uint)(hostPos.value, mappedValue)) is null) {
		tables.failed = true;
		return doir.core.positions.end;
	}
	return doir.core.positions.Position(mappedValue);
}

/// Canonicalizes a `TypeDefinition.unique` value: reserved values stay unchanged, fresh discriminators map densely from `firstFresh`.
package(doir.core) size_t mapUnique(ref LocalTables tables, size_t hostUnique) {
	if (hostUnique < doir.core.components.ast.ReservedUnique.firstFresh) return hostUnique;
	if (!tables.uniqueIndex.isNull) {
		if (const found = fp.hashtable.find(ByKey!(size_t, size_t)(), tables.uniqueIndex, hostUnique))
			return found.value;
	} else {
		tables.uniqueIndex = fp.hashtable.create!(KeyValue!(size_t, size_t))();
		if (tables.uniqueIndex.isNull) {
			tables.failed = true;
			return hostUnique;
		}
	}
	immutable nextIndex = fp.dynarray.size(tables.freshUniques);
	immutable mappedUnique = doir.core.components.ast.ReservedUnique.firstFresh + nextIndex;
	if (!fp.dynarray.pushBack(tables.freshUniques, hostUnique)
		|| fp.hashtable.insert(ByKey!(size_t, size_t)(), tables.uniqueIndex, KeyValue!(size_t, size_t)(hostUnique, mappedUnique)) is null) {
		tables.failed = true;
		return hostUnique;
	}
	return mappedUnique;
}

/// Encodes `tables`'s string table and position table into `out_`.
package(doir.core) bool encodeTables(ref const LocalTables tables, ref fp.dynarray.DynamicArray!ubyte out_) {
	auto strings = fp.dynarray.slice(tables.stringIds);
	if (strings.length > uint.max || !writePod!uint(out_, cast(uint) strings.length)) return false;
	foreach (id; strings) {
		const spelled = tables.hostStrings is null ? "" : doir.core.strings.text(*tables.hostStrings, id);
		if (!writeText(out_, spelled)) return false;
	}
	auto positions = fp.dynarray.slice(tables.positionIds);
	if (positions.length > uint.max || !writePod!uint(out_, cast(uint) positions.length)) return false;
	foreach (pos; positions) {
		const digits = tables.hostPositions is null ? null : doir.core.positions.digits(*tables.hostPositions, pos);
		if (digits.length > uint.max || !writePod!uint(out_, cast(uint) digits.length)) return false;
		foreach (digit; digits)
			if (!writePod!ulong(out_, digit)) return false;
	}
	return true;
}

/// Decodes string and position tables from `cursor`, interning directly into the host evaluation's `Strings` and `Positions`.
package(doir.core) bool decodeTables(ref const(ubyte)[] cursor, ref doir.core.strings.Strings hostStrings, ref doir.core.positions.Positions hostPositions, ref fp.dynarray.DynamicArray!(doir.core.strings.StringId) stringMap, ref fp.dynarray.DynamicArray!(doir.core.positions.Position) posMap) {
	immutable stringCount = readPod!uint(cursor);
	if (stringCount.isNull) return false;
	if (stringCount.get > 0 && !fp.dynarray.reserve(stringMap, stringCount.get)) return false;
	foreach (_; 0 .. stringCount.get) {
		const text = readTextView(cursor);
		if (!text.ok) return false;
		immutable interned = doir.core.strings.intern(hostStrings, text.text);
		if (interned == doir.core.strings.refused || !fp.dynarray.pushBack(stringMap, interned)) return false;
	}
	immutable positionCount = readPod!uint(cursor);
	if (positionCount.isNull) return false;
	if (positionCount.get > 0 && !fp.dynarray.reserve(posMap, positionCount.get)) return false;
	fp.dynarray.DynamicArray!ulong digits;
	scope(exit) fp.dynarray.free(digits);
	foreach (_; 0 .. positionCount.get) {
		immutable digitCount = readPod!uint(cursor);
		if (digitCount.isNull || digitCount.get > cursor.length / ulong.sizeof) return false;
		fp.dynarray.clear(digits);
		if (digitCount.get > 0 && fp.dynarray.growToSize(digits, digitCount.get) is null) return false;
		foreach (index; 0 .. digitCount.get) {
			immutable digit = readPod!ulong(cursor);
			if (digit.isNull) return false;
			digits[index] = digit.get;
		}
		immutable interned = doir.core.positions.internDigits(hostPositions, fp.dynarray.slice(digits));
		if (interned == doir.core.positions.refused || !fp.dynarray.pushBack(posMap, interned)) return false;
	}
	return true;
}


// --- external symbolic references --------------------------------------------

/// How an external entity referenced by a `.bin.doir` subgraph is identified symbolically.
package(doir.core) enum ExternalRefKind : ubyte {
	builtinPath = 0, /// Path under the host's builtin level (`compiler.doir`).
	stdPath = 1, /// Path under the host's `std` level (`standard.doir`).
	machinePath = 2, /// Path under the host's `machine` namespace / level.
	peerPath = 3, /// Path inside direct dependency `depIndex` from `ModuleHeader.dependencies`.
	constructedPointer = 4, /// Unnamed constructed pointer or array type built from `(pointeeRef, length, unique, flags)`.
}

/// Encoded symbolic reference to an entity outside the serialized module.
package(doir.core) struct ExternalRef {
	ExternalRefKind kind = ExternalRefKind.stdPath;
	doir.core.components.types.PointerKind pointerKind = doir.core.components.types.PointerKind.pointer; /// Kind for `constructedPointer`.
	uint depIndex = 0; /// Dependency index for `peerPath`, or pointee external ref index for `constructedPointer`.
	ulong length = 0; /// Element or lane count for `constructedPointer` (0 for pointer / function pointer).
	ulong unique = 0; /// `TypeDefinition.unique` for `constructedPointer`.
	ulong flags = 0; /// 64-bit flags on `constructedPointer`.
	fp.string.String path; /// Canonical dotted path (supporting `@type`, `@param:N`, `@through` steps).
}

/// Frees owned path strings in `refs`.
package(doir.core) void freeExternalRefs(ref fp.dynarray.DynamicArray!ExternalRef refs) {
	foreach (ref item; fp.dynarray.slice(refs)) fp.string.free(item.path);
	fp.dynarray.free(refs);
}

/// Encodes an array of `ExternalRef` records into `out_`.
package(doir.core) bool encodeExternalRefs(const(ExternalRef)[] refs, ref fp.dynarray.DynamicArray!ubyte out_) {
	if (refs.length > uint.max || !writePod!uint(out_, cast(uint) refs.length)) return false;
	foreach (ref item; refs) {
		if (!writePod!ubyte(out_, cast(ubyte) item.kind)
			|| !writePod!ubyte(out_, cast(ubyte) item.pointerKind)
			|| !writePod!uint(out_, item.depIndex)
			|| !writePod!ulong(out_, item.length)
			|| !writePod!ulong(out_, item.unique)
			|| !writePod!ulong(out_, item.flags)
			|| !writeText(out_, fp.string.slice(item.path)))
			return false;
	}
	return true;
}

/// Decodes an array of `ExternalRef` records from `cursor`.
package(doir.core) bool decodeExternalRefs(ref const(ubyte)[] cursor, ref fp.dynarray.DynamicArray!ExternalRef outRefs) {
	immutable count = readPod!uint(cursor);
	if (count.isNull) return false;
	if (count.get > 0 && !fp.dynarray.reserve(outRefs, count.get)) return false;
	foreach (_; 0 .. count.get) {
		immutable rawKind = readPod!ubyte(cursor);
		immutable rawPointerKind = readPod!ubyte(cursor);
		immutable depIndex = readPod!uint(cursor);
		immutable length = readPod!ulong(cursor);
		immutable unique = readPod!ulong(cursor);
		immutable flags = readPod!ulong(cursor);
		const text = readTextView(cursor);
		if (rawKind.isNull || rawKind.get > ExternalRefKind.max
			|| rawPointerKind.isNull || rawPointerKind.get > doir.core.components.types.PointerKind.max
			|| depIndex.isNull || length.isNull || unique.isNull || flags.isNull || !text.ok)
			return false;
		ExternalRef item = ExternalRef(cast(ExternalRefKind) rawKind.get, cast(doir.core.components.types.PointerKind) rawPointerKind.get, depIndex.get, length.get, unique.get, flags.get);
		if (text.text.length > 0) {
			const cloned = fp.string.clone(text.text);
			if (cloned.isNull) return false;
			item.path = cast(fp.string.String) cloned.get;
		}
		if (!fp.dynarray.pushBack(outRefs, item)) return false;
	}
	return true;
}

/// Dependency root entry passed when classifying external entities during serialization.
package(doir.core) struct DepRoot {
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity;
	uint depIndex = 0;
}

// bounded: `doir.core.limits.maxNesting`, constructed pointer/array nesting depth
/// Classifies external host entity `entity` into `outRefs` (adding any prerequisite pointee refs first) and returns its index in `outRefs`, or `fp.pointer.notFound` on failure.
package(doir.core) size_t classifyExternal(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId entity,
	const(DepRoot)[] depRoots,
	ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) encodedEntities,
	ref fp.dynarray.DynamicArray!ExternalRef outRefs,
	size_t depth = 0,
) {
	if (depth > doir.core.limits.maxNesting) return fp.pointer.notFound;
	foreach (index, existing; fp.dynarray.slice(encodedEntities))
		if (existing == entity) return index;

	auto store = evaluation.store;
	ExternalRef refItem;
	if (buildSymbolicRef(evaluation, entity, depRoots, refItem)) {
		immutable index = fp.dynarray.size(outRefs);
		if (!fp.dynarray.pushBack(encodedEntities, entity)) {
			fp.string.free(refItem.path);
			return fp.pointer.notFound;
		}
		if (!fp.dynarray.pushBack(outRefs, refItem)) {
			cast(void) fp.dynarray.removeLast(encodedEntities, 1);
			return fp.pointer.notFound;
		}
		return index;
	}
	// Fallback: unnamed constructed pointer, array, function-pointer, or vector type.
	if (const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, entity)) {
		immutable pointeeIdx = classifyExternal(evaluation, pointer.pointee, depRoots, encodedEntities, outRefs, depth + 1);
		if (pointeeIdx == fp.pointer.notFound) return fp.pointer.notFound;
		const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, entity);
		refItem.kind = ExternalRefKind.constructedPointer;
		refItem.pointerKind = pointer.kind;
		refItem.depIndex = cast(uint) pointeeIdx;
		refItem.length = pointer.elementCount;
		refItem.unique = def is null ? 0 : def.unique;
		refItem.flags = doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end);
		immutable index = fp.dynarray.size(outRefs);
		if (!fp.dynarray.pushBack(encodedEntities, entity)) return fp.pointer.notFound;
		if (!fp.dynarray.pushBack(outRefs, refItem)) {
			cast(void) fp.dynarray.removeLast(encodedEntities, 1);
			return fp.pointer.notFound;
		}
		return index;
	}
	return fp.pointer.notFound;
}

/// Resolves a decoded `ExternalRef` list against `evaluation`'s levels and `depRoots` (one root per `ModuleHeader.dependencies` entry).
package(doir.core) bool resolveExternalRefs(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const(ExternalRef)[] refs,
	const(ecrs.registry.EntityId)[] depRoots,
	ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) outBindings,
) {
	if (refs.length > 0 && !fp.dynarray.reserve(outBindings, refs.length)) {
		evaluation.refused = true;
		return false;
	}
	foreach (ref item; refs) {
		immutable resolved = resolveOneExternalRef(evaluation, site, item, depRoots, fp.dynarray.slice(outBindings));
		if (resolved == ecrs.registry.invalidEntity) return false;
		if (!fp.dynarray.pushBack(outBindings, resolved)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private ecrs.registry.EntityId resolveOneExternalRef(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ref const ExternalRef item,
	const(ecrs.registry.EntityId)[] depRoots,
	const(ecrs.registry.EntityId)[] alreadyResolved,
) {
	final switch (item.kind) {
		case ExternalRefKind.builtinPath:
			auto levels = fp.dynarray.slice(evaluation.levels);
			if (levels.length == 0) return ecrs.registry.invalidEntity;
			return resolvePathFromRoot(evaluation, levels[$ - 1], fp.string.slice(item.path));
		case ExternalRefKind.stdPath:
			return resolvePathAcrossLevels(evaluation, fp.string.slice(item.path), true);
		case ExternalRefKind.machinePath:
			return resolvePathAcrossLevels(evaluation, fp.string.slice(item.path), false);
		case ExternalRefKind.peerPath:
			if (item.depIndex >= depRoots.length || depRoots[item.depIndex] == ecrs.registry.invalidEntity)
				return ecrs.registry.invalidEntity;
			return resolvePathFromRoot(evaluation, depRoots[item.depIndex], fp.string.slice(item.path));
		case ExternalRefKind.constructedPointer:
			if (item.depIndex >= alreadyResolved.length) return ecrs.registry.invalidEntity;
			immutable pointee = alreadyResolved[item.depIndex];
			return reconstructPointer(evaluation, site, pointee, item.pointerKind, item.length, cast(size_t) item.unique, item.flags);
	}
}

private ecrs.registry.EntityId reconstructPointer(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId pointee, doir.core.components.types.PointerKind pointerKind, ulong length, size_t unique, ulong flags) {
	enum ulong pointerBits = size_t.sizeof * 8;
	doir.core.types.Layout layout = doir.core.types.Layout(pointerBits, pointerBits);
	if (pointerKind == doir.core.components.types.PointerKind.array) {
		auto element = doir.core.types.layoutOf(evaluation, pointee);
		if (element.isNull) return ecrs.registry.invalidEntity;
		immutable elementStride = doir.core.types.stride(element.get);
		layout = doir.core.types.Layout(length * elementStride, doir.core.types.storedAlignment(element.get));
	} else if (pointerKind == doir.core.components.types.PointerKind.vector) {
		auto element = doir.core.types.layoutOf(evaluation, pointee);
		if (element.isNull) return ecrs.registry.invalidEntity;
		layout = doir.core.types.vectorLayout(element.get, length);
	}
	immutable owner = site != ecrs.registry.invalidEntity ? site : pointee;
	immutable built = doir.core.types.constructed(evaluation, owner, owner, pointee, length, unique, layout, pointerKind);
	if (built != ecrs.registry.invalidEntity && flags != 0) {
		if (!ecrs.context.hasComponent!(doir.core.components.effects.FrozenFlags)(*evaluation.store, built))
			cast(void) ecrs.context.setComponent!(doir.core.components.effects.FrozenFlags)(*evaluation.store, built, doir.core.components.effects.FrozenFlags(flags));
	}
	return built;
}

private bool buildSymbolicRef(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(DepRoot)[] depRoots, ref ExternalRef outRef) {
	auto store = evaluation.store;
	bool addThrough = false;
	ecrs.registry.EntityId cursor = entity;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*store, cursor)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Name)(*store, cursor)) {
		if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, cursor)) {
			if (made.declaration != ecrs.registry.invalidEntity && doir.core.types.through(*store, made.declaration) == cursor) {
				cursor = made.declaration;
				addThrough = true;
			}
		}
	}
	fp.dynarray.DynamicArray!(fp.string.String) segments;
	scope(exit) {
		foreach (ref seg; fp.dynarray.slice(segments)) fp.string.free(seg);
		fp.dynarray.free(segments);
	}
	ecrs.registry.EntityId root = cursor;
	foreach (climb; 0 .. doir.core.limits.maxNesting * 3 + 4) {
		if (isKnownRoot(evaluation, root, depRoots)) break;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, root);
		if (parent is null) break;
		fp.string.String step;
		if (!formatParentStep(evaluation, parent.parent, root, step)) return false;
		if (!fp.dynarray.pushBack(segments, step)) return false;
		root = parent.parent;
	}
	if (!classifyRoot(evaluation, root, depRoots, outRef.kind, outRef.depIndex)) return false;
	fp.string.String fullPath;
	auto segSlice = fp.dynarray.slice(segments);
	foreach_reverse (index, ref seg; segSlice) {
		if ((index + 1 < segSlice.length && !fp.string.append(fullPath, '.'))
			|| !fp.string.concatenate(fullPath, fp.string.slice(seg))) {
			fp.string.free(fullPath);
			return false;
		}
	}
	if (addThrough && !fp.string.concatenate(fullPath, fp.string.size(fullPath) > 0 ? ".@through" : "@through")) {
		fp.string.free(fullPath);
		return false;
	}
	outRef.path = fullPath;
	return true;
}

private bool formatParentStep(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, ecrs.registry.EntityId child, ref fp.string.String outStep) {
	auto store = evaluation.store;
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parent))
		if (typeOf.type == child) {
			const cloned = fp.string.clone("@type");
			if (cloned.isNull) return false;
			outStep = cast(fp.string.String) cloned.get;
			return true;
		}
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, parent)) {
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, parent)
			&& !ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, parent)) {
			foreach (index, parameter; fp.dynarray.slice(inputs.related))
				if (parameter == child) {
					const joined = fp.string.joined("@param:", index);
					if (joined.isNull) return false;
					outStep = cast(fp.string.String) joined.get;
					return true;
				}
		}
	}
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, child);
	if (named is null || evaluation.strings is null) return false;
	const cloned = fp.string.clone(doir.core.strings.text(*evaluation.strings, named.value));
	if (cloned.isNull) return false;
	outStep = cast(fp.string.String) cloned.get;
	return true;
}

private bool isKnownRoot(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId candidate, const(DepRoot)[] depRoots) {
	foreach (dep; depRoots)
		if (dep.root == candidate) return true;
	foreach (levelRoot; fp.dynarray.slice(evaluation.levels))
		if (levelRoot == candidate) return true;
	return false;
}

private bool isMachineLevelRoot(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	if (auto file = doir.core.evaluation.fileOf(evaluation, root)) {
		const filePath = fp.string.slice(file.path);
		if (fp.string.contains(filePath, "machine") || fp.string.contains(filePath, "backend"))
			return true;
	}
	if (evaluation.strings !is null) {
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, root)) {
			foreach (child; fp.dynarray.slice(block.related)) {
				const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, child);
				if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "machine")
					return true;
			}
		}
	}
	return false;
}

private bool classifyRoot(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(DepRoot)[] depRoots, ref ExternalRefKind kind, ref uint depIndex) {
	foreach (dep; depRoots) {
		if (dep.root == root) {
			kind = ExternalRefKind.peerPath;
			depIndex = dep.depIndex;
			return true;
		}
	}
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length > 0 && root == levels[$ - 1]) {
		kind = ExternalRefKind.builtinPath;
		return true;
	}
	foreach (levelRoot; levels) {
		if (levelRoot != root) continue;
		kind = isMachineLevelRoot(evaluation, root) ? ExternalRefKind.machinePath : ExternalRefKind.stdPath;
		return true;
	}
	return false;
}

private ecrs.registry.EntityId resolvePathAcrossLevels(ref doir.core.evaluation.Evaluation evaluation, const(char)[] path, bool preferStd) {
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0) return ecrs.registry.invalidEntity;
	// Match `classifyRoot` symmetrically: search the preferred tier (std vs machine/backend) first, then the other non-builtin tier, then builtin.
	foreach (pass; 0 .. 3) {
		foreach_reverse (index, levelRoot; levels) {
			immutable isBuiltin = index + 1 == levels.length;
			if (pass == 2) {
				if (!isBuiltin) continue;
			} else {
				if (isBuiltin) continue;
				if (!preferStd && index == 0) continue;
				immutable isMachine = isMachineLevelRoot(evaluation, levelRoot);
				immutable wantMachine = pass == 0 ? !preferStd : preferStd;
				if (isMachine != wantMachine) continue;
			}
			immutable hit = resolvePathFromRoot(evaluation, levelRoot, path);
			if (hit != ecrs.registry.invalidEntity) return hit;
		}
	}
	return ecrs.registry.invalidEntity;
}

/// Resolves a symbolic dotted path (with `@type`, `@param:N`, `@through` suffixes) starting from block `root`.
package(doir.core) ecrs.registry.EntityId resolvePathFromRoot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path) {
	if (path.length == 0) return root;
	if (evaluation.strings is null) return ecrs.registry.invalidEntity;
	auto store = evaluation.store;
	ecrs.registry.EntityId current = root;
	size_t start = 0;
	while (start <= path.length) {
		size_t end = start;
		while (end < path.length && path[end] != '.') ++end;
		const segment = path[start .. end];
		if (segment == "@through") {
			current = doir.core.types.demandThrough(evaluation, current);
		} else if (segment == "@type") {
			doir.core.types.demand(evaluation, current);
			const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, current);
			if (typeOf is null) return ecrs.registry.invalidEntity;
			current = typeOf.type;
		} else if (fp.string.startsWith(segment, "@param:")) {
			immutable index = parseSmallUint(segment[7 .. $]);
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, current);
			if (inputs is null || index >= fp.dynarray.size(inputs.related)) return ecrs.registry.invalidEntity;
			current = inputs.related[index];
		} else {
			immutable nameId = doir.core.strings.find(*evaluation.strings, segment);
			if (nameId == doir.core.strings.unnamed) return ecrs.registry.invalidEntity;
			current = findMemberInBlock(evaluation, current, nameId);
			if (current == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		}
		if (end >= path.length) return current;
		start = end + 1;
	}
	return current;
}

private uint parseSmallUint(const(char)[] text) {
	if (text.length == 0) return uint.max;
	uint value = 0;
	foreach (character; text) {
		if (character < '0' || character > '9') return uint.max;
		value = value * 10 + cast(uint) (character - '0');
	}
	return value;
}

private ecrs.registry.EntityId findMemberInBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockEntity, doir.core.strings.StringId nameId) {
	auto store = evaluation.store;
	immutable target = doir.core.types.demandThrough(evaluation, blockEntity);
	ecrs.registry.EntityId[32] group;
	const merged = collectMergedBlocks(*store, target, group, 0);
	foreach (memberBlock; merged) {
		immutable found = directChildWithName(*store, memberBlock, nameId);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

// bounded: `doir.core.limits.maxNesting`, namespace nesting depth
private const(ecrs.registry.EntityId)[] collectMergedBlocks(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ref ecrs.registry.EntityId[32] buffer, size_t depth) {
	buffer[0] = entity;
	if (depth >= doir.core.limits.maxNesting) return buffer[0 .. 1];
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
	const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entity);
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, entity);
	if (flags is null || (flags.flags & doir.core.components.ast.Flags.Namespace) == 0 || name is null || parent is null)
		return buffer[0 .. 1];
	ecrs.registry.EntityId[32] parentBuffer;
	const parentBlocks = collectMergedBlocks(store, parent.parent, parentBuffer, depth + 1);
	size_t count = 0;
	foreach (parentBlock; parentBlocks) {
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, parentBlock);
		if (block is null) continue;
		foreach (sibling; fp.dynarray.slice(block.related)) {
			if (count >= buffer.length) break;
			const sibName = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, sibling);
			const sibFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, sibling);
			if (sibName !is null && sibName.value == name.value && sibFlags !is null && (sibFlags.flags & doir.core.components.ast.Flags.Namespace) != 0)
				buffer[count++] = sibling;
		}
	}
	return count == 0 ? buffer[0 .. 1] : buffer[0 .. count];
}

private ecrs.registry.EntityId directChildWithName(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity, doir.core.strings.StringId nameId) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, entry);
		if (named !is null && named.value == nameId) return entry;
	}
	return ecrs.registry.invalidEntity;
}


// --- component staging (copying selected components into staging context) ----

/// Maps a host `EntityId` to its staging `EntityId` (creating a stub entity in `staging` for external references).
package(doir.core) struct StagingMap {
	ecrs.context.Context* staging = null;
	fp.hashtable.HashTable!(KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId)) hostToStaged;
	fp.hashtable.HashTable!(KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId)) stagedToHost;
	bool failed = false;
}

/// Releases hash tables owned by `map`.
package(doir.core) void free(ref StagingMap map) {
	fp.hashtable.free(map.hostToStaged);
	fp.hashtable.free(map.stagedToHost);
}

private bool ensureStagingTables(ref StagingMap map) {
	if (map.hostToStaged.isNull) {
		map.hostToStaged = fp.hashtable.create!(KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId))();
		if (map.hostToStaged.isNull) {
			map.failed = true;
			return false;
		}
	}
	if (map.stagedToHost.isNull) {
		map.stagedToHost = fp.hashtable.create!(KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId))();
		if (map.stagedToHost.isNull) {
			map.failed = true;
			return false;
		}
	}
	return true;
}

/// Maps an additional host entity id onto an existing `stagedEntity` without overwriting its primary reverse host entry.
package(doir.core) bool aliasHostEntity(ref StagingMap map, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) {
	if (!ensureStagingTables(map)) return false;
	alias Entry = KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId);
	if (fp.hashtable.find(ByKey!(ecrs.registry.EntityId, ecrs.registry.EntityId)(), map.hostToStaged, hostEntity) !is null)
		return true;
	if (fp.hashtable.insert(ByKey!(ecrs.registry.EntityId, ecrs.registry.EntityId)(), map.hostToStaged, Entry(hostEntity, stagedEntity)) is null) {
		map.failed = true;
		return false;
	}
	return true;
}

/// Returns the staging entity id for `hostEntity`, creating a fresh staging entity on first sight (preserving `invalidEntity`).
package(doir.core) ecrs.registry.EntityId stageEntity(ref StagingMap map, ecrs.registry.EntityId hostEntity) {
	if (hostEntity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!ensureStagingTables(map)) return ecrs.registry.invalidEntity;
	alias View = ByKey!(ecrs.registry.EntityId, ecrs.registry.EntityId);
	alias Entry = KeyValue!(ecrs.registry.EntityId, ecrs.registry.EntityId);
	if (const found = fp.hashtable.find(View(), map.hostToStaged, hostEntity))
		return found.value;
	immutable created = ecrs.context.addEntity(*map.staging);
	if (created == ecrs.registry.invalidEntity
		|| fp.hashtable.insert(View(), map.hostToStaged, Entry(hostEntity, created)) is null
		|| fp.hashtable.insert(View(), map.stagedToHost, Entry(created, hostEntity)) is null) {
		map.failed = true;
		return ecrs.registry.invalidEntity;
	}
	return created;
}

/// Looks up the host entity id corresponding to a staging entity id (used to classify `SerializedSubgraph.externals`).
package(doir.core) ecrs.registry.EntityId hostForStaged(ref const StagingMap map, ecrs.registry.EntityId stagedEntity) {
	if (map.stagedToHost.isNull) return ecrs.registry.invalidEntity;
	const found = fp.hashtable.find(ByKey!(ecrs.registry.EntityId, ecrs.registry.EntityId)(), map.stagedToHost, stagedEntity);
	return found is null ? ecrs.registry.invalidEntity : found.value;
}

/// Looks up the staging entity id corresponding to `hostEntity` without creating a new staging entity.
package(doir.core) ecrs.registry.EntityId findStaged(ref const StagingMap map, ecrs.registry.EntityId hostEntity) {
	if (map.hostToStaged.isNull) return ecrs.registry.invalidEntity;
	const found = fp.hashtable.find(ByKey!(ecrs.registry.EntityId, ecrs.registry.EntityId)(), map.hostToStaged, hostEntity);
	return found is null ? ecrs.registry.invalidEntity : found.value;
}

/// Whether `copyBlockComponent` copies the entity's raw `Block` or an explicit filtered child slice.
package(doir.core) enum BlockCopyMode : ubyte {
	allChildren, /// Copy every child in `hostEntity`'s `Block`.
	filteredChildren, /// Copy only the explicit `filteredChildren` slice.
}

/// Whether `copyPersistentComponents` includes `Block` and source spans/positions.
package(doir.core) enum CopyMode : ubyte {
	fullWithSpans, /// Copy `Block` as well as `SourceSpan` and `LexicalPosition`.
	withoutBlockNoSpans, /// Omit `Block`, `SourceSpan`, and `LexicalPosition` (Tier 1 semantic interface).
	withBlockNoSpans, /// Copy `Block` (e.g. aggregate fields), omitting `SourceSpan` and `LexicalPosition`.
	withoutBlockWithSpans, /// Omit `Block` while keeping `SourceSpan` and `LexicalPosition`.
}

/// Whether `remapSplicedMetadata` remaps entity 0 or leaves prebound entity 0 untouched.
package(doir.core) enum RemapScope : ubyte {
	allEntities, /// Remap metadata on every spliced entity.
	skipFirstEntity, /// Skip entity 0 (already remapped in Tier 1).
}

private enum size_t maxExtraPersistentComponents = 32;

private struct ExtraPersistentComponent {
	ecrs.registry.ComponentId id = 0;
	void function() @nogc nothrow registerFn = null;
	bool function(ref const ecrs.context.Context, ref ecrs.context.Context, ecrs.registry.EntityId, ecrs.registry.EntityId) @nogc nothrow copyFn = null;
}

private __gshared bc.spinlock.SpinLock extraComponentsLock;
private __gshared ExtraPersistentComponent[maxExtraPersistentComponents] extraComponents;
private __gshared size_t extraComponentCount = 0;

// wrapper: type-erased registration thunk stored in ExtraPersistentComponent.registerFn
private void registerOneComponent(T)() @nogc nothrow {
	cast(void) ecrs.registry.componentId!T();
}

private bool copyOneComponent(T)(ref const ecrs.context.Context source, ref ecrs.context.Context destination, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) @trusted @nogc nothrow {
	const item = ecrs.context.findComponent!T(source, hostEntity);
	if (item is null) return true;
	static if (__traits(hasMember, T, "serialize") && __traits(hasMember, T, "deserialize")) {
		fp.dynarray.DynamicArray!ubyte encoded;
		scope(exit) fp.dynarray.free(encoded);
		if (!T.serialize(*item, encoded)) return false;
		const(ubyte)[] rest = fp.dynarray.slice(encoded);
		T cloned;
		if (!T.deserialize(cloned, rest)) {
			static if (__traits(hasMember, T, "finalize")) cloned.finalize();
			return false;
		}
		if (!ecrs.context.setComponent!T(destination, stagedEntity, cloned)) {
			static if (__traits(hasMember, T, "finalize")) cloned.finalize();
			return false;
		}
		return true;
	} else {
		return ecrs.context.setComponent!T(destination, stagedEntity, *item);
	}
}

/// Registers an external ECRS component type `T` for generic staging and deserialization inside `.bin.doir` modules.
package(doir.core) bool registerPersistentComponent(T)() @trusted {
	immutable id = ecrs.registry.componentId!T();
	bc.spinlock.lockForWriting(extraComponentsLock);
	scope(exit) bc.spinlock.unlockForWriting(extraComponentsLock);
	foreach (ref entry; extraComponents[0 .. extraComponentCount])
		if (entry.id == id) return true;
	if (extraComponentCount >= maxExtraPersistentComponents) return false;
	extraComponents[extraComponentCount++] = ExtraPersistentComponent(id, &registerOneComponent!T, &copyOneComponent!T);
	return true;
}

/// Ensures every persistent DOIR component type that `.bin.doir` sections may carry is registered in `ecrs.registry` before `deserializeInto` looks them up by name.
package(doir.core) void registerModuleComponents() {
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Name)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Parent)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Block)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.TypeOf)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.TypeDefinition)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Alias)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.FunctionInputs)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.FunctionReturn)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Call)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.ConstantVal)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.Flags)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupTypeOf)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupFunctionReturn)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupCall)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupFunctionInputs)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupAlias)();
	cast(void) ecrs.registry.componentId!(doir.core.components.ast.LookupValue)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SymbolName)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.PointerInformation)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.Library)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.ImportedFrom)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.StaticSlot)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.AttributeId)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SourceLocationValue)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.FieldLayout)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.BlockPasses)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.LinkerMetadata)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.ExceptionPersonality)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SyntaxNode)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SyntaxChildren)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SyntaxParent)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SyntaxTokens)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.SyntaxDiagnostic)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.AliasScope)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.NoAlias)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.TbaaType)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.PointerProvenance)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.GcRoot)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.AbiOverride)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.ManglerOverride)();
	cast(void) ecrs.registry.componentId!(doir.core.components.types.InheritableAttribute)();
	cast(void) ecrs.registry.componentId!(doir.core.components.lowering.ExtraSuccessor)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.FrozenFlags)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.FrozenAlignment)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.FrozenRoot)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.On)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.Overloads)();
	cast(void) ecrs.registry.componentId!(doir.core.components.effects.AttributesLog)();
	cast(void) ecrs.registry.componentId!(doir.core.components.semantics.Comptime)();
	cast(void) ecrs.registry.componentId!(doir.core.components.semantics.ComptimeAggregate)();
	cast(void) ecrs.registry.componentId!(doir.core.components.semantics.PackValue)();
	cast(void) ecrs.registry.componentId!(doir.core.components.semantics.MadeFor)();
	cast(void) ecrs.registry.componentId!(doir.core.components.semantics.LazyBody)();
	cast(void) ecrs.registry.componentId!(doir.core.components.source.SourceSpan)();
	cast(void) ecrs.registry.componentId!(doir.core.components.source.LexicalPosition)();
	registerExtraComponents();
}

private void registerExtraComponents() @trusted {
	ExtraPersistentComponent[maxExtraPersistentComponents] snapshot;
	size_t count = 0;
	bc.spinlock.lockForWriting(extraComponentsLock);
	count = extraComponentCount;
	foreach (index; 0 .. count) snapshot[index] = extraComponents[index];
	bc.spinlock.unlockForWriting(extraComponentsLock);
	foreach (ref entry; snapshot[0 .. count])
		if (entry.registerFn !is null) entry.registerFn();
}

private bool copyExtraComponents(ref const ecrs.context.Context source, ref ecrs.context.Context destination, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) @trusted {
	ExtraPersistentComponent[maxExtraPersistentComponents] snapshot;
	size_t count = 0;
	bc.spinlock.lockForWriting(extraComponentsLock);
	count = extraComponentCount;
	foreach (index; 0 .. count) snapshot[index] = extraComponents[index];
	bc.spinlock.unlockForWriting(extraComponentsLock);
	foreach (ref entry; snapshot[0 .. count])
		if (entry.copyFn !is null && !entry.copyFn(source, destination, hostEntity, stagedEntity))
			return false;
	return true;
}

/// Copies the `Block` component of `hostEntity` into `stagedEntity`, staging each child id.
package(doir.core) bool copyBlockComponent(ref const ecrs.context.Context source, ref StagingMap map, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity, const(ecrs.registry.EntityId)[] filteredChildren = null, BlockCopyMode mode = BlockCopyMode.allChildren) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(source, hostEntity);
	if (block is null && mode == BlockCopyMode.allChildren) return true;
	auto destination = ecrs.context.addComponent!(doir.core.components.ast.Block)(*map.staging, stagedEntity);
	if (destination is null) return false;
	const children = mode == BlockCopyMode.filteredChildren ? filteredChildren : fp.dynarray.slice(block.related);
	foreach (child; children) {
		immutable mapped = stageEntity(map, child);
		if (map.failed || !fp.dynarray.pushBack(destination.related, mapped)) return false;
	}
	return true;
}

/// Copies all persistent AST, type, effect, and semantic components from `hostEntity` into `stagedEntity`, canonicalizing `StringId`, `Position`, and `TypeDefinition.unique`.
package(doir.core) bool copyPersistentComponents(
	ref const ecrs.context.Context source,
	ref StagingMap map,
	ref LocalTables tables,
	ecrs.registry.EntityId hostEntity,
	ecrs.registry.EntityId stagedEntity,
	CopyMode mode,
) {
	immutable includeBlock = mode == CopyMode.fullWithSpans || mode == CopyMode.withBlockNoSpans;
	immutable includeSpans = mode == CopyMode.fullWithSpans || mode == CopyMode.withoutBlockWithSpans;
	if (!copyAstBindings(source, map, tables, hostEntity, stagedEntity, includeBlock)) return false;
	if (!copyAstLookups(source, map, tables, hostEntity, stagedEntity)) return false;
	if (!copyTypeAndEffectComponents(source, map, tables, hostEntity, stagedEntity)) return false;
	if (!copySemanticAndSourceComponents(source, map, tables, hostEntity, stagedEntity, includeSpans)) return false;
	if (!copyExtraComponents(source, *map.staging, hostEntity, stagedEntity)) return false;
	return !map.failed && !tables.failed;
}

private bool copyAstBindings(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity, bool includeBlock) {
	auto destination = map.staging;
	if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.Name)(*destination, stagedEntity, doir.core.components.ast.Name(mapString(tables, name.value)))) return false;
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*destination, stagedEntity, doir.core.components.ast.Parent([stageEntity(map, parent.parent)]))) return false;
	if (includeBlock && !copyBlockComponent(source, map, hostEntity, stagedEntity)) return false;
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*destination, stagedEntity, doir.core.components.ast.TypeOf([stageEntity(map, typeOf.type)]))) return false;
	if (const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*destination, stagedEntity, doir.core.components.ast.TypeDefinition(def.size, def.alignment, mapUnique(tables, def.unique)))) return false;
	if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.Alias)(*destination, stagedEntity, doir.core.components.ast.Alias([stageEntity(map, alias_.target)]))) return false;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(source, hostEntity)) {
		auto outInputs = ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(*destination, stagedEntity);
		if (outInputs is null) return false;
		foreach (item; fp.dynarray.slice(inputs.related))
			if (!fp.dynarray.pushBack(outInputs.related, stageEntity(map, item))) return false;
	}
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(*destination, stagedEntity, doir.core.components.ast.FunctionReturn([stageEntity(map, returned.type)]))) return false;
	if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.Call)(*destination, stagedEntity, doir.core.components.ast.Call([stageEntity(map, call.callee)]))) return false;
	if (const constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(source, hostEntity)) {
		doir.core.components.ast.ConstantVal copy = *constant;
		if (copy.kind == doir.core.components.ast.ConstantVal.Kind.bytes
			|| copy.kind == doir.core.components.ast.ConstantVal.Kind.wideInteger
			|| copy.kind == doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger)
			copy.bytesValue = mapString(tables, copy.bytesValue);
		if (copy.rawText != doir.core.strings.unnamed)
			copy.rawText = mapString(tables, copy.rawText);
		if (!ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(*destination, stagedEntity, copy)) return false;
	}
	if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.Flags)(*destination, stagedEntity, *flags)) return false;
	return true;
}

private bool copyAstLookups(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) {
	auto destination = map.staging;
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupTypeOf)(*destination, stagedEntity, doir.core.components.ast.LookupTypeOf(mapString(tables, item.name)))) return false;
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupFunctionReturn)(*destination, stagedEntity, doir.core.components.ast.LookupFunctionReturn(mapString(tables, item.name)))) return false;
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupCall)(*destination, stagedEntity, doir.core.components.ast.LookupCall(mapString(tables, item.name)))) return false;
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(source, hostEntity)) {
		auto outInputs = ecrs.context.addComponent!(doir.core.components.ast.LookupFunctionInputs)(*destination, stagedEntity);
		if (outInputs is null) return false;
		foreach (nameId; fp.dynarray.slice(item.names))
			if (!fp.dynarray.pushBack(outInputs.names, mapString(tables, nameId))) return false;
	}
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupAlias)(*destination, stagedEntity, doir.core.components.ast.LookupAlias(mapString(tables, item.name)))) return false;
	if (const item = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.ast.LookupValue)(*destination, stagedEntity, doir.core.components.ast.LookupValue(mapString(tables, item.name)))) return false;
	return true;
}

private bool copyCoreMetadataComponents(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) {
	auto destination = map.staging;
	if (const location = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(source, hostEntity)) {
		doir.core.components.types.SourceLocationValue copy = *location;
		copy.file = mapString(tables, copy.file);
		if (!ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(*destination, stagedEntity, copy)) return false;
	}
	if (const fieldLayout = ecrs.context.findComponent!(doir.core.components.types.FieldLayout)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.FieldLayout)(*destination, stagedEntity, *fieldLayout)) return false;
	if (const blockPasses = ecrs.context.findComponent!(doir.core.components.types.BlockPasses)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.BlockPasses)(*destination, stagedEntity, doir.core.components.types.BlockPasses(mapString(tables, blockPasses.passNames)))) return false;
	if (const linker = ecrs.context.findComponent!(doir.core.components.types.LinkerMetadata)(source, hostEntity)) {
		doir.core.components.types.LinkerMetadata copy = *linker;
		copy.sectionGroup = mapString(tables, copy.sectionGroup);
		copy.symbolVersion = mapString(tables, copy.symbolVersion);
		copy.sectionName = mapString(tables, copy.sectionName);
		copy.aliasTarget = mapString(tables, copy.aliasTarget);
		if (!ecrs.context.setComponent!(doir.core.components.types.LinkerMetadata)(*destination, stagedEntity, copy)) return false;
	}
	if (const personality = ecrs.context.findComponent!(doir.core.components.types.ExceptionPersonality)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.ExceptionPersonality)(*destination, stagedEntity, doir.core.components.types.ExceptionPersonality([stageEntity(map, personality.personalityFunction)]))) return false;
	if (const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(source, hostEntity)) {
		auto outExtra = ecrs.context.addComponent!(doir.core.components.lowering.ExtraSuccessor)(*destination, stagedEntity);
		if (outExtra is null) return false;
		foreach (labelEntity; fp.dynarray.slice(extra.related))
			if (!fp.dynarray.pushBack(outExtra.related, stageEntity(map, labelEntity))) return false;
	}
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenFlags)(*destination, stagedEntity, *frozen)) return false;
	if (const frozenAlign = ecrs.context.findComponent!(doir.core.components.effects.FrozenAlignment)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenAlignment)(*destination, stagedEntity, *frozenAlign)) return false;
	return copyExtendedMetadataComponents(source, map, tables, hostEntity, stagedEntity);
}

private bool copyExtendedMetadataComponents(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) {
	auto destination = map.staging;
	if (const aliasScope = ecrs.context.findComponent!(doir.core.components.types.AliasScope)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.AliasScope)(*destination, stagedEntity, doir.core.components.types.AliasScope([stageEntity(map, aliasScope.domain)], aliasScope.scopeId))) return false;
	if (const noAlias = ecrs.context.findComponent!(doir.core.components.types.NoAlias)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.NoAlias)(*destination, stagedEntity, doir.core.components.types.NoAlias([stageEntity(map, noAlias.scopeEntity)]))) return false;
	if (const tbaa = ecrs.context.findComponent!(doir.core.components.types.TbaaType)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.TbaaType)(*destination, stagedEntity, doir.core.components.types.TbaaType([stageEntity(map, tbaa.parentType)], mapString(tables, tbaa.tag), tbaa.offsetBytes, tbaa.isConst))) return false;
	if (const prov = ecrs.context.findComponent!(doir.core.components.types.PointerProvenance)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.PointerProvenance)(*destination, stagedEntity, doir.core.components.types.PointerProvenance([stageEntity(map, prov.origin)], prov.kind))) return false;
	if (const gcRoot = ecrs.context.findComponent!(doir.core.components.types.GcRoot)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.GcRoot)(*destination, stagedEntity, doir.core.components.types.GcRoot([stageEntity(map, gcRoot.metadata)], gcRoot.kind))) return false;
	if (const abiOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.AbiOverride)(*destination, stagedEntity, doir.core.components.types.AbiOverride([stageEntity(map, abiOv.abiNamespace)]))) return false;
	if (const manglerOv = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.ManglerOverride)(*destination, stagedEntity, doir.core.components.types.ManglerOverride([stageEntity(map, manglerOv.mangler)], manglerOv.mode))) return false;
	if (ecrs.context.hasComponent!(doir.core.components.types.InheritableAttribute)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.InheritableAttribute)(*destination, stagedEntity, doir.core.components.types.InheritableAttribute.init)) return false;
	return true;
}

private bool copyTypeAndEffectComponents(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity) {
	auto destination = map.staging;
	if (const sym = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*destination, stagedEntity, doir.core.components.types.SymbolName(mapString(tables, sym.value)))) return false;
	if (const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(*destination, stagedEntity, doir.core.components.types.PointerInformation([stageEntity(map, ptr.pointee)], ptr.elementCount, ptr.kind))) return false;
	if (const lib = ecrs.context.findComponent!(doir.core.components.types.Library)(source, hostEntity)) {
		auto outLib = ecrs.context.addComponent!(doir.core.components.types.Library)(*destination, stagedEntity);
		if (outLib is null) return false;
		outLib.site = stageEntity(map, lib.site);
		foreach (pathId; fp.dynarray.slice(lib.paths))
			if (!fp.dynarray.pushBack(outLib.paths, mapString(tables, pathId))) return false;
	}
	if (const imp = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.ImportedFrom)(*destination, stagedEntity, doir.core.components.types.ImportedFrom([stageEntity(map, imp.library), stageEntity(map, imp.site)]))) return false;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(source, hostEntity)) {
		auto outSlot = ecrs.context.addComponent!(doir.core.components.types.StaticSlot)(*destination, stagedEntity);
		if (outSlot is null) return false;
		outSlot.type = stageEntity(map, slot.type);
		outSlot.site = stageEntity(map, slot.site);
		outSlot.role = slot.role;
		outSlot.sizeBytes = slot.sizeBytes;
		outSlot.alignBytes = slot.alignBytes;
		const payload = fp.dynarray.slice(slot.bytes);
		if (payload.length > 0 && !fp.dynarray.concatenate(outSlot.bytes, payload)) return false;
		foreach (ref reloc; fp.dynarray.slice(slot.relocations)) {
			if (!fp.dynarray.pushBack(outSlot.relocations, doir.core.components.types.StaticRelocation([stageEntity(map, reloc.target)], reloc.offset, reloc.addend, reloc.widthBytes)))
				return false;
		}
	}
	if (const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(source, hostEntity))
		if (!ecrs.context.setComponent!(doir.core.components.types.AttributeId)(*destination, stagedEntity, *attrId)) return false;
	if (!copyCoreMetadataComponents(source, map, tables, hostEntity, stagedEntity)) return false;
	if (const on = ecrs.context.findComponent!(doir.core.components.effects.On)(source, hostEntity)) {
		auto outOn = ecrs.context.addComponent!(doir.core.components.effects.On)(*destination, stagedEntity);
		if (outOn is null) return false;
		foreach (target; fp.dynarray.slice(on.related))
			if (!fp.dynarray.pushBack(outOn.related, stageEntity(map, target))) return false;
	}
	if (const overloads = ecrs.context.findComponent!(doir.core.components.effects.Overloads)(source, hostEntity)) {
		auto outOver = ecrs.context.addComponent!(doir.core.components.effects.Overloads)(*destination, stagedEntity);
		if (outOver is null) return false;
		foreach (member; fp.dynarray.slice(overloads.related))
			if (!fp.dynarray.pushBack(outOver.related, stageEntity(map, member))) return false;
	}
	if (const attrs = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(source, hostEntity)) {
		auto outAttrs = ecrs.context.addComponent!(doir.core.components.effects.AttributesLog)(*destination, stagedEntity);
		if (outAttrs is null) return false;
		foreach (entry; fp.dynarray.slice(attrs.entries)) {
			doir.core.logs.Entry!(ecrs.relation.Relation!2) copy = entry;
			copy.at = mapPosition(tables, copy.at);
			copy.effect.related[0] = stageEntity(map, copy.effect.related[0]);
			copy.effect.related[1] = stageEntity(map, copy.effect.related[1]);
			copy.owner = ecrs.registry.invalidEntity;
			if (!fp.dynarray.pushBack(outAttrs.entries, copy)) return false;
		}
	}
	return true;
}

private bool copySemanticAndSourceComponents(ref const ecrs.context.Context source, ref StagingMap map, ref LocalTables tables, ecrs.registry.EntityId hostEntity, ecrs.registry.EntityId stagedEntity, bool includeSpans) {
	auto destination = map.staging;
	if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(source, hostEntity)) {
		if (made.declaration != ecrs.registry.invalidEntity
			&& !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*destination, stagedEntity, doir.core.components.semantics.MadeFor([stageEntity(map, made.declaration)])))
			return false;
	}
	if (const comptime = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(source, hostEntity)) {
		if (comptime.kind != doir.core.components.semantics.ComptimeKind.pointer && comptime.kind != doir.core.components.semantics.ComptimeKind.coreAttribute) {
			doir.core.components.semantics.Comptime copy = *comptime;
			copy.entity = stageEntity(map, copy.entity);
			if (doir.core.components.semantics.isInternedBytesKind(copy.kind))
				copy.bits = mapString(tables, doir.core.strings.StringId(cast(uint) copy.bits)).value;
			if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*destination, stagedEntity, copy)) return false;
		}
	}
	if (const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(source, hostEntity)) {
		auto outAgg = ecrs.context.addComponent!(doir.core.components.semantics.ComptimeAggregate)(*destination, stagedEntity);
		if (outAgg is null) return false;
		foreach (item; fp.dynarray.slice(agg.items)) {
			doir.core.components.semantics.Comptime copy = item;
			copy.entity = stageEntity(map, copy.entity);
			if (doir.core.components.semantics.isInternedBytesKind(copy.kind))
				copy.bits = mapString(tables, doir.core.strings.StringId(cast(uint) copy.bits)).value;
			if (!fp.dynarray.pushBack(outAgg.items, copy)) return false;
		}
	}
	if (const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(source, hostEntity)) {
		auto outPack = ecrs.context.addComponent!(doir.core.components.semantics.PackValue)(*destination, stagedEntity);
		if (outPack is null) return false;
		foreach (item; fp.dynarray.slice(pack.items)) {
			doir.core.components.semantics.PackItem copy = item;
			copy.source = stageEntity(map, copy.source);
			copy.value.entity = stageEntity(map, copy.value.entity);
			if (doir.core.components.semantics.isInternedBytesKind(copy.value.kind))
				copy.value.bits = mapString(tables, doir.core.strings.StringId(cast(uint) copy.value.bits)).value;
			if (!fp.dynarray.pushBack(outPack.items, copy)) return false;
		}
	}
	if (includeSpans) {
		if (const span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(source, hostEntity))
			if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*destination, stagedEntity, *span)) return false;
		if (const pos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(source, hostEntity))
			if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*destination, stagedEntity, doir.core.components.source.LexicalPosition(mapPosition(tables, pos.at)))) return false;
	}
	return true;
}


// --- post-splice remapping of StringId, Position, and TypeDefinition.unique --

private doir.core.strings.StringId lookupString(const(doir.core.strings.StringId)[] map, doir.core.strings.StringId local) {
	if (local == doir.core.strings.unnamed || local == doir.core.strings.refused) return local;
	return local.value < map.length ? map[local.value] : doir.core.strings.unnamed;
}

private doir.core.positions.Position lookupPosition(const(doir.core.positions.Position)[] map, doir.core.positions.Position local) {
	if (local == doir.core.positions.root || local == doir.core.positions.end || local == doir.core.positions.refused) return local;
	immutable index = local.value - 1;
	return index < map.length ? map[index] : doir.core.positions.end;
}

private size_t lookupFreshUnique(ref doir.core.evaluation.Evaluation evaluation, ref fp.dynarray.DynamicArray!size_t uniqueMap, size_t localUnique) {
	if (localUnique < doir.core.components.ast.ReservedUnique.firstFresh) return localUnique;
	immutable offset = localUnique - doir.core.components.ast.ReservedUnique.firstFresh;
	immutable currentSize = fp.dynarray.size(uniqueMap);
	if (offset >= currentSize) {
		if (fp.dynarray.growToSize(uniqueMap, offset + 1) is null) {
			evaluation.refused = true;
			return localUnique;
		}
		fp.dynarray.slice(uniqueMap)[currentSize .. offset + 1] = 0;
	}
	if (uniqueMap[offset] == 0) uniqueMap[offset] = doir.core.types.freshUnique(evaluation);
	return uniqueMap[offset];
}

/// Remaps every `StringId`, `Position`, and fresh `TypeDefinition.unique` on all spliced `entities` after `deserializeInto`.
package(doir.core) bool remapSplicedMetadata(
	ref doir.core.evaluation.Evaluation evaluation,
	const(ecrs.registry.EntityId)[] entities,
	const(doir.core.strings.StringId)[] stringMap,
	const(doir.core.positions.Position)[] posMap,
	ref fp.dynarray.DynamicArray!size_t uniqueMap,
	RemapScope scopeMode = RemapScope.allEntities,
) {
	auto store = evaluation.store;
	foreach (index, entity; entities) {
		if (scopeMode == RemapScope.skipFirstEntity && index == 0) continue;
		remapEntityStringsAndPositions(*store, entity, stringMap, posMap);
		if (auto def = ecrs.context.findForWriting!(doir.core.components.ast.TypeDefinition)(*store, entity))
			def.unique = lookupFreshUnique(evaluation, uniqueMap, def.unique);
		if (!doir.core.evaluation.markAnswered(evaluation, entity)) return false;
	}
	return !evaluation.refused;
}

private void remapEntityStringsAndPositions(ref ecrs.context.Context store, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] stringMap, const(doir.core.positions.Position)[] posMap) {
	if (auto name = ecrs.context.findForWriting!(doir.core.components.ast.Name)(store, entity))
		name.value = lookupString(stringMap, name.value);
	if (auto constant = ecrs.context.findForWriting!(doir.core.components.ast.ConstantVal)(store, entity)) {
		if (constant.kind == doir.core.components.ast.ConstantVal.Kind.bytes
			|| constant.kind == doir.core.components.ast.ConstantVal.Kind.wideInteger
			|| constant.kind == doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger)
			constant.bytesValue = lookupString(stringMap, constant.bytesValue);
		if (constant.rawText != doir.core.strings.unnamed)
			constant.rawText = lookupString(stringMap, constant.rawText);
	}
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupTypeOf)(store, entity))
		item.name = lookupString(stringMap, item.name);
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupFunctionReturn)(store, entity))
		item.name = lookupString(stringMap, item.name);
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupCall)(store, entity))
		item.name = lookupString(stringMap, item.name);
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupFunctionInputs)(store, entity))
		foreach (ref nameId; fp.dynarray.slice(item.names)) nameId = lookupString(stringMap, nameId);
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupAlias)(store, entity))
		item.name = lookupString(stringMap, item.name);
	if (auto item = ecrs.context.findForWriting!(doir.core.components.ast.LookupValue)(store, entity))
		item.name = lookupString(stringMap, item.name);
	if (auto sym = ecrs.context.findForWriting!(doir.core.components.types.SymbolName)(store, entity))
		sym.value = lookupString(stringMap, sym.value);
	if (auto lib = ecrs.context.findForWriting!(doir.core.components.types.Library)(store, entity))
		foreach (ref pathId; fp.dynarray.slice(lib.paths)) pathId = lookupString(stringMap, pathId);
	if (auto location = ecrs.context.findForWriting!(doir.core.components.types.SourceLocationValue)(store, entity))
		location.file = lookupString(stringMap, location.file);
	if (auto blockPasses = ecrs.context.findForWriting!(doir.core.components.types.BlockPasses)(store, entity))
		blockPasses.passNames = lookupString(stringMap, blockPasses.passNames);
	if (auto linker = ecrs.context.findForWriting!(doir.core.components.types.LinkerMetadata)(store, entity)) {
		linker.sectionGroup = lookupString(stringMap, linker.sectionGroup);
		linker.symbolVersion = lookupString(stringMap, linker.symbolVersion);
		linker.sectionName = lookupString(stringMap, linker.sectionName);
		linker.aliasTarget = lookupString(stringMap, linker.aliasTarget);
	}
	if (auto tbaa = ecrs.context.findForWriting!(doir.core.components.types.TbaaType)(store, entity))
		tbaa.tag = lookupString(stringMap, tbaa.tag);
	if (auto diagnostic = ecrs.context.findForWriting!(doir.core.components.types.SyntaxDiagnostic)(store, entity)) {
		diagnostic.code = lookupString(stringMap, diagnostic.code);
		diagnostic.message = lookupString(stringMap, diagnostic.message);
		diagnostic.expected = lookupString(stringMap, diagnostic.expected);
	}
	if (auto comptime = ecrs.context.findForWriting!(doir.core.components.semantics.Comptime)(store, entity))
		if (doir.core.components.semantics.isInternedBytesKind(comptime.kind))
			comptime.bits = lookupString(stringMap, doir.core.strings.StringId(cast(uint) comptime.bits)).value;
	if (auto agg = ecrs.context.findForWriting!(doir.core.components.semantics.ComptimeAggregate)(store, entity))
		foreach (ref item; fp.dynarray.slice(agg.items))
			if (doir.core.components.semantics.isInternedBytesKind(item.kind))
				item.bits = lookupString(stringMap, doir.core.strings.StringId(cast(uint) item.bits)).value;
	if (auto pack = ecrs.context.findForWriting!(doir.core.components.semantics.PackValue)(store, entity))
		foreach (ref item; fp.dynarray.slice(pack.items))
			if (doir.core.components.semantics.isInternedBytesKind(item.value.kind))
				item.value.bits = lookupString(stringMap, doir.core.strings.StringId(cast(uint) item.value.bits)).value;
	if (auto pos = ecrs.context.findForWriting!(doir.core.components.source.LexicalPosition)(store, entity))
		pos.at = lookupPosition(posMap, pos.at);
	if (auto attrs = ecrs.context.findForWriting!(doir.core.components.effects.AttributesLog)(store, entity))
		foreach (ref entry; fp.dynarray.slice(attrs.entries)) entry.at = lookupPosition(posMap, entry.at);
}
