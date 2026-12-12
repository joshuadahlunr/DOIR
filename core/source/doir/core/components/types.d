/// The components that describe a type or a symbol beyond its layout: a function's or static's ABI symbol and the pointer or array a type is (`doir.spec.md` Part II §1).
/// Every one holding an entity id mixes in `ecrs.relation.Relates` (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable u8 = ecrs.context.addEntity(store), p = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!Pointer(store, p) = Pointer([u8], 4);
/// assert(ecrs.context.getComponent!Pointer(store, p).pointee == u8);
/// ---
module doir.core.components.types;

static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.lifecycle;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// The ABI symbol of a function or static: the `R-Mangle` name unless `M-SymbolName` set one.
struct SymbolName {
	doir.core.strings.StringId value; /// The interned symbol.
}

/// A pointer or array type: ⟨pointee, length⟩, a length of 0 being a pointer and any other an array of that many elements.
struct Pointer {
	mixin ecrs.relation.Relates!"pointee";
	ulong length = 0; /// 0 for a pointer, the element count for an array.
}

/// A dynamic library handle created by `load_library` (`FP-Library`): its candidate loader paths in search order and the call site that declared it.
struct Library {
	mixin ecrs.relation.Relates!"site";
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) paths; /// Candidate library paths in priority order; owned.

	/// Releases `paths` when the component is removed or the store is freed.
	///
	/// Examples:
	/// ---
	/// Library library;
	/// library.finalize();
	/// assert(library.paths.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(paths);
	}

	/// Encodes `self` (`site` and `paths`) into `out_` for `ecrs.serialization`.
	///
	/// Params:
	///   self = Library component to encode.
	///   out_ = Output byte buffer.
	///
	/// Returns: True on success, or false on allocation refusal.
	///
	/// Examples:
	/// ---
	/// static import doir.core.strings;
	/// static import fp.dynarray;
	/// Library lib = Library([4]), decoded;
	/// scope(exit) lib.finalize();
	/// scope(exit) decoded.finalize();
	/// assert(fp.dynarray.pushBack(lib.paths, doir.core.strings.StringId(2)));
	/// fp.dynarray.DynamicArray!ubyte bytes;
	/// scope(exit) fp.dynarray.free(bytes);
	/// assert(Library.serialize(lib, bytes));
	/// const(ubyte)[] raw = fp.dynarray.slice(bytes);
	/// assert(Library.deserialize(decoded, raw));
	/// assert(raw.length == 0);
	/// assert(decoded.site == 4);
	/// assert(decoded.paths[0] == doir.core.strings.StringId(2));
	/// ---
	static bool serialize(const ref Library self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow {
		auto items = fp.dynarray.slice(self.paths);
		immutable ulong count = items.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) self.related.ptr)[0 .. self.related.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		if (count == 0) return true;
		return fp.dynarray.concatenate(out_, (cast(const(ubyte)*) items.ptr)[0 .. cast(size_t) count * doir.core.strings.StringId.sizeof]);
	}

	/// Decodes `self` from `data`, advancing `data` past the consumed bytes.
	///
	/// Params:
	///   self = Empty library component to populate.
	///   data = Input byte slice advanced past the decoded bytes.
	///
	/// Returns: True on success, or false if `data` is malformed or allocation fails.
	///
	/// Examples:
	/// ---
	/// Library decoded;
	/// static immutable ubyte[2] truncated = [1, 0];
	/// const(ubyte)[] data = truncated[];
	/// assert(!Library.deserialize(decoded, data));
	/// assert(decoded.paths.isNull);
	/// ---
	static bool deserialize(ref Library self, ref const(ubyte)[] data) @trusted @nogc nothrow {
		ulong count;
		if (data.length < self.related.sizeof + count.sizeof) return false;
		fp.lifecycle.copy((cast(ubyte*) self.related.ptr)[0 .. self.related.sizeof], data[0 .. self.related.sizeof]);
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], data[self.related.sizeof .. self.related.sizeof + count.sizeof]);
		auto rest = data[self.related.sizeof + count.sizeof .. $];
		if (count > rest.length / doir.core.strings.StringId.sizeof) return false;
		immutable bytes = cast(size_t) count * doir.core.strings.StringId.sizeof;
		if (count > 0) {
			if (fp.dynarray.growToSize(self.paths, cast(size_t) count) is null) return false;
			fp.lifecycle.copy((cast(ubyte*) self.paths.ptr)[0 .. bytes], rest[0 .. bytes]);
		}
		data = rest[bytes .. $];
		return true;
	}
}

/// Records that a bodyless function prototype is imported from dynamic `library`, bound at `site` (`FP-Load`, `O-Format`).
struct ImportedFrom {
	mixin ecrs.relation.Relates!("library", "site");
}

/// Which object section holds a static storage slot (`MEM-Static`, `MEM-String`).
enum StaticRole : ubyte {
	zero, /// Zero-initialized writable static storage (`object.zero`).
	data, /// Initialized writable static storage (`object.data`).
	readOnly, /// Initialized read-only static storage (`object.read_only`).
}

/// Static storage allocated by `std.static.allocate` or `std.static.allocate_read_only` (`MEM-Static`, `MEM-String`).
struct StaticSlot {
	mixin ecrs.relation.Relates!("type", "site");
	StaticRole role = StaticRole.zero; /// Which object section holds this slot.
	ulong sizeBytes = 0; /// Storage size in bytes (at least 1).
	ulong alignBytes = 1; /// Required alignment in bytes (power of two).
	fp.dynarray.DynamicArray!ubyte bytes; /// Initial byte payload for `data` or `readOnly` slots; owned.

	/// Releases `bytes` when the component is removed or the store is freed.
	///
	/// Examples:
	/// ---
	/// StaticSlot slot;
	/// slot.finalize();
	/// assert(slot.bytes.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(bytes);
	}

	/// Encodes `self` (`type`, `site`, metadata, and initial `bytes`) into `out_` for `ecrs.serialization`.
	///
	/// Params:
	///   self = Static slot component to encode.
	///   out_ = Output byte buffer.
	///
	/// Returns: True on success, or false on allocation refusal.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// StaticSlot slot = StaticSlot([2, 3], StaticRole.readOnly, 2, 1), decoded;
	/// scope(exit) slot.finalize();
	/// scope(exit) decoded.finalize();
	/// assert(fp.dynarray.pushBack(slot.bytes, cast(ubyte) 0xAB));
	/// assert(fp.dynarray.pushBack(slot.bytes, cast(ubyte) 0xCD));
	/// fp.dynarray.DynamicArray!ubyte encoded;
	/// scope(exit) fp.dynarray.free(encoded);
	/// assert(StaticSlot.serialize(slot, encoded));
	/// const(ubyte)[] raw = fp.dynarray.slice(encoded);
	/// assert(StaticSlot.deserialize(decoded, raw));
	/// assert(raw.length == 0);
	/// assert(decoded.type == 2);
	/// assert(decoded.site == 3);
	/// assert(decoded.bytes[1] == 0xCD);
	/// ---
	static bool serialize(const ref StaticSlot self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow {
		auto payload = fp.dynarray.slice(self.bytes);
		immutable ulong count = payload.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) self.related.ptr)[0 .. self.related.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.role)[0 .. self.role.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.sizeBytes)[0 .. self.sizeBytes.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.alignBytes)[0 .. self.alignBytes.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		return count == 0 || fp.dynarray.concatenate(out_, payload);
	}

	/// Decodes `self` from `data`, advancing `data` past the consumed bytes.
	///
	/// Params:
	///   self = Empty static slot component to populate.
	///   data = Input byte slice advanced past the decoded bytes.
	///
	/// Returns: True on success, or false if `data` is malformed or allocation fails.
	///
	/// Examples:
	/// ---
	/// StaticSlot decoded;
	/// static immutable ubyte[2] truncated = [1, 0];
	/// const(ubyte)[] data = truncated[];
	/// assert(!StaticSlot.deserialize(decoded, data));
	/// assert(decoded.bytes.isNull);
	/// ---
	static bool deserialize(ref StaticSlot self, ref const(ubyte)[] data) @trusted @nogc nothrow {
		enum headerBytes = self.related.sizeof + self.role.sizeof + self.sizeBytes.sizeof + self.alignBytes.sizeof + ulong.sizeof;
		if (data.length < headerBytes) return false;
		auto rest = data;
		fp.lifecycle.copy((cast(ubyte*) self.related.ptr)[0 .. self.related.sizeof], rest[0 .. self.related.sizeof]);
		rest = rest[self.related.sizeof .. $];
		fp.lifecycle.copy((cast(ubyte*) &self.role)[0 .. self.role.sizeof], rest[0 .. self.role.sizeof]);
		rest = rest[self.role.sizeof .. $];
		fp.lifecycle.copy((cast(ubyte*) &self.sizeBytes)[0 .. self.sizeBytes.sizeof], rest[0 .. self.sizeBytes.sizeof]);
		rest = rest[self.sizeBytes.sizeof .. $];
		fp.lifecycle.copy((cast(ubyte*) &self.alignBytes)[0 .. self.alignBytes.sizeof], rest[0 .. self.alignBytes.sizeof]);
		rest = rest[self.alignBytes.sizeof .. $];
		ulong count;
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], rest[0 .. count.sizeof]);
		rest = rest[count.sizeof .. $];
		if (count > rest.length) return false;
		if (count > 0) {
			if (fp.dynarray.growToSize(self.bytes, cast(size_t) count) is null) return false;
			fp.lifecycle.copy(self.bytes.ptr[0 .. cast(size_t) count], rest[0 .. cast(size_t) count]);
		}
		data = rest[cast(size_t) count .. $];
		return true;
	}
}

/// A comptime static pointer to byte `offset` inside object `section`, created by `compiler.sections.pointer_at` (`O-Section`).
struct SectionPointer {
	mixin ecrs.relation.Relates!"site";
	size_t section = 0; /// Target section index in `doir.emission.Emission`.
	ulong offset = 0; /// Byte offset inside the section's contribution.
}

/// Pinned or auto-assigned unique attribute identifier attached to a type entity (`AT-Id`, `std.types.set_attribute_id`, `std.attributes.id_of_type`).
struct AttributeId {
	ulong value = 0; /// Positive unique attribute id (`1` is reserved for `std.meta.source_location.location`).
}

/// Resolved source location payload carried by a `std.meta.source_location.location` comptime value entity (`AT-Source`).
struct SourceLocationValue {
	doir.core.strings.StringId file; /// Interned file path string id.
	size_t startByte = 0; /// Start byte offset in `file`.
	size_t endByte = 0; /// End byte offset in `file`.
	size_t startLine = 0; /// 1-based start line.
	size_t startColumn = 0; /// 1-based start column.
	size_t endLine = 0; /// 1-based end line.
	size_t endColumn = 0; /// 1-based end column.
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!Pointer, "Pointer must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Library, "Library must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ImportedFrom, "ImportedFrom must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!StaticSlot, "StaticSlot must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!SectionPointer, "SectionPointer must have remapEntities");
	static assert(ecrs.registry.hasSerialize!Library, "Library must have serialize hooks");
	static assert(ecrs.registry.hasSerialize!StaticSlot, "StaticSlot must have serialize hooks");
}

version(unittest) static import doir.core.testing;

@system unittest { // Pointer holds an entity id, which a compaction rewrites (E-Remap)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	immutable spare = doir.core.testing.addEntity(store);
	immutable pointee = doir.core.testing.addEntity(store);
	immutable ptr = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Pointer(store, ptr) = Pointer([pointee], 0);
	assert(ecrs.context.removeEntity(store, spare), "ecrs.context.removeEntity(store, spare)");

	assert(ecrs.context.compact(store), "ecrs.context.compact(store)");

	immutable moved = cast(ecrs.registry.EntityId) (ptr - 1);
	assert(ecrs.context.getComponent!Pointer(store, moved).pointee == pointee - 1, "ecrs.context.getComponent!Pointer(store, moved).pointee == po...");

	assert(ecrs.context.getComponent!Pointer(store, moved).length == 0, "ecrs.context.getComponent!Pointer(store, moved).length == 0");

	// Library, ImportedFrom, StaticSlot, and SectionPointer all remap entity ids under compaction (E-Remap).
	immutable spareTwo = doir.core.testing.addEntity(store);
	immutable site = doir.core.testing.addEntity(store);
	immutable lib = doir.core.testing.addEntity(store);
	immutable routine = doir.core.testing.addEntity(store);
	immutable slot = doir.core.testing.addEntity(store);
	immutable secPtr = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Library(store, lib) = Library([site]);
	doir.core.testing.addComponent!ImportedFrom(store, routine) = ImportedFrom([lib, site]);
	doir.core.testing.addComponent!StaticSlot(store, slot) = StaticSlot([moved, site], StaticRole.readOnly, 4, 1);
	doir.core.testing.addComponent!SectionPointer(store, secPtr) = SectionPointer([site], 2, 16);
	assert(ecrs.context.removeEntity(store, spareTwo), "removes spare entity");
	assert(ecrs.context.compact(store), "compacts store with new metadata components");
	assert(ecrs.context.getComponent!Library(store, cast(ecrs.registry.EntityId) (lib - 1)).site == site - 1, "Library remaps site");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).library == lib - 1, "ImportedFrom remaps library");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).site == site - 1, "ImportedFrom remaps site");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).type == moved, "StaticSlot keeps unmoved type");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).site == site - 1, "StaticSlot remaps site");
	assert(ecrs.context.getComponent!SectionPointer(store, cast(ecrs.registry.EntityId) (secPtr - 1)).site == site - 1, "SectionPointer remaps site");
}
