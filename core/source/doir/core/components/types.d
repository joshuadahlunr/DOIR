/// The components that describe a type, symbol, or pinned Level-0 core metadata (`doir.spec.md` Part II §1, `AT-Core`).
/// Every one holding an entity id mixes in `ecrs.relation.Relates` (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable u8 = ecrs.context.addEntity(store), p = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!PointerInformation(store, p) = PointerInformation([u8], 4, PointerKind.array);
/// assert(ecrs.context.getComponent!PointerInformation(store, p).pointee == u8);
/// ---
module doir.core.components.types;

static import doir.core.components.semantics;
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

/// What kind of indirection or fixed-width element container `PointerInformation` describes (`M-Ctor`, `SIMD-Vector`, `AT-Core` ID 9).
enum PointerKind : ubyte {
	pointer = 0, /// Pointer type (`std.types.pointer`, `compiler.pointer`).
	array = 1, /// Fixed-length array type (`std.types.array`, including zero-length arrays).
	functionPointer = 2, /// Function pointer type (`std.types.function_pointer`).
	vector = 3, /// Fixed-width SIMD vector type (`std.types.vector`, `SIMD-Vector`).
}

/// A pointer, array, function-pointer, or SIMD vector type: `⟨kind, pointee, elementCount⟩` (`M-Ctor`, `SIMD-Vector`, `AT-Core` ID 9).
struct PointerInformation {
	mixin ecrs.relation.Relates!"pointee";
	ulong elementCount = 0; /// Element or lane count (0 for pointers and function pointers).
	PointerKind kind = PointerKind.pointer; /// Container or indirection kind.
}

/// Reserved positive attribute IDs pinned for Level-0 core ECRS components (`AT-Core`, `AT-Id`, IDs 1..21; IDs 22..63 reserved).
enum CoreAttributeId : ulong {
	location = 1, /// Source span (`Location` / `std.meta.source_location.location`).
	flags = 2, /// 64-bit declaration/type flag mask (`Flags` / `FrozenFlags`).
	name = 3, /// Interned declaration identifier (`Name`).
	symbolName = 4, /// ABI symbol name (`SymbolName`).
	parent = 5, /// Enclosing scope/block entity (`Parent`).
	block = 6, /// Ordered child declarations (`Block`).
	typeOf = 7, /// Target-keyed declaration type (`TypeOf_τ`).
	typeDefinition = 8, /// Type size, alignment, stride, and unique discriminator (`TypeDefinition`).
	pointerInformation = 9, /// Pointer, array, function-pointer, or vector metadata (`PointerInformation`).
	callInformation = 10, /// Resolved callee and argument count (`Call` + `FunctionInputs`).
	functionSignature = 11, /// Parameter count and return type (`FunctionInputs` + `FunctionReturn`).
	comptimeValue = 12, /// Target-keyed folded comptime value (`Comptime_τ`).
	loweredFrom = 13, /// Flat-lowering source provenance (`LoweredFrom`).
	effectEdge = 14, /// Flat-lowering effect ordering chain (`EffectEdge`).
	extraSuccessor = 15, /// Out-of-band CFG successor labels (`ExtraSuccessor`, `CFG-Edge`).
	physicalRegister = 16, /// Target-keyed assigned hardware register or spill slot (`PhysicalReg_τ`).
	codeSpan = 17, /// Target-keyed emitted section and byte range (`CodeSpan_τ`).
	blockPasses = 18, /// Per-block optimization pass schedule (`BlockPasses`, `OPT-Block`).
	linkerMetadata = 19, /// Symbol linkage, visibility, COMDAT group, version, and init priority (`LinkerMetadata`).
	exceptionPersonality = 20, /// Unwind CIE personality function (`ExceptionPersonality`).
	fieldLayout = 21, /// Target-keyed aggregate field bit offset (`FieldLayout_τ`, `S-Field`).
}

/// First auto-allocated attribute ID for user-defined attributes (`AT-Id`, `AT-Core`; IDs 1..63 are reserved).
enum ulong firstUserAttributeId = 64;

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

/// Which object section holds a static storage slot (`MEM-Static`, `MEM-String`, `MEM-TLS`).
enum StaticRole : ubyte {
	zero, /// Zero-initialized writable static storage (`object.zero`).
	data, /// Initialized writable static storage (`object.data`).
	readOnly, /// Initialized read-only static storage (`object.read_only`).
	threadLocal, /// Per-thread writable storage (`object.thread_local_data` / `object.thread_local_zero`, `MEM-TLS`).
}

/// One pointer or symbol relocation stored inside a `StaticSlot`'s initial data (`MEM-Static`, `O-Reloc`).
struct StaticRelocation {
	mixin ecrs.relation.Relates!"target";
	ulong offset = 0; /// Byte offset inside the owning `StaticSlot` payload.
	long addend = 0; /// Signed byte offset added to `target`'s runtime address.
	ulong widthBytes = 8; /// Relocation field width in bytes (`4` or `8`).
}

/// Static storage allocated by `std.static.allocate`, `allocate_read_only`, or `allocate_thread_local` (`MEM-Static`, `MEM-String`, `MEM-TLS`).
struct StaticSlot {
	mixin ecrs.relation.Relates!("type", "site") SlotRel;
	StaticRole role = StaticRole.zero; /// Which object section holds this slot.
	ulong sizeBytes = 0; /// Storage size in bytes (at least 1).
	ulong alignBytes = 1; /// Required alignment in bytes (power of two).
	fp.dynarray.DynamicArray!ubyte bytes; /// Initial byte payload for `data` or `readOnly` slots; owned.
	fp.dynarray.DynamicArray!StaticRelocation relocations; /// Pointer relocations stored in this slot; owned.

	/// Rewrites `type`, `site`, and every relocation target after store compaction (`E-Remap`).
	///
	/// Params:
	///   self = Static slot to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// StaticSlot slot;
	/// slot.type = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// StaticSlot.remapEntities(slot, remap[]);
	/// assert(slot.type == 3);
	/// ---
	static void remapEntities(ref StaticSlot self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		SlotRel.remapEntities(self, remap);
		foreach (ref reloc; fp.dynarray.slice(self.relocations))
			StaticRelocation.remapEntities(reloc, remap);
	}

	/// Releases `bytes` and `relocations` when the component is removed or the store is freed.
	///
	/// Examples:
	/// ---
	/// StaticSlot slot;
	/// slot.finalize();
	/// assert(slot.bytes.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(bytes);
		fp.dynarray.free(relocations);
	}

	/// Encodes `self` (`type`, `site`, metadata, initial `bytes`, and `relocations`) into `out_` for `ecrs.serialization`.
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
	/// assert(fp.dynarray.pushBack(slot.relocations, StaticRelocation([9], 0, 4, 8)));
	/// fp.dynarray.DynamicArray!ubyte encoded;
	/// scope(exit) fp.dynarray.free(encoded);
	/// assert(StaticSlot.serialize(slot, encoded));
	/// const(ubyte)[] raw = fp.dynarray.slice(encoded);
	/// assert(StaticSlot.deserialize(decoded, raw));
	/// assert(raw.length == 0);
	/// assert(decoded.type == 2);
	/// assert(decoded.site == 3);
	/// assert(decoded.bytes[1] == 0xCD);
	/// assert(fp.dynarray.size(decoded.relocations) == 1);
	/// assert(decoded.relocations[0].target == 9);
	/// assert(decoded.relocations[0].addend == 4);
	/// ---
	static bool serialize(const ref StaticSlot self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow {
		auto payload = fp.dynarray.slice(self.bytes);
		auto relocs = fp.dynarray.slice(self.relocations);
		immutable ulong count = payload.length;
		immutable ulong relocCount = relocs.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) self.related.ptr)[0 .. self.related.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.role)[0 .. self.role.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.sizeBytes)[0 .. self.sizeBytes.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &self.alignBytes)[0 .. self.alignBytes.sizeof])) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		if (count != 0 && !fp.dynarray.concatenate(out_, payload)) return false;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &relocCount)[0 .. relocCount.sizeof])) return false;
		foreach (ref reloc; relocs) {
			if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) reloc.related.ptr)[0 .. reloc.related.sizeof])) return false;
			if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &reloc.offset)[0 .. reloc.offset.sizeof])) return false;
			if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &reloc.addend)[0 .. reloc.addend.sizeof])) return false;
			if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &reloc.widthBytes)[0 .. reloc.widthBytes.sizeof])) return false;
		}
		return true;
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
			rest = rest[cast(size_t) count .. $];
		}
		if (rest.length < ulong.sizeof) {
			self.finalize();
			return false;
		}
		ulong relocCount;
		fp.lifecycle.copy((cast(ubyte*) &relocCount)[0 .. relocCount.sizeof], rest[0 .. relocCount.sizeof]);
		rest = rest[relocCount.sizeof .. $];
		enum relocBytes = StaticRelocation.related.sizeof + ulong.sizeof + long.sizeof + ulong.sizeof;
		if (relocCount > rest.length / relocBytes) {
			self.finalize();
			return false;
		}
		if (relocCount > 0) {
			if (fp.dynarray.growToSize(self.relocations, cast(size_t) relocCount) is null) {
				self.finalize();
				return false;
			}
			foreach (i; 0 .. cast(size_t) relocCount) {
				auto item = &self.relocations[i];
				fp.lifecycle.copy((cast(ubyte*) item.related.ptr)[0 .. item.related.sizeof], rest[0 .. item.related.sizeof]);
				rest = rest[item.related.sizeof .. $];
				fp.lifecycle.copy((cast(ubyte*) &item.offset)[0 .. item.offset.sizeof], rest[0 .. item.offset.sizeof]);
				rest = rest[item.offset.sizeof .. $];
				fp.lifecycle.copy((cast(ubyte*) &item.addend)[0 .. item.addend.sizeof], rest[0 .. item.addend.sizeof]);
				rest = rest[item.addend.sizeof .. $];
				fp.lifecycle.copy((cast(ubyte*) &item.widthBytes)[0 .. item.widthBytes.sizeof], rest[0 .. item.widthBytes.sizeof]);
				rest = rest[item.widthBytes.sizeof .. $];
			}
		}
		data = rest;
		return true;
	}
}

/// A comptime static pointer to byte `offset` inside object `section`, created by `compiler.sections.pointer_at` (`O-Section`).
struct SectionPointer {
	mixin ecrs.relation.Relates!"site";
	size_t section = 0; /// Target section index in `doir.emission.Emission`.
	ulong offset = 0; /// Byte offset inside the section's contribution.
}

/// Pinned or auto-assigned unique attribute identifier attached to a type entity (`AT-Id`, `AT-Core`, `compiler.attributes.set_attribute_id`).
struct AttributeId {
	ulong value = 0; /// Positive unique attribute id (`1..21` are pinned core IDs, `22..63` reserved, `64+` user attributes).
}

/// Aggregate field bit offset stamped during `S-Field` layout (`AT-Core` ID 21, target-keyed).
struct FieldLayout {
	size_t offsetBits = 0; /// Bit offset of the field within its enclosing aggregate.
}

/// Marker attached to a function bound via `compiler.levels.bind_query` so calls dispatch through the memoized query engine (`Q-Library`, `M-Freeze`).
struct BoundQuery {}

/// Marker attached to a synthetic comptime holder synthesized by `std.functions.bind_arguments` for a bound runtime parameter (`FP-Bind`).
struct BoundParameter {}

/// One memoized `bind_arguments` specialization pairing `source` function, `specialized` result function, and bound comptime `arguments` (`FP-Bind`, `TF-Memo`).
struct BoundSpecializationEntry {
	mixin ecrs.relation.Relates!("source", "specialized") EntityRel;
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) arguments; /// Bound leading comptime arguments in parameter order; owned.

	/// Releases owned `arguments`.
	///
	/// Examples:
	/// ---
	/// BoundSpecializationEntry entry;
	/// entry.finalize();
	/// assert(entry.arguments.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(arguments);
	}

	/// Remaps `source`, `specialized`, and every bound argument entity on store compaction (`E-Remap`).
	///
	/// Params:
	///   self = Entry to remap.
	///   remap = Old-to-new entity mapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// BoundSpecializationEntry entry = BoundSpecializationEntry([1, 2]);
	/// immutable ecrs.registry.EntityId[3] table = [0, 0, 1];
	/// BoundSpecializationEntry.remapEntities(entry, table[]);
	/// assert(entry.source == 0);
	/// assert(entry.specialized == 1);
	/// ---
	static void remapEntities(ref BoundSpecializationEntry self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		EntityRel.remapEntities(self, remap);
		foreach (ref item; fp.dynarray.slice(self.arguments))
			doir.core.components.semantics.Comptime.remapEntities(item, remap);
	}
}

/// Memo table of `bind_arguments` specializations owned by a level root (`FP-Bind`, `TF-Memo`).
struct BoundSpecializations {
	mixin ecrs.relation.RelatesEach!BoundSpecializationEntry;

	/// Releases every memoized entry and its argument list when the component is removed or the store is freed.
	///
	/// Examples:
	/// ---
	/// BoundSpecializations table;
	/// table.finalize();
	/// assert(table.items.isNull);
	/// ---
	void finalize() @nogc nothrow {
		foreach (ref item; fp.dynarray.slice(items)) item.finalize();
		fp.dynarray.free(items);
	}
}

/// Per-block optimization pass schedule attached to a block entity (`OPT-Block`, `AT-Core` ID 18).
struct BlockPasses {
	doir.core.strings.StringId passNames = doir.core.strings.unnamed; /// Interned pass schedule expression.
}

/// Symbol linkage binding for `LinkerMetadata` (`O-Visibility`, `O-Linker`, `AT-Core` ID 19).
enum LinkerBinding : ubyte {
	default_ = 0, /// Ordinary linkage derived from `Flags.Export`.
	weak = 1, /// Weak linkage (`STB_WEAK`).
}

/// Symbol visibility override for `LinkerMetadata` (`O-Visibility`, `O-Linker`, `AT-Core` ID 19).
enum LinkerVisibility : ubyte {
	default_ = 0, /// Default visibility (`STV_DEFAULT`).
	hidden = 1, /// Hidden visibility (`STV_HIDDEN`).
	protected_ = 2, /// Protected visibility (`STV_PROTECTED`).
}

/// Linker visibility, binding, COMDAT group, symbol version, and init priority metadata (`O-Visibility`, `O-Linker`, `AT-Core` ID 19).
struct LinkerMetadata {
	doir.core.strings.StringId sectionGroup = doir.core.strings.unnamed; /// Optional COMDAT section group name.
	doir.core.strings.StringId symbolVersion = doir.core.strings.unnamed; /// Optional ELF symbol version tag.
	int initializationPriority = 0; /// Priority for `.init_array` / `.fini_array` ordering (0 = unset).
	LinkerBinding binding = LinkerBinding.default_; /// Symbol binding.
	LinkerVisibility visibility = LinkerVisibility.default_; /// Symbol visibility.
}

/// Exception personality routine attached to a function for `.eh_frame` CIE emission (`AT-Core` ID 20).
struct ExceptionPersonality {
	mixin ecrs.relation.Relates!"personalityFunction";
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
	static assert(ecrs.registry.hasRemapEntities!PointerInformation, "PointerInformation must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Library, "Library must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ImportedFrom, "ImportedFrom must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!StaticRelocation, "StaticRelocation must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!StaticSlot, "StaticSlot must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!SectionPointer, "SectionPointer must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ExceptionPersonality, "ExceptionPersonality must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!BoundSpecializationEntry, "BoundSpecializationEntry must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!BoundSpecializations, "BoundSpecializations must have remapEntities");
	static assert(ecrs.registry.hasSerialize!Library, "Library must have serialize hooks");
	static assert(ecrs.registry.hasSerialize!StaticSlot, "StaticSlot must have serialize hooks");
}

version(unittest) static import doir.core.testing;

@system unittest { // PointerInformation holds an entity id, which a compaction rewrites (E-Remap)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);

	immutable spare = doir.core.testing.addEntity(store);
	immutable pointee = doir.core.testing.addEntity(store);
	immutable ptr = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!PointerInformation(store, ptr) = PointerInformation([pointee], 0, PointerKind.pointer);
	assert(ecrs.context.removeEntity(store, spare), "ecrs.context.removeEntity(store, spare)");

	assert(ecrs.context.compact(store), "ecrs.context.compact(store)");

	immutable moved = cast(ecrs.registry.EntityId) (ptr - 1);
	assert(ecrs.context.getComponent!PointerInformation(store, moved).pointee == pointee - 1, "PointerInformation remaps pointee");
	assert(ecrs.context.getComponent!PointerInformation(store, moved).elementCount == 0, "PointerInformation preserves elementCount");
	assert(ecrs.context.getComponent!PointerInformation(store, moved).kind == PointerKind.pointer, "PointerInformation preserves kind");

	// Library, ImportedFrom, StaticSlot, SectionPointer, and ExceptionPersonality all remap entity ids under compaction (E-Remap).
	immutable spareTwo = doir.core.testing.addEntity(store);
	immutable site = doir.core.testing.addEntity(store);
	immutable lib = doir.core.testing.addEntity(store);
	immutable routine = doir.core.testing.addEntity(store);
	immutable slot = doir.core.testing.addEntity(store);
	immutable secPtr = doir.core.testing.addEntity(store);
	immutable personality = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Library(store, lib) = Library([site]);
	doir.core.testing.addComponent!ImportedFrom(store, routine) = ImportedFrom([lib, site]);
	doir.core.testing.addComponent!StaticSlot(store, slot) = StaticSlot([moved, site], StaticRole.readOnly, 4, 1);
	doir.core.testing.addComponent!SectionPointer(store, secPtr) = SectionPointer([site], 2, 16);
	doir.core.testing.addComponent!ExceptionPersonality(store, personality) = ExceptionPersonality([site]);
	assert(ecrs.context.removeEntity(store, spareTwo), "removes spare entity");
	assert(ecrs.context.compact(store), "compacts store with new metadata components");
	assert(ecrs.context.getComponent!Library(store, cast(ecrs.registry.EntityId) (lib - 1)).site == site - 1, "Library remaps site");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).library == lib - 1, "ImportedFrom remaps library");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).site == site - 1, "ImportedFrom remaps site");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).type == moved, "StaticSlot keeps unmoved type");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).site == site - 1, "StaticSlot remaps site");
	assert(ecrs.context.getComponent!SectionPointer(store, cast(ecrs.registry.EntityId) (secPtr - 1)).site == site - 1, "SectionPointer remaps site");
	assert(ecrs.context.getComponent!ExceptionPersonality(store, cast(ecrs.registry.EntityId) (personality - 1)).personalityFunction == site - 1, "ExceptionPersonality remaps personalityFunction");
}
