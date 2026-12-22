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

/// Reserved positive attribute IDs pinned for Level-0 core ECRS components (`AT-Core`, `AT-Id`, IDs 1..37; IDs 38..63 reserved).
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
	frameLayout = 22, /// Target-keyed per-function frame size, alignment, and callee-saved registers (`FrameLayout_τ`, `REG-Phys`).
	stackOffset = 23, /// Target-keyed per-allocation signed frame offset (`StackOffset_τ`, `REG-Phys`).
	syntaxNode = 24, /// Lossless CST node aligned with `libparse` (`SyntaxNode`, `I-Language`).
	syntaxChildren = 25, /// Ordered child CST node entities (`SyntaxChildren`, `I-Language`).
	syntaxParent = 26, /// Enclosing parent CST node entity (`SyntaxParent`, `I-Language`).
	syntaxTokens = 27, /// Document-level flat token and trivia stream (`SyntaxTokens`, `I-Language`).
	syntaxDiagnostic = 28, /// Syntax diagnostic attached to a CST node (`SyntaxDiagnostic`, `I-Language`).
	aliasScope = 29, /// Alias analysis scope and domain handle (`AliasScope`, `AT-Core`).
	noAlias = 30, /// Non-aliasing pointer or scope marker (`NoAlias`, `AT-Core`).
	tbaaType = 31, /// Type-based alias analysis node (`TbaaType`, `AT-Core`).
	pointerProvenance = 32, /// Pointer allocation origin provenance (`PointerProvenance`, `AT-Core`).
	gcRoot = 33, /// Garbage-collected root binding classification (`GcRoot`, `AT-Core`).
	gcSafepoint = 34, /// Target-keyed GC safepoint statepoint metadata (`GcSafepoint_τ`, `AT-Core`).
	unwindLsda = 35, /// Target-keyed exception landing pad and action metadata (`UnwindLsda_τ`, `AT-Core`).
	abi = 36, /// Calling-convention ABI namespace override (`AbiOverride`, `ABI-Override`, `AT-Core`).
	mangler = 37, /// Symbol mangler hook or unmangled override (`ManglerOverride`, `SYM-Mangle`, `AT-Core`).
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
	ulong value = 0; /// Positive unique attribute id (`1..35` are pinned core IDs, `36..63` reserved, `64+` user attributes).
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

/// Symbol linkage binding for `LinkerMetadata` (`O-Visibility`, `O-Linker`, `AT-Inherit`, `AT-Core` ID 19).
enum LinkerBinding : ubyte {
	default_ = 0, /// Unset linkage (inherits enclosing binding; resolves to ordinary linkage derived from `Flags.Export`).
	weak = 1, /// Weak linkage (`STB_WEAK`).
	strong = 2, /// Explicit strong linkage overriding an inherited `weak` binding.
}

/// Symbol visibility override for `LinkerMetadata` (`O-Visibility`, `O-Linker`, `AT-Inherit`, `AT-Core` ID 19).
enum LinkerVisibility : ubyte {
	default_ = 0, /// Unset visibility (inherits enclosing visibility; resolves to `STV_DEFAULT`).
	hidden = 1, /// Hidden visibility (`STV_HIDDEN`).
	protected_ = 2, /// Protected visibility (`STV_PROTECTED`).
	explicitDefault = 3, /// Explicit `STV_DEFAULT` overriding an inherited `hidden` or `protected_` visibility.
}

/// Linker visibility, binding, COMDAT group, symbol version, init priority, custom section, alias target, and used retention metadata (`O-Visibility`, `O-Linker`, `AT-Core` ID 19).
struct LinkerMetadata {
	doir.core.strings.StringId sectionGroup = doir.core.strings.unnamed; /// Optional COMDAT section group name.
	doir.core.strings.StringId symbolVersion = doir.core.strings.unnamed; /// Optional ELF symbol version tag.
	doir.core.strings.StringId sectionName = doir.core.strings.unnamed; /// Optional custom output section name from `compiler.sections.make`.
	doir.core.strings.StringId aliasTarget = doir.core.strings.unnamed; /// Optional target symbol name for symbol alias emission (`std.symbols.set_alias`).
	int initializationPriority = 0; /// Priority for `.init_array` / `.fini_array` ordering (0 = unset).
	LinkerBinding binding = LinkerBinding.default_; /// Symbol binding.
	LinkerVisibility visibility = LinkerVisibility.default_; /// Symbol visibility.
	ubyte isUsed = 0; /// Non-zero when retained against dead-symbol stripping (`std.symbols.mark_used`).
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


// --- CST and shared middleware schemas (AT-Core IDs 24..33) ------------------

/// CST node category aligned 1-to-1 with `libparse`'s `parse.cst.NodeKind` (`AT-Core` ID 24).
enum SyntaxNodeKind : ubyte {
	rule = 0, /// Non-terminal syntax rule node.
	token = 1, /// Lexical leaf token node.
	trivia = 2, /// Whitespace or comment leaf preserved verbatim.
	error = 3, /// Unexpected source bytes wrapped during error recovery.
	missing = 4, /// Zero-width synthetic node marking an omitted expected token.
}

/// CST node payload mirrored 1-to-1 with `libparse`'s `parse.cst.SyntaxNode` (`AT-Core` ID 24, `I-Language`).
struct SyntaxNode {
	size_t startByte = 0; /// Absolute UTF-8 start byte offset (`endByte = startByte + byteLength`).
	uint byteLength = 0; /// Exact UTF-8 byte width covered by this subtree.
	uint firstToken = 0; /// First index in the document root's `SyntaxTokens` covered by this subtree.
	uint tokenCount = 0; /// Number of contiguous token entries covered by this subtree.
	uint ruleId = uint.max; /// Grammar rule id, or `uint.max` when unnamed.
	ushort tokenKind = ushort.max; /// Explicit leaf token kind, or `ushort.max`.
	SyntaxNodeKind kind = SyntaxNodeKind.rule; /// Node category.
	ubyte flags = 0; /// Bitmask of `libparse` `NodeFlag` bits (`1=hasError, 2=hasTrivia, 4=delimited, 8=recovered`).
}

/// Ordered child CST node entities of an internal CST node (`AT-Core` ID 25, `E-Remap`).
struct SyntaxChildren {
	mixin ecrs.relation.Relates;
}

/// Enclosing parent CST node entity of a non-root CST node (`AT-Core` ID 26, `E-Remap`).
struct SyntaxParent {
	mixin ecrs.relation.Relates!"parent";
}

/// One 16-byte leaf token, trivia, error, or missing record matching `libparse`'s `TokenEntry` (`AT-Core` ID 27).
struct SyntaxTokenEntry {
	uint startByte = 0; /// Absolute UTF-8 start byte offset.
	uint byteLength = 0; /// Exact UTF-8 byte width of this leaf.
	uint ruleId = uint.max; /// Producing rule id, or `uint.max`.
	ushort tokenKind = ushort.max; /// Explicit leaf token kind, or `ushort.max`.
	SyntaxNodeKind kind = SyntaxNodeKind.token; /// Leaf category.
	ubyte flags = 0; /// `NodeFlag` bitmask.
}

/// Contiguous leaf-token and trivia stream stored on a document root entity (`AT-Core` ID 27, `I-Language`).
struct SyntaxTokens {
	fp.dynarray.DynamicArray!SyntaxTokenEntry tokens; /// Ordered token entries covering the document; owned.

	/// Releases owned `tokens` when the component is removed or the store is freed.
	///
	/// Examples:
	/// ---
	/// SyntaxTokens stream;
	/// stream.finalize();
	/// assert(stream.tokens.isNull);
	/// ---
	void finalize() @nogc nothrow {
		fp.dynarray.free(tokens);
	}

	/// Encodes `self` into `out_` for `ecrs.serialization`.
	///
	/// Params:
	///   self = Token stream component to encode.
	///   out_ = Output byte buffer.
	///
	/// Returns: True on success, or false on allocation refusal.
	///
	/// Examples:
	/// ---
	/// static import fp.dynarray;
	/// SyntaxTokens stream, decoded;
	/// scope(exit) stream.finalize();
	/// scope(exit) decoded.finalize();
	/// assert(fp.dynarray.pushBack(stream.tokens, SyntaxTokenEntry(0, 3, 1, 2, SyntaxNodeKind.token, 0)));
	/// fp.dynarray.DynamicArray!ubyte bytes;
	/// scope(exit) fp.dynarray.free(bytes);
	/// assert(SyntaxTokens.serialize(stream, bytes));
	/// const(ubyte)[] raw = fp.dynarray.slice(bytes);
	/// assert(SyntaxTokens.deserialize(decoded, raw));
	/// assert(raw.length == 0);
	/// assert(fp.dynarray.size(decoded.tokens) == 1);
	/// ---
	static bool serialize(const ref SyntaxTokens self, ref fp.dynarray.DynamicArray!ubyte out_) @trusted @nogc nothrow {
		auto items = fp.dynarray.slice(self.tokens);
		immutable ulong count = items.length;
		if (!fp.dynarray.concatenate(out_, (cast(const(ubyte)*) &count)[0 .. count.sizeof])) return false;
		if (count == 0) return true;
		return fp.dynarray.concatenate(out_, (cast(const(ubyte)*) items.ptr)[0 .. cast(size_t) count * SyntaxTokenEntry.sizeof]);
	}

	/// Decodes `self` from `data`, advancing `data` past the consumed bytes.
	///
	/// Params:
	///   self = Empty token stream component to populate.
	///   data = Input byte slice advanced past the decoded bytes.
	///
	/// Returns: True on success, or false if `data` is malformed or allocation fails.
	///
	/// Examples:
	/// ---
	/// SyntaxTokens decoded;
	/// static immutable ubyte[2] truncated = [1, 0];
	/// const(ubyte)[] data = truncated[];
	/// assert(!SyntaxTokens.deserialize(decoded, data));
	/// assert(decoded.tokens.isNull);
	/// ---
	static bool deserialize(ref SyntaxTokens self, ref const(ubyte)[] data) @trusted @nogc nothrow {
		ulong count;
		if (data.length < count.sizeof) return false;
		fp.lifecycle.copy((cast(ubyte*) &count)[0 .. count.sizeof], data[0 .. count.sizeof]);
		auto rest = data[count.sizeof .. $];
		if (count > rest.length / SyntaxTokenEntry.sizeof) return false;
		immutable bytes = cast(size_t) count * SyntaxTokenEntry.sizeof;
		if (count > 0) {
			if (fp.dynarray.growToSize(self.tokens, cast(size_t) count) is null) return false;
			fp.lifecycle.copy((cast(ubyte*) self.tokens.ptr)[0 .. bytes], rest[0 .. bytes]);
		}
		data = rest[bytes .. $];
		return true;
	}
}

/// Syntax diagnostic payload mirrored from `libparse` (`AT-Core` ID 28, `I-Language`, `E-Remap`).
struct SyntaxDiagnostic {
	mixin ecrs.relation.Relates!"targetNode";
	size_t startByte = 0; /// Inclusive primary byte offset.
	size_t endByte = 0; /// Exclusive primary byte offset.
	doir.core.strings.StringId code = doir.core.strings.unnamed; /// Short diagnostic code.
	doir.core.strings.StringId message = doir.core.strings.unnamed; /// Human-readable diagnostic headline.
	doir.core.strings.StringId expected = doir.core.strings.unnamed; /// Expected token or rule description.
	uint failureLabel = uint.max; /// Labeled failure id, or `uint.max`.
	ubyte severity = 2; /// Severity (`0=info, 1=warning, 2=error`).
}

/// Verbatim source text and file origin attached to a CST root entity for Level-0 `syntax_text` and `set_source_span` (`I-Language`, `AT-Source`).
struct SyntaxSource {
	doir.core.strings.StringId file = doir.core.strings.unnamed; /// Interned source file path.
	doir.core.strings.StringId text = doir.core.strings.unnamed; /// Interned verbatim UTF-8 source text.
	uint baseByteOffset = 0; /// Starting byte offset in the enclosing file (non-zero for embedded `language "..." { ... }` blocks).
	uint baseLine = 1; /// 1-based starting line number in `file`.
	uint baseColumn = 1; /// 1-based starting column number on `baseLine`.
}

/// Alias analysis scope metadata attached to a memory access or pointer (`AT-Core` ID 29, `E-Remap`).
struct AliasScope {
	mixin ecrs.relation.Relates!"domain";
	ulong scopeId = 0; /// Scope identifier within `domain`.
}

/// Non-aliasing annotation attached to a pointer binding or memory access (`AT-Core` ID 30, `E-Remap`).
struct NoAlias {
	mixin ecrs.relation.Relates!"scopeEntity";
}

/// Type-based alias analysis hierarchy node attached to a type or memory access (`AT-Core` ID 31, `E-Remap`).
struct TbaaType {
	mixin ecrs.relation.Relates!"parentType";
	doir.core.strings.StringId tag = doir.core.strings.unnamed; /// Interned TBAA type descriptor name.
	ulong offsetBytes = 0; /// Byte offset inside `parentType` for struct-path TBAA.
	ubyte isConst = 0; /// Non-zero when the access targets immutable storage.
}

/// Pointer allocation origin classification for `PointerProvenance` (`AT-Core` ID 32).
enum PointerProvenanceKind : ubyte {
	unknown = 0, /// Unclassified or externally supplied pointer provenance.
	stack = 1, /// Derived from a stack frame allocation (`std.stack.allocate`).
	static_ = 2, /// Derived from static or global storage (`MEM-Static`).
	heap = 3, /// Derived from dynamic heap allocation (`MEM-Heap`).
	parameter = 4, /// Derived from a function parameter pointer.
	derived = 5, /// Derived via pointer arithmetic or field projection from `origin`.
}

/// Pointer provenance metadata attached to a pointer binding (`AT-Core` ID 32, `E-Remap`).
struct PointerProvenance {
	mixin ecrs.relation.Relates!"origin";
	PointerProvenanceKind kind = PointerProvenanceKind.unknown; /// Allocation origin category.
}

/// Garbage-collected root classification for `GcRoot` (`AT-Core` ID 33).
enum GcRootKind : ubyte {
	exactPointer = 0, /// Base pointer to a GC-managed object header.
	interiorPointer = 1, /// Pointer into the interior of a GC-managed object.
	derivedPointer = 2, /// Derived pointer whose base is carried by `metadata`.
}

/// Garbage-collected root annotation attached to a local, parameter, or stack slot (`AT-Core` ID 33, `E-Remap`).
struct GcRoot {
	mixin ecrs.relation.Relates!"metadata";
	GcRootKind kind = GcRootKind.exactPointer; /// GC root classification.
}

/// Calling-convention ABI namespace override attached to a namespace, function, prototype, or function type (`ABI-Override`, `ABI-Ptr`, `AT-Core` ID 36, `E-Remap`).
/// Setting `abiNamespace` to `ecrs.registry.invalidEntity` explicitly resets to the target default ABI, blocking inheritance from enclosing namespaces.
struct AbiOverride {
	mixin ecrs.relation.Relates!"abiNamespace";
}

/// Symbol mangling override mode for `ManglerOverride` (`SYM-Mangle`, `AT-Core` ID 37).
enum ManglerMode : ubyte {
	unmangled = 0, /// Emit the declaration's plain `Name` without calling any inherited mangler hook.
	hook = 1, /// Invoke `mangler` (a comptime function or a namespace exporting `mangle`) during symbol placement.
}

/// Symbol mangler override attached to a namespace or declaration (`SYM-Mangle`, `AT-Core` ID 37, `E-Remap`).
struct ManglerOverride {
	mixin ecrs.relation.Relates!"mangler";
	ManglerMode mode = ManglerMode.unmangled; /// Whether to invoke `mangler` or reset to unmangled plain names.
}

/// Marker component on a user-defined attribute type enabling lexical `Parent`-chain inheritance via `has_effective` / `get_effective` (`AT-Inherit`).
struct InheritableAttribute {}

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
	static assert(ecrs.registry.hasRemapEntities!SyntaxChildren, "SyntaxChildren must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!SyntaxParent, "SyntaxParent must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!SyntaxDiagnostic, "SyntaxDiagnostic must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AliasScope, "AliasScope must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!NoAlias, "NoAlias must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!TbaaType, "TbaaType must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PointerProvenance, "PointerProvenance must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!GcRoot, "GcRoot must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AbiOverride, "AbiOverride must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ManglerOverride, "ManglerOverride must have remapEntities");
	static assert(ecrs.registry.hasSerialize!Library, "Library must have serialize hooks");
	static assert(ecrs.registry.hasSerialize!StaticSlot, "StaticSlot must have serialize hooks");
	static assert(ecrs.registry.hasSerialize!SyntaxTokens, "SyntaxTokens must have serialize hooks");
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
	immutable abiEnt = doir.core.testing.addEntity(store);
	immutable manglerEnt = doir.core.testing.addEntity(store);
	doir.core.testing.addComponent!Library(store, lib) = Library([site]);
	doir.core.testing.addComponent!ImportedFrom(store, routine) = ImportedFrom([lib, site]);
	doir.core.testing.addComponent!StaticSlot(store, slot) = StaticSlot([moved, site], StaticRole.readOnly, 4, 1);
	doir.core.testing.addComponent!SectionPointer(store, secPtr) = SectionPointer([site], 2, 16);
	doir.core.testing.addComponent!ExceptionPersonality(store, personality) = ExceptionPersonality([site]);
	doir.core.testing.addComponent!AbiOverride(store, abiEnt) = AbiOverride([site]);
	doir.core.testing.addComponent!ManglerOverride(store, manglerEnt) = ManglerOverride([site], ManglerMode.hook);
	assert(ecrs.context.removeEntity(store, spareTwo), "removes spare entity");
	assert(ecrs.context.compact(store), "compacts store with new metadata components");
	assert(ecrs.context.getComponent!Library(store, cast(ecrs.registry.EntityId) (lib - 1)).site == site - 1, "Library remaps site");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).library == lib - 1, "ImportedFrom remaps library");
	assert(ecrs.context.getComponent!ImportedFrom(store, cast(ecrs.registry.EntityId) (routine - 1)).site == site - 1, "ImportedFrom remaps site");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).type == moved, "StaticSlot keeps unmoved type");
	assert(ecrs.context.getComponent!StaticSlot(store, cast(ecrs.registry.EntityId) (slot - 1)).site == site - 1, "StaticSlot remaps site");
	assert(ecrs.context.getComponent!SectionPointer(store, cast(ecrs.registry.EntityId) (secPtr - 1)).site == site - 1, "SectionPointer remaps site");
	assert(ecrs.context.getComponent!ExceptionPersonality(store, cast(ecrs.registry.EntityId) (personality - 1)).personalityFunction == site - 1, "ExceptionPersonality remaps personalityFunction");
	assert(ecrs.context.getComponent!AbiOverride(store, cast(ecrs.registry.EntityId) (abiEnt - 1)).abiNamespace == site - 1, "AbiOverride remaps abiNamespace");
	assert(ecrs.context.getComponent!ManglerOverride(store, cast(ecrs.registry.EntityId) (manglerEnt - 1)).mangler == site - 1, "ManglerOverride remaps mangler");
	assert(ecrs.context.getComponent!ManglerOverride(store, cast(ecrs.registry.EntityId) (manglerEnt - 1)).mode == ManglerMode.hook, "ManglerOverride preserves mode");
}
