/// Level-0 emission (`roadmap.md` Phase 6): the sections comptime makes and writes into, and the files it asks for, as the full profile's bootstrap builtins (`H-Boot`, `P-Full`).
/// `fold` is the `doir.core.evaluation.Evaluation.builtinHook` that runs `compiler.sections.make`, `emit`, `emit_bytes`, `emit_bits`, `reserve`, `position`, `patch`, `emit_artifact` and `assembler.bit_order` on the `Emission` in `builtinContext`, as the core folds each call in lexical order (`C-Order`).
/// With no backend there is no placement, so each section is one contribution, all the build wrote to it (`O-Fixup`).
/// The builtins a writer reads after placement, relocations and libraries are left pending until `roadmap.md` Phase 9.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// Emission emission;
/// scope(exit) free(emission);
/// assert(fp.dynarray.size(emission.sections) == 0);
/// assert(validateInvariants(emission));
/// ---
module doir.core.emission;

static import diagnose;
static import doir.core.attributes;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:

/// The flag bits of `compiler.sections.make` (`reference/compiler.doir`).
enum SectionFlags : ulong {
	executable = 1, /// The section holds code.
	writable = 2, /// The program may write it.
	zeroFilled = 4, /// It holds a size and no bytes; only `compiler.reserve` writes it (`O-Section`).
}

/// The order `compiler.emit_bits` fills a byte in, as `compiler.assembler.bit_order` declares it (`O-Bits`).
enum BitOrder : ubyte {
	undeclared, /// Nothing declared one; only whole bytes may be written.
	mostSignificantFirst, /// `compiler.assembler.most_significant_first`, as x86 draws its fields.
	leastSignificantFirst, /// `compiler.assembler.least_significant_first`, as ARM and RISC-V lay out a word.
}

/// The relocation encodings of `compiler.relocate` (`reference/compiler.doir`, `O-Reloc`, `MEM-TLS`).
enum RelocationKind : ulong {
	absolute64 = 0, /// 64-bit absolute target address plus signed addend.
	absolute32 = 1, /// 32-bit absolute target address plus signed addend.
	pcRelative32 = 2, /// 32-bit signed displacement from the patch site to the target plus signed addend.
	threadLocalOffset32 = 3, /// 32-bit signed offset from the thread pointer or TLS base (`MEM-TLS`).
	threadLocalIndirectOffset32 = 4, /// 32-bit PC-relative GOT slot for initial-exec TLS (`R_X86_64_GOTTPOFF`).
	gotPcRelative32 = 5, /// 32-bit PC-relative GOT slot for external symbols (`R_X86_64_REX_GOTPCRELX`).
}

/// First relocation kind value available for target-defined ISA relocations (`O-Fixup`); kinds `6..63` are reserved.
enum ulong firstTargetRelocationKind = 64;

/// Resolution outcome returned by a target's `compiler_impl.apply_relocation` hook during `placeSections` (`O-Fixup`).
enum TargetRelocationOutcome : ubyte {
	unresolved, /// Leave the relocation in `PlacedObject.relocations` for `write_object` or `jit_load_memory`.
	resolved, /// Hook patched the section bytes and consumed the relocation.
	failed, /// Hook reported an error or refused allocation.
}

/// Optional callback invoked during `placeSections` to dispatch intra-object target-defined relocations (`kind >= 64`) to `compiler_impl.apply_relocation` (`O-Fixup`).
alias TargetRelocationHook = TargetRelocationOutcome function(
	void* context,
	ref doir.core.evaluation.Evaluation evaluation,
	ref const Relocation reloc,
	ulong targetAddr,
	ulong placeAddr,
	ubyte* sectionBytes,
	size_t sectionSize,
) @nogc nothrow;

/// Outcome returned by a `SymbolManglerHook` callback during `placeSections` (`SYM-Mangle`).
enum SymbolMangleOutcome : ubyte {
	unchanged, /// No mangled name produced; fall back to plain `Name`.
	mangled, /// Callback wrote the mangled symbol name into `outName`.
	failed, /// Callback reported an error or refused allocation.
}

/// Optional callback invoked during `placeSections` to evaluate a pure-DOIR `ManglerOverride` hook for `entity` (`SYM-Mangle`).
alias SymbolManglerHook = SymbolMangleOutcome function(
	void* context,
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId mangler,
	ecrs.registry.EntityId entity,
	ref fp.string.String outName,
) @nogc nothrow;

/// Temporary writable byte overlay exposed to `compiler.patch` and `compiler.sections.{byte_at, size}` while `compiler_impl.apply_relocation` runs (`O-Fixup`).
struct PatchOverlay {
	size_t section = fp.pointer.notFound; /// Section handle currently being relocated.
	ubyte* data = null; /// Writable byte buffer (`PlacedSection.bytes`, `SectionContribution.bytes`, or mapped JIT memory).
	size_t length = 0; /// Valid byte length of `data`.
	bool active = false; /// True while an `apply_relocation` hook invocation is active.
}

/// One relocation recorded against a section or contribution (`O-Reloc`).
struct Relocation {
	mixin ecrs.relation.Relates!("site", "target");
	size_t section; /// Index of the section in `Emission.sections` containing the patch site.
	ulong offset; /// Byte offset inside the contribution (or section after placement) to patch.
	RelocationKind kind; /// Encoding width and addressing mode.
	long addend; /// Signed byte addend added to the target address.
}

/// Emitted byte range recorded for one entity inside a `Contribution` or `PlacedObject` (`AT-Core` ID 17).
struct SpanEntry {
	mixin ecrs.relation.Relates!"entity";
	size_t section; /// Index of the section in `Emission.sections`.
	ulong startOffset; /// Inclusive byte offset inside the contribution (or placed section).
	ulong endOffset; /// Exclusive byte offset inside the contribution (or placed section).
}

/// Isolated bytes written by one function or contribution to a single section (`O-Fixup`).
struct SectionContribution {
	mixin ecrs.relation.Relates!"lastWrite";
	size_t section; /// Index of the section in `Emission.sections`.
	fp.dynarray.DynamicArray!ubyte bytes; /// Whole bytes written to `section`; owned.
	ulong reserved; /// Reserved bytes when `section` is zero-filled.
	ubyte partial; /// Partial byte being filled by `compiler.emit_bits`.
	ubyte partialBits; /// Number of bits written into `partial`, from 0 to 7.
	bool partialReported; /// Whether an `O-Fixup` diagnostic was already reported for `partial`.
}

/// Everything one query-owned emission unit wrote: isolated per-section byte buffers, relocations, local label targets, and entity spans (`O-Fixup`, `O-Reloc`, `AT-Core`).
struct Contribution {
	fp.dynarray.DynamicArray!SectionContribution sections; /// Per-section buffers written by this contribution; owned.
	fp.dynarray.DynamicArray!Relocation relocations; /// Relocations emitted against this contribution; owned.
	fp.dynarray.DynamicArray!SpanEntry spans; /// Per-entity emitted byte spans within this contribution; owned.
	fp.dynarray.DynamicArray!SpanEntry localLabels; /// Cross-section local label offsets promoted to placed symbols (`O-Reloc`); owned.

	/// Remaps every entity id held inside `sections`, `relocations`, `spans`, and `localLabels` (`E-Remap`).
	///
	/// Params:
	///   self = Contribution to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// Contribution contribution;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// Contribution.remapEntities(contribution, remap[]);
	/// assert(contribution.sections.isNull);
	/// ---
	static void remapEntities(ref Contribution self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		foreach (ref part; fp.dynarray.slice(self.sections)) SectionContribution.remapEntities(part, remap);
		foreach (ref reloc; fp.dynarray.slice(self.relocations)) Relocation.remapEntities(reloc, remap);
		foreach (ref span; fp.dynarray.slice(self.spans)) SpanEntry.remapEntities(span, remap);
		foreach (ref label; fp.dynarray.slice(self.localLabels)) SpanEntry.remapEntities(label, remap);
	}

	/// Hashes section bytes, relocations, local labels, and spans for `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Contribution to hash.
	/// Returns: 64-bit content hash.
	///
	/// Examples:
	/// ---
	/// Contribution contribution;
	/// assert(Contribution.contentHash(contribution) == Contribution.contentHash(contribution));
	/// ---
	static size_t contentHash(ref const Contribution self) @nogc nothrow {
		ulong hash = fp.algorithms.chainStart;
		foreach (ref part; fp.dynarray.slice(self.sections)) {
			hash = fp.algorithms.combine(hash, part.section);
			hash = fp.algorithms.combine(hash, part.reserved);
			hash = fp.algorithms.combine(hash, fp.algorithms.hashBytes(fp.dynarray.slice(part.bytes)));
		}
		foreach (ref reloc; fp.dynarray.slice(self.relocations)) {
			hash = fp.algorithms.combine(hash, reloc.section);
			hash = fp.algorithms.combine(hash, reloc.offset);
			hash = fp.algorithms.combine(hash, reloc.target);
			hash = fp.algorithms.combine(hash, cast(ulong) reloc.kind);
			hash = fp.algorithms.combine(hash, cast(ulong) reloc.addend);
		}
		foreach (ref span; fp.dynarray.slice(self.spans)) {
			hash = fp.algorithms.combine(hash, span.entity);
			hash = fp.algorithms.combine(hash, span.section);
			hash = fp.algorithms.combine(hash, span.startOffset);
			hash = fp.algorithms.combine(hash, span.endOffset);
		}
		foreach (ref label; fp.dynarray.slice(self.localLabels)) {
			hash = fp.algorithms.combine(hash, label.entity);
			hash = fp.algorithms.combine(hash, label.section);
			hash = fp.algorithms.combine(hash, label.startOffset);
		}
		return cast(size_t) hash;
	}

	/// Compares two contributions for `fp.lifecycle.equal`.
	///
	/// Params:
	///   first = First contribution.
	///   second = Second contribution.
	/// Returns: True when both contributions are identical.
	///
	/// Examples:
	/// ---
	/// Contribution left, right;
	/// assert(Contribution.equal(left, right));
	/// ---
	static bool equal(ref const Contribution first, ref const Contribution second) @nogc nothrow {
		return contributionEqual(first, second);
	}

	/// Releases owned buffers when a memoized query value is evicted or replaced.
	///
	/// Examples:
	/// ---
	/// Contribution contribution;
	/// contribution.finalize();
	/// assert(contribution.sections.isNull);
	/// ---
	void finalize() @nogc nothrow {
		free(this);
	}
}

/// The most bytes one section holds; a write past it is ill-formed rather than an allocation the host cannot make.
enum size_t maxSectionBytes = size_t(1) << 31;

/// A section comptime made, and what has been written to it.
struct Section {
	mixin ecrs.relation.Relates!("made", "lastWrite");
	fp.string.String name; /// Its name as `make` was given it; owned.
	fp.dynarray.DynamicArray!ubyte bytes; /// The whole bytes written, in order; owned, and empty for a zero-filled section.
	ulong flags; /// Its `SectionFlags`.
	ulong alignment; /// Its alignment in bytes, a power of two.
	ulong reserved; /// A zero-filled section's size in bytes.
	ulong fixedAddress; /// Explicit load address set via `compiler.sections.set_address`, if `hasFixedAddress`.
	bool hasFixedAddress; /// True when `compiler.sections.set_address` fixed this section's load address.
	ubyte partial; /// The bits of the byte being filled, placed where the bit order puts them.
	ubyte partialBits; /// How many bits of that byte are written, from 0 to 7.
	bool partialReported; /// Whether a call needing a byte boundary has already reported this partial byte (`O-Fixup`).
}

/// One placed section inside a `PlacedObject`: aligned, joined across contributions, and patched for internal relocations (`O-Section`, `O-Format`).
struct PlacedSection {
	size_t section; /// Handle in `Emission.sections`.
	ulong address; /// Assigned virtual or load address.
	ulong flags; /// Its `SectionFlags`.
	ulong alignment; /// Its alignment in bytes, a power of two.
	ulong contentAlignment = 1; /// Highest alignment in bytes required by placed static slots.
	ulong reserved; /// Placed byte size for a zero-filled section.
	fp.dynarray.DynamicArray!ubyte bytes; /// Placed and internally relocated bytes; owned, empty when zero-filled.
}

/// Native output artifact kind configured by `compiler.build.*` (`O-Build`, `O-Format`).
enum OutputKind : ubyte {
	executable = 0, /// Fixed-address or default executable (`ET_EXEC` / freestanding).
	pieExecutable = 1, /// Position-independent dynamic executable (`ET_DYN` + `PT_INTERP`).
	sharedLibrary = 2, /// Dynamic shared library (`.so` / `.dll` / `.dylib`, `ET_DYN`).
	objectFile = 3, /// Relocatable object file (`.o` / `.obj`, `ET_REL`).
}

/// One symbol in a `PlacedObject`: a defined function, static slot, section pointer, entry point, or dynamic library import (`O-Format`).
struct PlacedSymbol {
	mixin ecrs.relation.Relates!("entity", "loweredRoot");
	fp.string.String name; /// ABI symbol name (`M-SymbolName` or declared name); owned.
	size_t section; /// Defining section handle (0 for imported symbols).
	ulong offset; /// Byte offset inside `section` (0 for imported symbols).
	ulong size; /// Byte length of the symbol's contribution or static slot (0 for imported symbols).
	bool isImported; /// True when bound by `load_from_library` (`FP-Load`).
	bool isExported; /// True when declared `export` at the build root (`O-Visibility`).
	fp.string.String libraryPath; /// Library loader path for imported symbols; owned.
}

/// Resolved direct call target pairing one lowered call statement entity with its `PlacedSymbol` target entity (`O-Format`).
struct PlacedCallTarget {
	mixin ecrs.relation.Relates!("call", "symbol");
}

/// Input pairing one emitted symbol entity with its isolated `Contribution` and detached lowered root for `placeSections`.
struct PlacedContribution {
	ecrs.registry.EntityId symbol = ecrs.registry.invalidEntity; /// Function or entry entity represented by `contribution`.
	const(Contribution)* contribution = null; /// Borrowed isolated contribution emitted for `symbol`, or null for high-level ECRS backends.
	ecrs.registry.EntityId loweredRoot = ecrs.registry.invalidEntity; /// Detached lowered flat-ANF block root of `symbol`, or `invalidEntity`.
}

/// Complete placed object for one target (`roadmap.md` Phase 9): placed sections, symbols, remaining unresolved import relocations, entity code spans, and resolved direct call targets.
struct PlacedObject {
	mixin ecrs.relation.Relates!"entry" EntryRel;
	fp.dynarray.DynamicArray!PlacedSection sections; /// Placed sections in handle order; owned.
	fp.dynarray.DynamicArray!PlacedSymbol symbols; /// Defined and imported symbols; owned.
	fp.dynarray.DynamicArray!Relocation relocations; /// Unresolved relocations (imports) remaining for the format writer; owned.
	fp.dynarray.DynamicArray!SpanEntry spans; /// Placed per-entity byte spans (`CodeSpan` ID 17); owned.
	fp.dynarray.DynamicArray!PlacedCallTarget callTargets; /// Direct lowered call statements resolved to their target symbols; owned.
	bool ok = false; /// True when placement and internal relocation resolution succeeded.

	/// Remaps every entity id held inside `entry`, `symbols`, `relocations`, and `spans` (`E-Remap`).
	///
	/// Params:
	///   self = Placed object to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// PlacedObject placed;
	/// placed.entry = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 5];
	/// PlacedObject.remapEntities(placed, remap[]);
	/// assert(placed.entry == 5);
	/// ---
	static void remapEntities(ref PlacedObject self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		EntryRel.remapEntities(self, remap);
		foreach (ref sym; fp.dynarray.slice(self.symbols)) PlacedSymbol.remapEntities(sym, remap);
		foreach (ref reloc; fp.dynarray.slice(self.relocations)) Relocation.remapEntities(reloc, remap);
		foreach (ref span; fp.dynarray.slice(self.spans)) SpanEntry.remapEntities(span, remap);
		foreach (ref callTarget; fp.dynarray.slice(self.callTargets)) PlacedCallTarget.remapEntities(callTarget, remap);
	}

	/// Hashes placed sections, symbols, relocations, and spans for `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Placed object to hash.
	/// Returns: 64-bit content hash.
	///
	/// Examples:
	/// ---
	/// PlacedObject placed;
	/// assert(PlacedObject.contentHash(placed) == PlacedObject.contentHash(placed));
	/// ---
	static size_t contentHash(ref const PlacedObject self) @nogc nothrow {
		ulong hash = fp.algorithms.chainStart;
		hash = fp.algorithms.combine(hash, self.entry);
		hash = fp.algorithms.combine(hash, self.ok ? 1UL : 0UL);
		foreach (ref sec; fp.dynarray.slice(self.sections)) {
			hash = fp.algorithms.combine(hash, sec.section);
			hash = fp.algorithms.combine(hash, sec.address);
			hash = fp.algorithms.combine(hash, sec.contentAlignment);
			hash = fp.algorithms.combine(hash, sec.reserved);
			hash = fp.algorithms.combine(hash, fp.algorithms.hashBytes(fp.dynarray.slice(sec.bytes)));
		}
		foreach (ref sym; fp.dynarray.slice(self.symbols)) {
			hash = fp.algorithms.combine(hash, sym.entity);
			hash = fp.algorithms.combine(hash, sym.loweredRoot);
			hash = fp.algorithms.combine(hash, sym.section);
			hash = fp.algorithms.combine(hash, sym.offset);
			hash = fp.algorithms.combine(hash, sym.size);
			hash = fp.algorithms.combine(hash, sym.isImported ? 1UL : 0UL);
			hash = fp.algorithms.combine(hash, sym.isExported ? 1UL : 0UL);
			hash = fp.algorithms.combine(hash, fp.algorithms.hashBytes(cast(const(ubyte)[]) fp.string.slice(sym.name)));
		}
		foreach (ref reloc; fp.dynarray.slice(self.relocations)) {
			hash = fp.algorithms.combine(hash, reloc.section);
			hash = fp.algorithms.combine(hash, reloc.offset);
			hash = fp.algorithms.combine(hash, reloc.target);
			hash = fp.algorithms.combine(hash, cast(ulong) reloc.kind);
			hash = fp.algorithms.combine(hash, cast(ulong) reloc.addend);
		}
		foreach (ref span; fp.dynarray.slice(self.spans)) {
			hash = fp.algorithms.combine(hash, span.entity);
			hash = fp.algorithms.combine(hash, span.section);
			hash = fp.algorithms.combine(hash, span.startOffset);
			hash = fp.algorithms.combine(hash, span.endOffset);
		}
		foreach (ref callTarget; fp.dynarray.slice(self.callTargets)) {
			hash = fp.algorithms.combine(hash, callTarget.call);
			hash = fp.algorithms.combine(hash, callTarget.symbol);
		}
		return cast(size_t) hash;
	}

	/// Compares two placed objects byte-for-byte for query early cutoff.
	///
	/// Params:
	///   first = First placed object.
	///   second = Second placed object.
	/// Returns: True when sections, symbols, and relocations are identical.
	///
	/// Examples:
	/// ---
	/// PlacedObject left, right;
	/// assert(PlacedObject.equal(left, right));
	/// ---
	static bool equal(ref const PlacedObject first, ref const PlacedObject second) @nogc nothrow {
		return placedEqual(first, second);
	}

	/// Releases owned buffers when a memoized `PlaceSections` query value is evicted or replaced.
	///
	/// Examples:
	/// ---
	/// PlacedObject placed;
	/// placed.finalize();
	/// assert(placed.sections.isNull);
	/// ---
	void finalize() @nogc nothrow {
		free(this);
	}
}

/// A file the build writes once it succeeds (`O-Artifact`): `section`'s bytes, at `path` under the output directory.
struct Artifact {
	mixin ecrs.relation.Relates!"site";
	fp.string.String path; /// Relative, with no `..` component; owned.
	size_t section; /// The index of the section in `Emission.sections`.
}

/// One thin artifact produced by a slice target of a bundle (`O-Bundle`), exposed through `compiler.artifacts.*` inside `compiler_impl.write_bundle`.
struct ThinArtifact {
	fp.string.String path; /// Relative path emitted by the slice; owned.
	fp.dynarray.DynamicArray!ubyte bytes; /// Complete bytes of the thin artifact; owned.
	size_t slice = 0; /// Zero-based index of the target slice in `compiler.levels.bundle`.
}

/// Whether `placeSections` places all `StaticSlot`s from the store or omits them for single-function standalone JIT images.
enum StaticPlacement : ubyte {
	include, /// Place every `StaticSlot` from `evaluation.store` (full object emission).
	omit, /// Skip `StaticSlot` placement (single-function in-process JIT images).
}

/// What a build's comptime has emitted: its sections, relocations, the files it asked for, thin slice artifacts, and the bit order it declared.
struct Emission {
	mixin ecrs.relation.Relates!"bitOrderSite";
	fp.dynarray.DynamicArray!Section sections; /// Indexed by the handle `make` gave back; owned.
	fp.dynarray.DynamicArray!Artifact artifacts; /// In the order they were asked for; owned.
	fp.dynarray.DynamicArray!ThinArtifact thinArtifacts; /// Thin slice artifacts fed into `compiler_impl.write_bundle` (`O-Bundle`); owned.
	fp.dynarray.DynamicArray!Relocation relocations; /// Relocations emitted directly on sections or appended from contributions; owned.
	Contribution* activeContribution = null; /// Active isolated contribution while `EmitFunction` runs, or null for direct section writes.
	const(PlacedObject)* placed = null; /// Active placed object while `compiler_impl.write_object` runs, or null before placement.
	PatchOverlay patchOverlay; /// Temporary live byte view while `compiler_impl.apply_relocation` patches a section (`O-Fixup`).
	fp.string.String outputPathOverride; /// Output path set by `compiler.build.*`, or empty for the format's default; owned.
	OutputKind outputKind = OutputKind.executable; /// Requested output artifact kind (`O-Build`).
	StaticPlacement staticPlacement = StaticPlacement.include; /// Whether `placeSections` includes store `StaticSlot`s.
	BitOrder bitOrder; /// The order declared at `bitOrderSite`, or `undeclared`.
}

/// Where one section ended when `mark` was taken.
struct SectionEnd {
	size_t bytes; /// Its whole bytes.
	ulong reserved; /// Its zero-filled size.
	ubyte partial; /// Its partial byte.
	ubyte partialBits; /// How many bits of it were written.
	bool partialReported; /// Whether that byte was reported.
}

/// Where everything `Emission` holds ended, so `rewind` can cut back what was written since, as the comptime host does with the code it compiles to run (`roadmap.md` Phase 7d).
struct Mark {
	fp.dynarray.DynamicArray!SectionEnd ends; /// One per section there was, in order; owned.
	size_t artifacts; /// How many artifacts there were.
	size_t relocations; /// How many relocations there were.
}

/// How to fix a write that would grow a section past `maxSectionBytes`.
enum sizeHint = "split the output across more sections, or emit less";

/// How to fix a partial byte left where a whole one is needed.
enum partialByteHint = "write the rest of the byte with `compiler.emit_bits` first, so the section's cursor is at a byte boundary";


// --- lifecycle ---------------------------------------------------------------

/// Frees what `emission` owns, leaving it empty.
///
/// Params:
///   emission = The emission to free.
/// Examples:
/// ---
/// Emission emission;
/// free(emission);
/// assert(emission.sections.isNull);
/// ---
void free(ref Emission emission) {
	foreach (ref section; fp.dynarray.slice(emission.sections)) {
		fp.string.free(section.name);
		fp.dynarray.free(section.bytes);
	}
	foreach (ref artifact; fp.dynarray.slice(emission.artifacts)) fp.string.free(artifact.path);
	foreach (ref thin; fp.dynarray.slice(emission.thinArtifacts)) {
		fp.string.free(thin.path);
		fp.dynarray.free(thin.bytes);
	}
	fp.dynarray.free(emission.sections);
	fp.dynarray.free(emission.artifacts);
	fp.dynarray.free(emission.thinArtifacts);
	fp.dynarray.free(emission.relocations);
	emission.activeContribution = null;
	emission.placed = null;
	fp.string.free(emission.outputPathOverride);
	emission.outputKind = OutputKind.executable;
	emission.bitOrder = BitOrder.undeclared;
}

/// Appends a thin artifact emitted by bundle slice `slice` to `emission.thinArtifacts` (`O-Bundle`).
///
/// Params:
///   emission = Bundle emission receiving the thin artifact.
///   slice = Zero-based slice index in `compiler.levels.bundle`.
///   path = Relative artifact path emitted by the slice.
///   bytes = Complete artifact bytes.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import fp.dynarray;
/// Emission emission;
/// scope(exit) free(emission);
/// immutable ubyte[2] payload = [1, 2];
/// assert(addThinArtifact(emission, 0, "slice.bin", payload[]));
/// assert(fp.dynarray.size(emission.thinArtifacts) == 1);
/// ---
bool addThinArtifact(ref Emission emission, size_t slice, const(char)[] path, const(ubyte)[] bytes) {
	ThinArtifact thin;
	thin.slice = slice;
	const copiedPath = fp.string.clone(path);
	if (copiedPath.isNull && path.length > 0) return false;
	if (!copiedPath.isNull) thin.path = cast(fp.string.String) copiedPath.get;
	if (bytes.length > 0 && !fp.dynarray.concatenate(thin.bytes, bytes)) {
		fp.string.free(thin.path);
		return false;
	}
	if (!fp.dynarray.pushBack(emission.thinArtifacts, thin)) return false;
	return true;
}

/// Copies a raw byte buffer as an emitted artifact at `path` into `destination`, rejecting path collisions (`O-Artifact`, `O-Build`).
///
/// Params:
///   evaluation = Active evaluation for reporting path collisions or allocation refusal.
///   destination = Build-level emission receiving the artifact.
///   site = Declaration entity in `evaluation`'s store requesting the artifact.
///   path = Relative output path (without `..` components).
///   bytes = Complete artifact payload bytes.
///
/// Returns: True on success, false on path collision or refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Emission destination;
/// scope(exit) free(destination);
/// immutable ubyte[2] data = [1, 2];
/// assert(addRawArtifact(evaluation, destination, ecrs.context.addEntity(store), "out.bin", data[]));
/// ---
bool addRawArtifact(ref doir.core.evaluation.Evaluation evaluation, ref Emission destination, ecrs.registry.EntityId site, const(char)[] path, const(ubyte)[] bytes) {
	foreach (ref existing; fp.dynarray.slice(destination.artifacts)) {
		if (fp.string.slice(existing.path) != path) continue;
		auto message = fp.string.joined("O-Artifact: two builds both write `", path, "`, and each file is written once");
		if (message.isNull) {
			evaluation.refused = true;
			return false;
		}
		scope(exit) fp.string.free(message.get);
		const doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([existing.site], "the path is first written here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, fp.string.slice(message.get), "give each output a distinct path", first[]);
		return false;
	}
	Section copiedSec;
	copiedSec.made = site;
	copiedSec.lastWrite = site;
	copiedSec.alignment = 1;
	if (bytes.length > 0 && !fp.dynarray.concatenate(copiedSec.bytes, bytes)) {
		evaluation.refused = true;
		return false;
	}
	immutable newSecIdx = fp.dynarray.size(destination.sections);
	if (!fp.dynarray.pushBack(destination.sections, copiedSec)) {
		evaluation.refused = true;
		return false;
	}
	const copiedPath = fp.string.clone(path);
	if (copiedPath.isNull && path.length > 0) {
		evaluation.refused = true;
		return false;
	}
	Artifact added = Artifact([site], copiedPath.isNull ? fp.string.String.init : cast(fp.string.String) copiedPath.get, newSecIdx);
	if (!fp.dynarray.pushBack(destination.artifacts, added)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

/// Copies every artifact emitted in `source` into `destination`, rejecting cross-target path collisions (`O-Artifact`).
///
/// Params:
///   evaluation = Active evaluation for reporting path collisions.
///   destination = Build-level emission receiving merged artifacts.
///   source = One target's isolated emission.
///
/// Returns: True if every artifact merged without collision or refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Emission merged, source;
/// assert(mergeArtifacts(evaluation, merged, source));
/// ---
bool mergeArtifacts(ref doir.core.evaluation.Evaluation evaluation, ref Emission destination, ref const Emission source) {
	foreach (ref item; fp.dynarray.slice(source.artifacts)) {
		const path = fp.string.slice(item.path);
		foreach (ref existing; fp.dynarray.slice(destination.artifacts)) {
			if (fp.string.slice(existing.path) != path) continue;
			auto message = fp.string.joined("O-Artifact: two targets both write `", path, "`, and each file is written once");
			if (message.isNull) {
				evaluation.refused = true;
				return false;
			}
			scope(exit) fp.string.free(message.get);
			const doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([existing.site], "the path is first written here")];
			cast(void) doir.core.evaluation.report(evaluation, item.site, diagnose.Kind.error, fp.string.slice(message.get), "give each target a distinct output path", first[]);
			return false;
		}
		const srcSec = &source.sections[item.section];
		Section copiedSec;
		copiedSec.made = srcSec.made;
		copiedSec.lastWrite = srcSec.lastWrite;
		copiedSec.flags = srcSec.flags;
		copiedSec.alignment = srcSec.alignment;
		copiedSec.reserved = srcSec.reserved;
		copiedSec.fixedAddress = srcSec.fixedAddress;
		copiedSec.hasFixedAddress = srcSec.hasFixedAddress;
		const nameCopy = fp.string.clone(fp.string.slice(srcSec.name));
		if (nameCopy.isNull && fp.string.size(srcSec.name) > 0) {
			evaluation.refused = true;
			return false;
		}
		if (!nameCopy.isNull) copiedSec.name = cast(fp.string.String) nameCopy.get;
		if (fp.dynarray.size(srcSec.bytes) > 0 && !fp.dynarray.concatenate(copiedSec.bytes, fp.dynarray.slice(srcSec.bytes))) {
			fp.string.free(copiedSec.name);
			evaluation.refused = true;
			return false;
		}
		immutable newIndex = fp.dynarray.size(destination.sections);
		if (!fp.dynarray.pushBack(destination.sections, copiedSec)) {
			evaluation.refused = true;
			return false;
		}
		Artifact copiedArt;
		copiedArt.site = item.site;
		copiedArt.section = newIndex;
		const pathCopy = fp.string.clone(path);
		if (pathCopy.isNull && path.length > 0) {
			evaluation.refused = true;
			return false;
		}
		if (!pathCopy.isNull) copiedArt.path = cast(fp.string.String) pathCopy.get;
		if (!fp.dynarray.pushBack(destination.artifacts, copiedArt)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

/// Frees all sections, symbols, and relocations owned by `placed`, leaving it empty.
///
/// Params:
///   placed = Placed object to release.
/// Examples:
/// ---
/// PlacedObject placed;
/// free(placed);
/// assert(placed.sections.isNull);
/// ---
void free(ref PlacedObject placed) {
	fp.dynarray.free(placed.sections);
	fp.dynarray.free(placed.symbols);
	fp.dynarray.free(placed.relocations);
	fp.dynarray.free(placed.spans);
	fp.dynarray.free(placed.callTargets);
	placed = PlacedObject.init;
}

/// Returns the placed byte size of `section`: `bytes.length` or `reserved` when zero-filled.
///
/// Params:
///   section = Placed section to measure.
/// Returns: Size in bytes.
/// Examples:
/// ---
/// PlacedSection section;
/// section.flags = SectionFlags.zeroFilled;
/// section.reserved = 32;
/// assert(placedSize(section) == 32);
/// ---
ulong placedSize(ref const PlacedSection section) {
	return (section.flags & SectionFlags.zeroFilled) != 0 ? section.reserved : fp.dynarray.size(section.bytes);
}

/// Compares two `PlacedObject` values for structural equality (query early cutoff).
///
/// Params:
///   first = First placed object.
///   second = Second placed object.
/// Returns: True when both objects contain identical sections, symbols, and relocations.
/// Examples:
/// ---
/// PlacedObject left, right;
/// assert(placedEqual(left, right));
/// ---
bool placedEqual(ref const PlacedObject first, ref const PlacedObject second) {
	if (first.ok != second.ok || first.entry != second.entry) return false;
	const leftSec = fp.dynarray.slice(first.sections);
	const rightSec = fp.dynarray.slice(second.sections);
	if (leftSec.length != rightSec.length) return false;
	foreach (i; 0 .. leftSec.length) {
		if (leftSec[i].section != rightSec[i].section || leftSec[i].address != rightSec[i].address
			|| leftSec[i].flags != rightSec[i].flags || leftSec[i].alignment != rightSec[i].alignment
			|| leftSec[i].contentAlignment != rightSec[i].contentAlignment
			|| leftSec[i].reserved != rightSec[i].reserved
			|| fp.dynarray.slice(leftSec[i].bytes) != fp.dynarray.slice(rightSec[i].bytes))
			return false;
	}
	const leftSym = fp.dynarray.slice(first.symbols);
	const rightSym = fp.dynarray.slice(second.symbols);
	if (leftSym.length != rightSym.length) return false;
	foreach (i; 0 .. leftSym.length) {
		if (leftSym[i].entity != rightSym[i].entity || leftSym[i].loweredRoot != rightSym[i].loweredRoot
			|| leftSym[i].section != rightSym[i].section
			|| leftSym[i].offset != rightSym[i].offset || leftSym[i].size != rightSym[i].size
			|| leftSym[i].isImported != rightSym[i].isImported || leftSym[i].isExported != rightSym[i].isExported
			|| fp.string.slice(leftSym[i].name) != fp.string.slice(rightSym[i].name)
			|| fp.string.slice(leftSym[i].libraryPath) != fp.string.slice(rightSym[i].libraryPath))
			return false;
	}
	const leftRel = fp.dynarray.slice(first.relocations);
	const rightRel = fp.dynarray.slice(second.relocations);
	if (leftRel.length != rightRel.length) return false;
	foreach (i; 0 .. leftRel.length)
		if (leftRel[i].section != rightRel[i].section || leftRel[i].offset != rightRel[i].offset
			|| leftRel[i].target != rightRel[i].target || leftRel[i].kind != rightRel[i].kind
			|| leftRel[i].addend != rightRel[i].addend)
			return false;
	return spansEqual(fp.dynarray.slice(first.spans), fp.dynarray.slice(second.spans))
		&& callTargetsEqual(fp.dynarray.slice(first.callTargets), fp.dynarray.slice(second.callTargets));
}

private bool callTargetsEqual(const(PlacedCallTarget)[] left, const(PlacedCallTarget)[] right) {
	if (left.length != right.length) return false;
	foreach (i; 0 .. left.length)
		if (left[i].call != right[i].call || left[i].symbol != right[i].symbol)
			return false;
	return true;
}

private bool spansEqual(const(SpanEntry)[] left, const(SpanEntry)[] right) {
	if (left.length != right.length) return false;
	foreach (i; 0 .. left.length)
		if (left[i].entity != right[i].entity || left[i].section != right[i].section
			|| left[i].startOffset != right[i].startOffset || left[i].endOffset != right[i].endOffset)
			return false;
	return true;
}

/// Joins and aligns comptime sections, `StaticSlot`s, `SectionPointer`s, and per-function `Contribution`s, assigns section addresses, resolves internal relocations, and retains unresolved import relocations (`O-Section`, `O-Reloc`, `O-Format`).
///
/// Params:
///   evaluation = Active evaluation holding the store and strings.
///   emission = Comptime emission holding section descriptors and comptime writes.
///   target = Host target backend root entity (for `object.{read_only,data,zero}` and `machine.byte_order`).
///   entry = Program root entry entity.
///   contributions = Ordered emitted function contributions (entry first).
///   importedCallees = Referenced `ImportedFrom` prototype entities discovered during lowering.
///   output = Output `PlacedObject` populated on success (freed on failure).
///   callTargets = Optional direct lowered call-to-symbol mappings for structured source/IR backends.
///   targetRelocHook = Optional callback invoking `compiler_impl.apply_relocation` for intra-object kinds `>= 64` (`O-Fixup`).
///   targetRelocContext = Opaque context forwarded to `targetRelocHook`.
///   symbolManglerHook = Optional callback evaluating pure-DOIR `ManglerOverride` hooks during symbol placement (`SYM-Mangle`).
///   symbolManglerContext = Opaque context forwarded to `symbolManglerHook`.
///
/// Returns: True if placement and internal relocation resolution succeeded, false on error or refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Emission emission;
/// PlacedObject placed;
/// scope(exit) free(placed);
/// immutable root = ecrs.context.addEntity(store);
/// assert(placeSections(evaluation, emission, root, root, null, null, placed));
/// assert(placed.ok);
/// ---
bool placeSections(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ecrs.registry.EntityId target, ecrs.registry.EntityId entry, const(PlacedContribution)[] contributions, const(ecrs.registry.EntityId)[] importedCallees, ref PlacedObject output, const(PlacedCallTarget)[] callTargets = null, TargetRelocationHook targetRelocHook = null, void* targetRelocContext = null, SymbolManglerHook symbolManglerHook = null, void* symbolManglerContext = null) {
	free(output);
	output.entry = entry;
	MangleDispatch mangle = MangleDispatch(symbolManglerHook, symbolManglerContext);
	fp.dynarray.DynamicArray!Relocation pendingRelocs;
	scope(exit) fp.dynarray.free(pendingRelocs);
	if (!seedPlacedSections(evaluation, emission, output, pendingRelocs)) return abortPlacement(output);
	if (!placeSectionPointers(evaluation, mangle, output)) return abortPlacement(output);
	if (!placeContributions(evaluation, emission, target, contributions, mangle, output, pendingRelocs)) return abortPlacement(output);
	if (emission.staticPlacement == StaticPlacement.include && !placeStaticSlots(evaluation, emission, target, mangle, output, pendingRelocs)) return abortPlacement(output);
	if (!placeAliasSymbols(evaluation, mangle, output)) return abortPlacement(output);
	if (!placeImportedSymbols(evaluation, importedCallees, fp.dynarray.slice(pendingRelocs), mangle, output)) return abortPlacement(output);
	if (callTargets.length != 0 && !fp.dynarray.concatenate(output.callTargets, callTargets)) {
		evaluation.refused = true;
		return abortPlacement(output);
	}
	immutable zeroSec = findObjectSection(evaluation, emission, target, "zero");
	immutable tlsZeroSec = findObjectSection(evaluation, emission, target, "thread_local_zero");
	immutable customSectionAlign = targetObjectInteger(evaluation, target, "section_page_alignment", 1);
	assignSectionAddresses(emission, output, customSectionAlign, zeroSec, tlsZeroSec);
	RelocationContext context;
	context.bigEndian = targetByteOrder(evaluation, target) != 0;
	context.codeSection = findObjectSection(evaluation, emission, target, "code");
	context.tlsDataSection = findObjectSection(evaluation, emission, target, "thread_local_data");
	context.tlsZeroSection = tlsZeroSec;
	context.tlsNegativeOffset = targetObjectInteger(evaluation, target, "tls_negative_offset", 1) != 0;
	context.keepAllRelocations = emission.outputKind == OutputKind.objectFile || targetObjectInteger(evaluation, target, "relocatable", 0) != 0;
	context.keepDataAbsRelocations = emission.outputKind == OutputKind.pieExecutable
		|| emission.outputKind == OutputKind.sharedLibrary
		|| targetObjectInteger(evaluation, target, "dynamic_imports", 0) != 0
		|| targetObjectInteger(evaluation, target, "keep_data_relocations", 0) != 0;
	context.allowUnboundExternal = context.keepAllRelocations || emission.outputKind == OutputKind.sharedLibrary;
	context.targetRelocHook = targetRelocHook;
	context.targetRelocContext = targetRelocContext;
	if (!resolveRelocations(evaluation, fp.dynarray.slice(pendingRelocs), context, output)) return abortPlacement(output);
	output.ok = true;
	return true;
}

/// Copies the placed bytes and reserved sizes of `placed` back into `emission`'s corresponding sections so direct artifact emission (such as `format.flat.doir`) and `sections.copy` read the placed image.
///
/// Params:
///   emission = Target emission to synchronize.
///   placed = Finished placed object.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// Emission emission;
/// PlacedObject placed;
/// assert(syncPlacedSections(emission, placed));
/// ---
bool syncPlacedSections(ref Emission emission, ref const PlacedObject placed) {
	foreach (ref placedSec; fp.dynarray.slice(placed.sections)) {
		if (placedSec.section >= fp.dynarray.size(emission.sections)) continue;
		auto section = &emission.sections[placedSec.section];
		section.partial = 0;
		section.partialBits = 0;
		section.partialReported = false;
		if ((section.flags & SectionFlags.zeroFilled) != 0) {
			section.reserved = placedSec.reserved;
			fp.dynarray.clear(section.bytes);
		} else {
			fp.dynarray.clear(section.bytes);
			if (!fp.dynarray.concatenate(section.bytes, fp.dynarray.slice(placedSec.bytes))) return false;
		}
	}
	return true;
}

/// Records or merges an emitted byte span `[startOffset, endOffset)` in `section` for `entity` inside `contribution` (`AT-Core` ID 17).
///
/// Params:
///   contribution = Isolated contribution receiving the span.
///   entity = Entity that emitted bytes in `[startOffset, endOffset)`.
///   section = Target section handle.
///   startOffset = Inclusive starting byte offset within the contribution.
///   endOffset = Exclusive ending byte offset within the contribution.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// Contribution contribution;
/// scope(exit) free(contribution);
/// assert(recordSpan(contribution, ecrs.registry.EntityId(3), 0, 4, 12));
/// assert(recordSpan(contribution, ecrs.registry.EntityId(3), 0, 12, 20));
/// assert(fp.dynarray.size(contribution.spans) == 1);
/// assert(contribution.spans[0].startOffset == 4);
/// assert(contribution.spans[0].endOffset == 20);
/// ---
bool recordSpan(ref Contribution contribution, ecrs.registry.EntityId entity, size_t section, ulong startOffset, ulong endOffset) {
	if (entity == ecrs.registry.invalidEntity || endOffset <= startOffset) return true;
	foreach (ref existing; fp.dynarray.slice(contribution.spans)) {
		if (existing.entity != entity || existing.section != section) continue;
		if (startOffset < existing.startOffset) existing.startOffset = startOffset;
		if (endOffset > existing.endOffset) existing.endOffset = endOffset;
		return true;
	}
	return fp.dynarray.pushBack(contribution.spans, SpanEntry([entity], section, startOffset, endOffset));
}

/// Records a zero-length byte offset span (`startOffset == endOffset`) for a placed label entity inside `contribution` (`AT-Core`, `B-Defer`).
///
/// Params:
///   contribution = Isolated contribution receiving the label span.
///   label = Placed local label entity.
///   section = Target section handle holding the label.
///   offset = Byte offset of the label within `section`.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// Contribution contribution;
/// scope(exit) free(contribution);
/// assert(recordLabelSpan(contribution, ecrs.registry.EntityId(9), 0, 12));
/// assert(fp.dynarray.size(contribution.spans) == 1);
/// assert(contribution.spans[0].startOffset == 12);
/// assert(contribution.spans[0].endOffset == 12);
/// ---
bool recordLabelSpan(ref Contribution contribution, ecrs.registry.EntityId label, size_t section, ulong offset) {
	if (label == ecrs.registry.invalidEntity) return true;
	foreach (ref existing; fp.dynarray.slice(contribution.spans)) {
		if (existing.entity != label || existing.section != section) continue;
		existing.startOffset = offset;
		existing.endOffset = offset;
		return true;
	}
	return fp.dynarray.pushBack(contribution.spans, SpanEntry([label], section, offset, offset));
}

/// Stamps target-keyed `CodeSpan` components (pinned core attribute ID 17) onto every entity recorded in `placed.spans` (`AT-Core`).
///
/// Params:
///   evaluation = Active evaluation owning the entity store.
///   placed = Placed object whose adjusted entity spans to stamp.
///   targetIndex = Per-target component index.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.components.lowering;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// PlacedObject placed;
/// scope(exit) free(placed);
/// assert(fp.dynarray.pushBack(placed.spans, SpanEntry([entity], 0, 8, 24)));
/// assert(stampCodeSpans(evaluation, placed, 0));
/// const stamped = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.CodeSpan)(store, entity, 0);
/// assert(stamped !is null);
/// assert(stamped.startOffset == 8);
/// assert(stamped.endOffset == 24);
/// ---
bool stampCodeSpans(ref doir.core.evaluation.Evaluation evaluation, ref const PlacedObject placed, size_t targetIndex) {
	auto store = evaluation.store;
	foreach (ref span; fp.dynarray.slice(placed.spans)) {
		if (span.entity == ecrs.registry.invalidEntity) continue;
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.CodeSpan)(*store, span.entity, targetIndex, doir.core.components.lowering.CodeSpan(span.section, span.startOffset, span.endOffset))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

/// Records a cross-section local label symbol inside `contribution` so `placeSections` resolves relocations targeting it (`O-Reloc`).
///
/// Params:
///   contribution = Isolated contribution owning the local label.
///   label = Placed local label entity.
///   section = Section handle holding the placed label.
///   byteOffset = Byte offset of the label within `section`.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// Contribution contribution;
/// scope(exit) free(contribution);
/// assert(recordLocalLabel(contribution, ecrs.registry.EntityId(5), 0, 16));
/// assert(fp.dynarray.size(contribution.localLabels) == 1);
/// ---
bool recordLocalLabel(ref Contribution contribution, ecrs.registry.EntityId label, size_t section, ulong byteOffset) {
	if (label == ecrs.registry.invalidEntity) return true;
	foreach (ref existing; fp.dynarray.slice(contribution.localLabels))
		if (existing.entity == label) return true;
	return fp.dynarray.pushBack(contribution.localLabels, SpanEntry([label], section, byteOffset, byteOffset));
}

/// Frees every section buffer, relocation list, local label list, and span list owned by `contribution`, leaving it empty.
///
/// Params:
///   contribution = The contribution to free.
/// Examples:
/// ---
/// Contribution contribution;
/// free(contribution);
/// assert(contribution.sections.isNull);
/// ---
void free(ref Contribution contribution) {
	foreach (ref part; fp.dynarray.slice(contribution.sections)) fp.dynarray.free(part.bytes);
	fp.dynarray.free(contribution.sections);
	fp.dynarray.free(contribution.relocations);
	fp.dynarray.free(contribution.spans);
	fp.dynarray.free(contribution.localLabels);
	contribution = Contribution.init;
}

/// Compares two contributions byte-for-byte and relocation-for-relocation for query early cutoff.
///
/// Params:
///   first = First contribution.
///   second = Second contribution.
///
/// Returns: True if both contributions wrote identical section bytes, reserved sizes, and relocations.
/// Examples:
/// ---
/// Contribution left;
/// Contribution right;
/// assert(contributionEqual(left, right));
/// ---
bool contributionEqual(ref const Contribution first, ref const Contribution second) {
	const leftParts = fp.dynarray.slice(first.sections);
	const rightParts = fp.dynarray.slice(second.sections);
	if (leftParts.length != rightParts.length) return false;
	foreach (i; 0 .. leftParts.length) {
		if (leftParts[i].section != rightParts[i].section || leftParts[i].reserved != rightParts[i].reserved
			|| leftParts[i].partial != rightParts[i].partial || leftParts[i].partialBits != rightParts[i].partialBits)
			return false;
		if (fp.dynarray.slice(leftParts[i].bytes) != fp.dynarray.slice(rightParts[i].bytes)) return false;
	}
	const leftRelocs = fp.dynarray.slice(first.relocations);
	const rightRelocs = fp.dynarray.slice(second.relocations);
	if (leftRelocs.length != rightRelocs.length) return false;
	foreach (i; 0 .. leftRelocs.length)
		if (leftRelocs[i].section != rightRelocs[i].section || leftRelocs[i].offset != rightRelocs[i].offset
			|| leftRelocs[i].target != rightRelocs[i].target || leftRelocs[i].kind != rightRelocs[i].kind
			|| leftRelocs[i].addend != rightRelocs[i].addend)
			return false;
	return spansEqual(fp.dynarray.slice(first.spans), fp.dynarray.slice(second.spans))
		&& spansEqual(fp.dynarray.slice(first.localLabels), fp.dynarray.slice(second.localLabels));
}

/// Appends every byte buffer and relocation in `contribution` onto `emission`'s sections, adjusting relocation offsets by each section's starting size.
///
/// Params:
///   emission = Target emission receiving the contribution.
///   contribution = Finished contribution to append.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// Emission emission;
/// Contribution empty;
/// assert(appendContribution(emission, empty));
/// ---
bool appendContribution(ref Emission emission, ref const Contribution contribution) {
	foreach (ref part; fp.dynarray.slice(contribution.sections)) {
		assert(part.section < fp.dynarray.size(emission.sections), "contribution targets a valid section");
		assert(part.partialBits == 0, "finished contribution ends at a byte boundary");
		auto section = &emission.sections[part.section];
		immutable startOffset = size(*section);
		if ((section.flags & SectionFlags.zeroFilled) != 0) section.reserved += part.reserved;
		else if (!fp.dynarray.concatenate(section.bytes, fp.dynarray.slice(part.bytes))) return false;
		foreach (ref reloc; fp.dynarray.slice(contribution.relocations)) {
			if (reloc.section != part.section) continue;
			Relocation adjusted = reloc;
			adjusted.offset += startOffset;
			if (!fp.dynarray.pushBack(emission.relocations, adjusted)) return false;
		}
	}
	return true;
}

/// Reports any section buffer in `contribution` left inside a partial byte (`O-Fixup`).
///
/// Params:
///   evaluation = Active evaluation receiving diagnostics.
///   emission = Emission owning section metadata.
///   contribution = Contribution whose buffers to check.
///
/// Returns: True if every buffer in `contribution` ends at a byte boundary.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Emission emission;
/// Contribution contribution;
/// assert(finishContribution(evaluation, emission, contribution));
/// ---
bool finishContribution(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ref const Contribution contribution) {
	bool whole = true;
	foreach (ref part; fp.dynarray.slice(contribution.sections)) {
		if (part.partialBits == 0) continue;
		whole = false;
		if (part.partialReported) continue;
		const section = &emission.sections[part.section];
		auto message = fp.string.joined("O-Fixup: section `", section.name, "` ends inside a byte, ", 8 - part.partialBits, " of its bits still missing");
		if (message.isNull) {
			evaluation.refused = true;
			return false;
		}
		scope(exit) fp.string.free(message.get);
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([section.made], "the section is made here")];
		cast(void) doir.core.evaluation.report(evaluation, part.lastWrite, diagnose.Kind.error, fp.string.slice(message.get), partialByteHint, made[]);
	}
	return whole;
}


/// Takes a `Mark` of where `emission` ends now.
///
/// Params:
///   emission = The emission.
///   mark = Where the mark goes; `rewind` frees it.
///
/// Returns: False if an allocation was refused, leaving `mark` empty.
/// Examples:
/// ---
/// Emission emission;
/// scope(exit) free(emission);
/// Mark mark;
/// assert(take(emission, mark));
/// rewind(emission, mark);
/// assert(validateInvariants(emission));
/// ---
bool take(ref const Emission emission, ref Mark mark) {
	mark.artifacts = fp.dynarray.size(emission.artifacts);
	mark.relocations = fp.dynarray.size(emission.relocations);
	foreach (ref section; fp.dynarray.slice(emission.sections))
		if (!fp.dynarray.pushBack(mark.ends, SectionEnd(fp.dynarray.size(section.bytes), section.reserved, section.partial, section.partialBits, section.partialReported))) {
			fp.dynarray.free(mark.ends);
			return false;
		}
	return true;
}

/// Cuts `emission` back to `mark`: what was written to each section since is dropped, and the sections and artifacts made since are freed; then frees `mark`.
///
/// Params:
///   emission = The emission `mark` was taken of.
///   mark = The mark.
/// Examples:
/// ---
/// Emission emission;
/// scope(exit) free(emission);
/// Mark mark;
/// assert(take(emission, mark));
/// rewind(emission, mark);
/// assert(mark.ends.isNull);
/// ---
void rewind(ref Emission emission, ref Mark mark) {
	immutable kept = fp.dynarray.size(mark.ends);
	assert(kept <= fp.dynarray.size(emission.sections), "a mark of this emission");
	assert(mark.artifacts <= fp.dynarray.size(emission.artifacts), "a mark of this emission's artifacts");
	foreach (ref section; fp.dynarray.slice(emission.sections)[kept .. $]) {
		fp.string.free(section.name);
		fp.dynarray.free(section.bytes);
	}
	cast(void) fp.dynarray.resize(emission.sections, kept); // shrinking allocates nothing
	foreach (ref artifact; fp.dynarray.slice(emission.artifacts)[mark.artifacts .. $]) fp.string.free(artifact.path);
	cast(void) fp.dynarray.resize(emission.artifacts, mark.artifacts);
	assert(mark.relocations <= fp.dynarray.size(emission.relocations), "a mark of this emission's relocations");
	cast(void) fp.dynarray.resize(emission.relocations, mark.relocations);
	foreach (i, ref end; fp.dynarray.slice(mark.ends)) {
		auto section = &emission.sections[i];
		assert(end.bytes <= fp.dynarray.size(section.bytes), "a section only grows");
		cast(void) fp.dynarray.resize(section.bytes, end.bytes);
		section.reserved = end.reserved;
		section.partial = end.partial;
		section.partialBits = end.partialBits;
		section.partialReported = end.partialReported;
	}
	fp.dynarray.free(mark.ends);
	assert(validateInvariants(emission), "a rewound emission is consistent");
}


// --- folding -----------------------------------------------------------------

/// Folds a call of a level-0 output builtin, the `doir.core.evaluation.Evaluation.builtinHook` of the full profile: `host` is the evaluation, whose `builtinContext` is the `Emission`, and `prototype` the builtin.
/// A builtin this phase does not run leaves the call pending, with the reason.
/// Returns `HookResult.failed` for an ill-formed call, reported at `call`, and on a refused allocation, which sets the evaluation's `refused`.
///
/// Params:
///   host = The `doir.core.evaluation.Evaluation` folding the call.
///   site = The declaration being folded.
///   call = The declaration holding the call.
///   prototype = The builtin's declaration.
///   arguments = The call's written arguments, as comptime values.
///   count = How many there are.
///   result = Where the call's value goes.
///
/// Returns: How the call went.
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// Emission emission;
/// scope(exit) free(emission);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// evaluation.builtinContext = &emission;
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(fold(&evaluation, call, call, ecrs.context.addEntity(store), null, 0, &result) == doir.core.host.HookResult.pending);
/// ---
extern(C) doir.core.host.HookResult fold(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	assert(evaluation !is null, "folding with no evaluation");
	assert(site != ecrs.registry.invalidEntity, "folding for no declaration");
	assert(evaluation.builtinContext !is null, "folding with no emission");
	assert(result !is null, "folding with nowhere for the value");

	return foldWith(*evaluation, *cast(Emission*) evaluation.builtinContext, call, prototype, arguments[0 .. count], result);
}

/// `fold` with the emission given rather than read from the evaluation's `builtinContext`, for a hook that folds other builtins too and passes the output builtins on.
///
/// Params:
///   evaluation = The evaluation folding the call.
///   emission = What the build emitted so far.
///   call = The declaration holding the call.
///   prototype = The builtin's declaration.
///   arguments = The call's written arguments, as comptime values.
///   result = Where the call's value goes.
///
/// Returns: How the call went.
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// Emission emission;
/// scope(exit) free(emission);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(foldWith(evaluation, emission, call, ecrs.context.addEntity(store), null, &result) == doir.core.host.HookResult.pending);
/// ---
doir.core.host.HookResult foldWith(ref doir.core.evaluation.Evaluation evaluation, ref Emission emission, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] arguments, doir.core.components.semantics.Comptime* result) {
	assert(call != ecrs.registry.invalidEntity, "folding for no declaration");
	assert(result !is null, "folding with nowhere for the value");

	immutable count = arguments.length;
	char[128] buffer;
	immutable builtin = builtinOf(doir.core.profile.builtinPath(evaluation, prototype, buffer));
	if (builtin == Builtin.none || count != arities[builtin]) {
		doir.core.evaluation.pending(evaluation, call, "this compiler builtin reads placed sections, relocates or loads a library, which roadmap.md Phase 9 implements");
		return doir.core.host.HookResult.pending;
	}
	auto state = Fold(&evaluation, &emission, call, arguments, result);
	result.related = [typeOf(evaluation, call)];
	result.kind = doir.core.components.semantics.ComptimeKind.integer;
	final switch (builtin) {
		case Builtin.none: assert(false, "an unknown builtin is pending above");
		case Builtin.make: return make(state);
		case Builtin.emit, Builtin.emitBytes, Builtin.emitBits, Builtin.reserve: return write(state, builtin);
		case Builtin.position, Builtin.patch: return fixup(state, builtin);
		case Builtin.emitArtifact: return emitArtifact(state);
		case Builtin.bitOrder: return declareBitOrder(state);
		case Builtin.copy: return copy(state);
		case Builtin.pointerAt: return pointerAt(state);
		case Builtin.relocate: return relocate(state);
		case Builtin.setAddress: return setAddress(state);
		case Builtin.sectionsCount, Builtin.sectionsAt, Builtin.sectionsName, Builtin.sectionsFlags, Builtin.sectionsAddress, Builtin.sectionsSize, Builtin.sectionsContentAlignment, Builtin.sectionsByteAt:
			return foldSectionQuery(state, builtin);
		case Builtin.symbolsCount, Builtin.symbolsAt, Builtin.symbolsName, Builtin.symbolsSection, Builtin.symbolsOffset, Builtin.symbolsSize, Builtin.symbolsIsImported, Builtin.symbolsIsExported, Builtin.symbolsLibraryPath, Builtin.symbolsLibraryPathCount, Builtin.symbolsLibraryPathAt, Builtin.symbolsEntry, Builtin.symbolsLoweredBody, Builtin.symbolsCallTarget:
			return foldSymbolQuery(state, builtin);
		case Builtin.buildOutputKind, Builtin.buildOutputPath:
			return foldBuildOutputQuery(state, builtin);
		case Builtin.relocationsCount, Builtin.relocationsSection, Builtin.relocationsOffset, Builtin.relocationsKind, Builtin.relocationsAddend, Builtin.relocationsTarget:
			return foldRelocationQuery(state, builtin);
		case Builtin.artifactsCount, Builtin.artifactsSize, Builtin.artifactsSlice, Builtin.artifactsPath, Builtin.artifactsByteAt, Builtin.artifactsCopy:
			return foldArtifactQuery(state, builtin);
	}
}

/// Fast-path `compiler.emit(section, byte)` bypassing builtin-name lookup when invoked by Mizu-compiled machine encoders (`O-Bits`).
package(doir.core) doir.core.host.HookResult fastEmitByte(ref doir.core.evaluation.Evaluation evaluation, ref Emission emission, ecrs.registry.EntityId call, ulong sectionHandle, ulong value, ref ulong outBits) {
	if (sectionHandle < fp.dynarray.size(emission.sections)) {
		const index = cast(size_t) sectionHandle;
		const section = &emission.sections[index];
		if ((section.flags & SectionFlags.zeroFilled) == 0 && emission.activeContribution !is null) {
			foreach (ref part; fp.dynarray.slice(emission.activeContribution.sections)) {
				if (part.section != index) continue;
				if (part.partialBits == 0 && fp.dynarray.size(part.bytes) < maxSectionBytes) {
					if (!fp.dynarray.pushBack(part.bytes, cast(ubyte) value)) {
						evaluation.refused = true;
						return doir.core.host.HookResult.failed;
					}
					part.partialReported = false;
					part.related[0] = call;
					outBits = value & 0xFF;
					return doir.core.host.HookResult.done;
				}
				break;
			}
		}
	}
	doir.core.components.semantics.Comptime[2] arguments = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	auto state = Fold(&evaluation, &emission, call, arguments[], &result);
	immutable status = write(state, Builtin.emit);
	outBits = result.bits;
	return status;
}

/// Fast-path `compiler.emit_bits(section, value, count)` bypassing builtin-name lookup when invoked by Mizu-compiled machine encoders (`O-Bits`).
package(doir.core) doir.core.host.HookResult fastEmitBits(ref doir.core.evaluation.Evaluation evaluation, ref Emission emission, ecrs.registry.EntityId call, ulong sectionHandle, ulong value, ulong bitCount, ref ulong outBits) {
	doir.core.components.semantics.Comptime[3] arguments = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], bitCount, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	auto state = Fold(&evaluation, &emission, call, arguments[], &result);
	immutable status = write(state, Builtin.emitBits);
	outBits = result.bits;
	return status;
}

/// Fast-path `compiler.position(section)` bypassing builtin-name lookup when invoked by Mizu-compiled machine encoders (`O-Fixup`).
package(doir.core) doir.core.host.HookResult fastPosition(ref doir.core.evaluation.Evaluation evaluation, ref Emission emission, ecrs.registry.EntityId call, ulong sectionHandle, ref ulong outBits) {
	doir.core.components.semantics.Comptime[1] arguments = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	auto state = Fold(&evaluation, &emission, call, arguments[], &result);
	immutable status = fixup(state, Builtin.position);
	outBits = result.bits;
	return status;
}

/// Fast-path `compiler.patch(section, offset, byte)` bypassing builtin-name lookup when invoked by Mizu-compiled machine encoders (`O-Fixup`).
package(doir.core) doir.core.host.HookResult fastPatch(ref doir.core.evaluation.Evaluation evaluation, ref Emission emission, ecrs.registry.EntityId call, ulong sectionHandle, ulong offset, ulong value, ref ulong outBits) {
	doir.core.components.semantics.Comptime[3] arguments = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], offset, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	auto state = Fold(&evaluation, &emission, call, arguments[], &result);
	immutable status = fixup(state, Builtin.patch);
	outBits = result.bits;
	return status;
}

/// Reports every section the build left with a partial byte, at the write that left it (`O-Fixup`), since the end of a contribution is at a byte boundary; one a call already reported is not reported again.
/// Returns false if any was reported, or a report was refused, which sets the evaluation's `refused`.
///
/// Params:
///   evaluation = The evaluation the build ran.
///   emission = What it emitted.
///
/// Returns: True if every section ends at a byte boundary.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Emission emission;
/// assert(finishContributions(evaluation, emission));
/// ---
bool finishContributions(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission) {
	assert(validateInvariants(emission), "emission invariants hold before finishing");

	bool whole = true;
	foreach (ref section; fp.dynarray.slice(emission.sections)) {
		if (section.partialBits == 0) continue;
		whole = false;
		if (section.partialReported) continue;
		auto message = fp.string.joined("O-Fixup: section `", section.name, "` ends inside a byte, ", 8 - section.partialBits, " of its bits still missing");
		if (message.isNull) {
			evaluation.refused = true;
			return false;
		}
		scope(exit) fp.string.free(message.get);
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([section.made], "the section is made here")];
		cast(void) doir.core.evaluation.report(evaluation, section.lastWrite, diagnose.Kind.error, fp.string.slice(message.get), partialByteHint, made[]); // a refusal sets `refused`
	}
	return whole;
}


// --- queries -----------------------------------------------------------------

/// The whole bytes written to `section`, in order; empty for a zero-filled section, whose file is `size` zeros.
///
/// Params:
///   section = The section.
///
/// Returns: The bytes written to it.
/// Examples:
/// ---
/// Section section;
/// assert(contents(section).length == 0);
/// ---
const(ubyte)[] contents(ref const Section section) {
	return fp.dynarray.slice(section.bytes);
}

/// The size of `section` in bytes: its whole bytes written, or its reserved size if it is zero-filled.
///
/// Params:
///   section = The section.
///
/// Returns: Its size in bytes.
/// Examples:
/// ---
/// Section section;
/// section.flags = SectionFlags.zeroFilled;
/// section.reserved = 64;
/// assert(size(section) == 64);
/// ---
ulong size(ref const Section section) {
	return (section.flags & SectionFlags.zeroFilled) != 0 ? section.reserved : fp.dynarray.size(section.bytes);
}

/// Whether `emission` is consistent: every section's alignment a power of two, a zero-filled one holding no bytes, a partial byte under 8 bits, and every artifact naming a section.
///
/// Params:
///   emission = The emission.
///
/// Returns: True if it is consistent.
/// Examples:
/// ---
/// Emission emission;
/// assert(validateInvariants(emission));
/// ---
bool validateInvariants(ref const Emission emission) {
	bool ok = true;
	foreach (ref section; fp.dynarray.slice(emission.sections)) {
		ok = ok && section.alignment != 0 && (section.alignment & (section.alignment - 1)) == 0;
		ok = ok && section.partialBits < 8;
		ok = ok && ((section.flags & SectionFlags.zeroFilled) == 0 || fp.dynarray.size(section.bytes) == 0);
		ok = ok && size(section) <= maxSectionBytes;
	}
	foreach (ref artifact; fp.dynarray.slice(emission.artifacts)) ok = ok && artifact.section < fp.dynarray.size(emission.sections) && !artifact.path.isNull;
	return ok;
}


// --- helpers -----------------------------------------------------------------

private enum Builtin : ubyte {
	none,
	make,
	emit,
	emitBytes,
	emitBits,
	reserve,
	position,
	patch,
	emitArtifact,
	bitOrder,
	copy,
	pointerAt,
	relocate,
	setAddress,
	sectionsCount,
	sectionsAt,
	sectionsName,
	sectionsFlags,
	sectionsAddress,
	sectionsSize,
	sectionsContentAlignment,
	sectionsByteAt,
	symbolsCount,
	symbolsAt,
	symbolsName,
	symbolsSection,
	symbolsOffset,
	symbolsSize,
	symbolsIsImported,
	symbolsIsExported,
	symbolsLibraryPath,
	symbolsLibraryPathCount,
	symbolsLibraryPathAt,
	symbolsEntry,
	symbolsLoweredBody,
	symbolsCallTarget,
	buildOutputKind,
	buildOutputPath,
	relocationsCount,
	relocationsSection,
	relocationsOffset,
	relocationsKind,
	relocationsAddend,
	relocationsTarget,
	artifactsCount,
	artifactsSize,
	artifactsSlice,
	artifactsPath,
	artifactsByteAt,
	artifactsCopy,
}

private static immutable string[Builtin.max + 1] builtinNames = [
	"", "sections.make", "emit", "emit_bytes", "emit_bits", "reserve", "position", "patch", "emit_artifact",
	"assembler.bit_order", "sections.copy", "sections.pointer_at", "relocate", "sections.set_address",
	"sections.count", "sections.at", "sections.name", "sections.flags", "sections.address", "sections.size", "sections.content_alignment", "sections.byte_at",
	"symbols.count", "symbols.at", "symbols.name", "symbols.section", "symbols.offset", "symbols.size", "symbols.is_imported", "symbols.is_exported", "symbols.library_path", "symbols.library_path_count", "symbols.library_path_at", "symbols.entry", "symbols.lowered_body", "symbols.call_target",
	"build.output_kind", "build.output_path",
	"relocations.count", "relocations.section", "relocations.offset", "relocations.kind", "relocations.addend", "relocations.target",
	"artifacts.count", "artifacts.size", "artifacts.slice", "artifacts.path", "artifacts.byte_at", "artifacts.copy",
];

// How many arguments each builtin takes, as `reference/compiler.doir` declares it.
private static immutable size_t[Builtin.max + 1] arities = [
	0, 3, 2, 2, 3, 2, 1, 3, 2,
	1, 2, 2, 5, 2,
	0, 1, 1, 1, 1, 1, 1, 2,
	0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 0, 1, 1,
	0, 0,
	0, 1, 1, 1, 1, 1,
	0, 1, 1, 1, 2, 2,
];

// What a call being folded works on.
private struct Fold {
	doir.core.evaluation.Evaluation* evaluation;
	Emission* emission;
	ecrs.registry.EntityId call;
	const(doir.core.components.semantics.Comptime)[] arguments;
	doir.core.components.semantics.Comptime* result;
}

private Builtin builtinOf(const(char)[] path) {
	foreach (i, name; builtinNames)
		if (i != 0 && name == path) return cast(Builtin) i;
	return Builtin.none;
}

// The type `call` is declared with, so its value carries it as a number does.
private ecrs.registry.EntityId typeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call) {
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
	return type is null ? ecrs.registry.invalidEntity : type.type;
}

// Reports the call as ill-formed; always `failed`.
private doir.core.host.HookResult reject(ref Fold fold, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	cast(void) doir.core.evaluation.report(*fold.evaluation, fold.call, diagnose.Kind.error, message, hint, related); // a refusal sets `refused`
	return doir.core.host.HookResult.failed;
}

// As `reject`, with a message joined from `pieces`.
private doir.core.host.HookResult rejectJoined(Args...)(ref Fold fold, const(char)[] hint, const(doir.core.diagnostics.Related)[] related, Args pieces) {
	auto message = fp.string.joined(pieces);
	if (message.isNull) return refuse(fold);
	scope(exit) fp.string.free(message.get);
	return reject(fold, fp.string.slice(message.get), hint, related);
}

private doir.core.host.HookResult refuse(ref Fold fold) {
	fold.evaluation.refused = true;
	return doir.core.host.HookResult.failed;
}

private doir.core.host.HookResult done(ref Fold fold, ulong value) {
	fold.result.bits = value;
	return doir.core.host.HookResult.done;
}

// The integer argument `i`; null if it is not one.
private std.typecons.Nullable!ulong integerAt(ref Fold fold, size_t i) {
	const argument = fold.arguments[i];
	if (argument.kind != doir.core.components.semantics.ComptimeKind.integer) return typeof(return).init;
	return typeof(return)(argument.bits);
}

// The text of string argument `i`; null if it is not a string (empty strings return a non-null zero-length slice).
private const(char)[] bytesAt(ref Fold fold, size_t i) {
	static immutable char[1] emptyText = ['\0'];
	const argument = fold.arguments[i];
	if (argument.kind != doir.core.components.semantics.ComptimeKind.bytes || fold.evaluation.strings is null) return null;
	immutable id = doir.core.strings.StringId(cast(uint) argument.bits);
	if (id == doir.core.strings.unnamed) return emptyText[0 .. 0];
	const text = doir.core.strings.text(*fold.evaluation.strings, id);
	return text.length == 0 ? emptyText[0 .. 0] : text;
}

// The section argument `i` names; null, reported, if it names none.
private Section* sectionAt(ref Fold fold, size_t i) {
	const handle = integerAt(fold, i);
	if (!handle.isNull && handle.get < fp.dynarray.size(fold.emission.sections)) return &fold.emission.sections[cast(size_t) handle.get];
	cast(void) reject(fold, "O-Section: this argument is not a section `compiler.sections.make` made", "pass a section made by `compiler.sections.make`");
	return null;
}

// `compiler.sections.make(name, flags, alignment)`: a fresh section, its handle the call's value (O-Section).
private doir.core.host.HookResult make(ref Fold fold) {
	const name = bytesAt(fold, 0);
	const flags = integerAt(fold, 1), alignment = integerAt(fold, 2);
	if (name is null || flags.isNull || alignment.isNull) return reject(fold, "O-Section: a section is made from a name, flags and an alignment", "pass a string, a `compiler.sections` flag word and an alignment in bytes");
	if (alignment.get == 0 || (alignment.get & (alignment.get - 1)) != 0) return rejectJoined(fold, "give an alignment that is a power of two, such as 1, 8 or 16", null, "O-Section: a section's alignment must be a power of two, and ", alignment.get, " is not");
	Section section;
	section.made = fold.call;
	section.lastWrite = fold.call;
	section.flags = flags.get;
	section.alignment = alignment.get;
	std.typecons.Nullable!(fp.string.String) copied;
	copied = fp.string.clone(name);
	if (copied.isNull && name.length != 0) return refuse(fold);
	if (!copied.isNull) section.name = copied.get;
	immutable handle = fp.dynarray.size(fold.emission.sections);
	if (!fp.dynarray.pushBack(fold.emission.sections, section)) return refuse(fold);

	assert(validateInvariants(*fold.emission), "a made section leaves the emission consistent");
	return done(fold, handle);
}

// Mutable view over either a section or an isolated per-function `SectionContribution`.
private struct WriteTarget {
	size_t sectionIndex;
	const(Section)* meta;
	fp.dynarray.DynamicArray!ubyte* bytes;
	ulong* reserved;
	ubyte* partial;
	ubyte* partialBits;
	bool* partialReported;
	ecrs.registry.EntityId* lastWrite;
}

private ulong targetSize(ref const WriteTarget target) {
	return (target.meta.flags & SectionFlags.zeroFilled) != 0 ? *target.reserved : fp.dynarray.size(*target.bytes);
}

// Resolves argument `i` to a `WriteTarget` (either the active contribution's buffer or the section itself); false if invalid or refused.
private bool writeTargetAt(ref Fold fold, size_t i, ref WriteTarget target) {
	const handle = integerAt(fold, i);
	if (handle.isNull || handle.get >= fp.dynarray.size(fold.emission.sections)) {
		cast(void) reject(fold, "O-Section: this argument is not a section `compiler.sections.make` made", "pass a section made by `compiler.sections.make`");
		return false;
	}
	immutable index = cast(size_t) handle.get;
	auto section = &fold.emission.sections[index];
	if (fold.emission.activeContribution is null) {
		target = WriteTarget(index, section, &section.bytes, &section.reserved, &section.partial, &section.partialBits, &section.partialReported, &section.related[1]);
		return true;
	}
	auto contribution = fold.emission.activeContribution;
	foreach (ref part; fp.dynarray.slice(contribution.sections)) {
		if (part.section != index) continue;
		target = WriteTarget(index, section, &part.bytes, &part.reserved, &part.partial, &part.partialBits, &part.partialReported, &part.related[0]);
		return true;
	}
	SectionContribution created;
	created.section = index;
	created.lastWrite = fold.call;
	if (!fp.dynarray.pushBack(contribution.sections, created)) {
		cast(void) refuse(fold);
		return false;
	}
	auto part = &contribution.sections[fp.dynarray.size(contribution.sections) - 1];
	target = WriteTarget(index, section, &part.bytes, &part.reserved, &part.partial, &part.partialBits, &part.partialReported, &part.related[0]);
	return true;
}

// `emit`, `emit_bytes`, `emit_bits` and `reserve`: append at the section's or active contribution's cursor (O-Bits, O-Section).
private doir.core.host.HookResult write(ref Fold fold, Builtin builtin) {
	WriteTarget target;
	if (!writeTargetAt(fold, 0, target)) return doir.core.host.HookResult.failed;
	immutable zeroFilled = (target.meta.flags & SectionFlags.zeroFilled) != 0;
	if (builtin == Builtin.reserve) return reserve(fold, target);
	if (zeroFilled) {
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([target.meta.made], "the section is made zero-filled here")];
		return reject(fold, "O-Section: a zero-filled section holds a size and no bytes, so it cannot be written", "grow it with `compiler.reserve` instead", made[]);
	}
	if (builtin == Builtin.emitBytes) {
		const text = bytesAt(fold, 1);
		if (text is null) return reject(fold, "O-Bits: `compiler.emit_bytes` writes a string's bytes", "pass a name bound to a string literal");
		foreach (character; text) {
			immutable written = appendBits(fold, target, cast(ubyte) character, 8);
			if (written != doir.core.host.HookResult.done) return written;
		}
		return done(fold, text.length == 0 ? 0 : cast(ubyte) text[$ - 1]);
	}
	// A float or static pointer is written as its bits (`O-Bits`), patched by placement when relocated.
	immutable isRawBits = fold.arguments[1].kind == doir.core.components.semantics.ComptimeKind.float_ || fold.arguments[1].kind == doir.core.components.semantics.ComptimeKind.staticPointer;
	const value = isRawBits ? typeof(integerAt(fold, 1))(fold.arguments[1].bits) : integerAt(fold, 1);
	if (value.isNull) return reject(fold, "O-Bits: the value written is not a number", "pass a name bound to an integer or a float");
	if (builtin == Builtin.emit) {
		immutable written = appendBits(fold, target, value.get & 0xFF, 8);
		return written == doir.core.host.HookResult.done ? done(fold, value.get & 0xFF) : written;
	}
	const count = integerAt(fold, 2);
	if (count.isNull || count.get == 0 || count.get > 64) return rejectJoined(fold, "write between 1 and 64 bits; a wider value is several writes", null, "O-Bits: `compiler.emit_bits` writes from 1 to 64 bits, not ", count.isNull ? 0 : count.get);
	immutable written = appendBits(fold, target, value.get, cast(ubyte) count.get);
	return written == doir.core.host.HookResult.done ? done(fold, value.get) : written;
}

// Appends the low `count` bits of `value` to `target` in the declared bit order (O-Bits).
private doir.core.host.HookResult appendBits(ref Fold fold, ref WriteTarget target, ulong value, ubyte count) {
	assert(count >= 1, "a write of no bits");
	assert(count <= 64, "a write wider than a word");

	immutable whole = *target.partialBits == 0 && count == 8;
	if (!whole && fold.emission.bitOrder == BitOrder.undeclared) return rejectJoined(fold, "declare the target's order with `compiler.assembler.bit_order`", null, "O-Bits: this writes ", count, " bits from bit ", *target.partialBits, " of a byte, and no bit order says how they fill it");
	if (fp.dynarray.size(*target.bytes) + (*target.partialBits + count) / 8 > maxSectionBytes) return rejectJoined(fold, sizeHint, null, "O-Section: this write grows section `", target.meta.name, "` past the ", maxSectionBytes, " bytes one section holds");
	immutable mostFirst = fold.emission.bitOrder != BitOrder.leastSignificantFirst;
	if (*target.partialBits == 0 && (count & 7) == 0) {
		immutable byteCount = count >> 3;
		foreach (byteIdx; 0 .. byteCount) {
			immutable shift = (mostFirst ? (byteCount - 1 - byteIdx) : byteIdx) * 8;
			if (!fp.dynarray.pushBack(*target.bytes, cast(ubyte) (value >> shift))) return refuse(fold);
		}
		*target.partialReported = false;
		*target.lastWrite = fold.call;
		return doir.core.host.HookResult.done;
	}
	foreach (step; 0 .. count) {
		immutable bit = cast(ubyte) ((value >> (mostFirst ? count - 1 - step : step)) & 1);
		*target.partial |= cast(ubyte) (bit << (mostFirst ? 7 - *target.partialBits : *target.partialBits));
		if (++(*target.partialBits) < 8) continue;
		if (!fp.dynarray.pushBack(*target.bytes, *target.partial)) return refuse(fold);
		*target.partial = 0;
		*target.partialBits = 0;
		*target.partialReported = false;
	}
	*target.lastWrite = fold.call;

	assert(*target.partialBits < 8, "a filled byte is appended");
	return doir.core.host.HookResult.done;
}

// `compiler.reserve(s, size)`: grows a zero-filled section, or appends zeros to any other; the value is where they start.
private doir.core.host.HookResult reserve(ref Fold fold, ref WriteTarget target) {
	const amount = integerAt(fold, 1);
	if (amount.isNull) return reject(fold, "O-Section: `compiler.reserve` takes a size in bytes", "pass a name bound to an integer");
	immutable start = targetSize(target);
	if (amount.get > maxSectionBytes - start) return rejectJoined(fold, sizeHint, null, "O-Section: this reserve grows section `", target.meta.name, "` past the ", maxSectionBytes, " bytes one section holds");
	if ((target.meta.flags & SectionFlags.zeroFilled) != 0) {
		*target.reserved += amount.get;
		*target.lastWrite = fold.call;
		return done(fold, start);
	}
	if (*target.partialBits != 0) return rejectPartialTarget(fold, target, "`compiler.reserve`");
	foreach (zero; 0 .. amount.get) {
		immutable written = appendBits(fold, target, 0, 8);
		if (written != doir.core.host.HookResult.done) return written;
	}
	return done(fold, start);
}

// `compiler.sections.copy(to, from)`: appends every byte of `from`, or its size in zeros if it is zero-filled, to `to`; the value is `to` (O-Format).
private doir.core.host.HookResult copy(ref Fold fold) {
	auto to = sectionAt(fold, 0);
	if (to is null) return doir.core.host.HookResult.failed;
	auto from = sectionAt(fold, 1);
	if (from is null) return doir.core.host.HookResult.failed;
	if (to is from) return reject(fold, "O-Format: a section cannot be copied into itself", "copy it into a section of its own, made for the file");
	if ((to.flags & SectionFlags.zeroFilled) != 0) {
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([to.made], "the section is made zero-filled here")];
		return reject(fold, "O-Section: a zero-filled section holds a size and no bytes, so nothing can be copied into it", "copy into a section that is not zero-filled", made[]);
	}
	if (to.partialBits != 0) return rejectPartial(fold, *to, "`compiler.sections.copy`");
	if (from.partialBits != 0) return rejectPartial(fold, *from, "`compiler.sections.copy`");
	immutable added = size(*from);
	if (added > maxSectionBytes - fp.dynarray.size(to.bytes)) return rejectJoined(fold, sizeHint, null, "O-Section: this copy grows section `", to.name, "` past the ", maxSectionBytes, " bytes one section holds");
	immutable start = fp.dynarray.size(to.bytes);
	if ((from.flags & SectionFlags.zeroFilled) == 0) {
		if (!fp.dynarray.concatenate(to.bytes, fp.dynarray.slice(from.bytes))) return refuse(fold);
	} else {
		if (fp.dynarray.resize(to.bytes, cast(size_t) (start + added)) is null) return refuse(fold);
		fp.dynarray.slice(to.bytes)[start .. $] = 0; // new elements are uninitialized
	}
	to.lastWrite = fold.call;

	assert(to.partialBits == 0, "a copy keeps the byte boundary");
	return done(fold, integerAt(fold, 0).get);
}

// `compiler.sections.pointer_at(s, offset)`: returns a comptime static pointer into `s` at byte `offset` (`O-Section`).
private doir.core.host.HookResult pointerAt(ref Fold fold) {
	if (sectionAt(fold, 0) is null) return doir.core.host.HookResult.failed;
	const offset = integerAt(fold, 1);
	if (offset.isNull) return reject(fold, "O-Section: `compiler.sections.pointer_at` expects a byte offset", "pass a comptime `pointer_sized` offset from `compiler.position`");
	immutable sectionIndex = cast(size_t) integerAt(fold, 0).get;
	auto store = fold.evaluation.store;
	immutable entity = doir.core.evaluation.createEntity(*fold.evaluation, fold.call);
	immutable made = entity != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.types.SectionPointer)(*store, entity, doir.core.components.types.SectionPointer([fold.call], sectionIndex, offset.get))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, entity, doir.core.components.semantics.MadeFor([fold.call]))
		&& doir.core.evaluation.wrote!(doir.core.components.types.SectionPointer)(*fold.evaluation, entity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*fold.evaluation, entity);
	if (!made) {
		if (entity != ecrs.registry.invalidEntity && fold.evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, entity);
		return refuse(fold);
	}
	*fold.result = doir.core.components.semantics.Comptime([entity], offset.get, doir.core.components.semantics.ComptimeKind.staticPointer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult rejectPartial(ref Fold fold, ref Section section, const(char)[] what) {
	section.partialReported = true;
	const doir.core.diagnostics.Related[1] left = [doir.core.diagnostics.Related([section.lastWrite], "this write left the partial byte")];
	return rejectJoined(fold, partialByteHint, left[], "O-Fixup: ", what, " needs a byte boundary, and section `", section.name, "` is ", section.partialBits, " bits into a byte, ", 8 - section.partialBits, " still missing");
}

private doir.core.host.HookResult rejectPartialTarget(ref Fold fold, ref WriteTarget target, const(char)[] what) {
	*target.partialReported = true;
	const doir.core.diagnostics.Related[1] left = [doir.core.diagnostics.Related([*target.lastWrite], "this write left the partial byte")];
	return rejectJoined(fold, partialByteHint, left[], "O-Fixup: ", what, " needs a byte boundary, and section `", target.meta.name, "` is ", *target.partialBits, " bits into a byte, ", 8 - *target.partialBits, " still missing");
}

// `compiler.position(s)` and `compiler.patch(s, offset, b)`, within the section's, active contribution's, or live relocation overlay buffer (O-Fixup).
private doir.core.host.HookResult fixup(ref Fold fold, Builtin builtin) @trusted {
	if (builtin == Builtin.patch && fold.emission.patchOverlay.active) {
		const handle = integerAt(fold, 0);
		if (!handle.isNull && cast(size_t) handle.get == fold.emission.patchOverlay.section) {
			const offset = integerAt(fold, 1), value = integerAt(fold, 2);
			if (offset.isNull || value.isNull) return reject(fold, "O-Fixup: `compiler.patch` takes an offset and a byte", "pass names bound to integers");
			if (offset.get >= fold.emission.patchOverlay.length)
				return rejectJoined(fold, "patch within the section bytes being relocated", null, "O-Fixup: this patches offset ", offset.get, ", past the ", fold.emission.patchOverlay.length, " bytes of the relocated section");
			fold.emission.patchOverlay.data[cast(size_t) offset.get] = cast(ubyte) value.get;
			return done(fold, value.get & 0xFF);
		}
	}
	WriteTarget target;
	if (!writeTargetAt(fold, 0, target)) return doir.core.host.HookResult.failed;
	if (*target.partialBits != 0) return rejectPartialTarget(fold, target, builtin == Builtin.position ? "`compiler.position`" : "`compiler.patch`");
	if (builtin == Builtin.position) return done(fold, targetSize(target));
	if ((target.meta.flags & SectionFlags.zeroFilled) != 0) {
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([target.meta.made], "the section is made zero-filled here")];
		return reject(fold, "O-Section: a zero-filled section holds a size and no bytes, so it cannot be patched", "patch a section that is not zero-filled", made[]);
	}
	const offset = integerAt(fold, 1), value = integerAt(fold, 2);
	if (offset.isNull || value.isNull) return reject(fold, "O-Fixup: `compiler.patch` takes an offset and a byte", "pass names bound to integers");
	immutable written = fp.dynarray.size(*target.bytes);
	if (offset.get >= written) return rejectJoined(fold, "patch a byte already written: emit a placeholder first, and patch its position", null, "O-Fixup: this patches offset ", offset.get, ", past the ", written, " bytes of the contribution to section `", target.meta.name, "`");
	(*target.bytes)[cast(size_t) offset.get] = cast(ubyte) value.get;
	return done(fold, value.get & 0xFF);
}

// `compiler.relocate(s, offset, target, kind, addend)`: records a relocation against the active contribution or section (`O-Reloc`, `O-Fixup`).
private doir.core.host.HookResult relocate(ref Fold fold) {
	const section = sectionAt(fold, 0);
	if (section is null) return doir.core.host.HookResult.failed;
	if ((section.flags & SectionFlags.zeroFilled) != 0) {
		const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([section.made], "the section is made zero-filled here")];
		return reject(fold, "O-Section: a zero-filled section holds a size and no bytes, so it cannot carry a relocation", "relocate into a section with bytes instead", made[]);
	}
	const offset = integerAt(fold, 1), kind = integerAt(fold, 3), addend = integerAt(fold, 4);
	immutable targetArg = fold.arguments[2];
	immutable hasTarget = (targetArg.kind == doir.core.components.semantics.ComptimeKind.entity || targetArg.kind == doir.core.components.semantics.ComptimeKind.staticPointer) && targetArg.entity != ecrs.registry.invalidEntity;
	if (offset.isNull || !hasTarget || kind.isNull || addend.isNull)
		return reject(fold, "O-Reloc: `compiler.relocate` expects a section, byte offset, target entity, relocation kind, and addend", "pass a section, offset, entity handle, `compiler.relocations.*` kind, and signed addend");
	if (kind.get > RelocationKind.gotPcRelative32 && kind.get < firstTargetRelocationKind)
		return reject(fold, "O-Reloc: relocation kind is in reserved range 6..63", "use a built-in `compiler.relocations.*` kind (0..5) or a target-defined kind >= 64");
	immutable entry = Relocation([fold.call, targetArg.entity], cast(size_t) integerAt(fold, 0).get, offset.get, cast(RelocationKind) kind.get, cast(long) addend.get);
	auto targetList = fold.emission.activeContribution !is null ? &fold.emission.activeContribution.relocations : &fold.emission.relocations;
	if (!fp.dynarray.pushBack(*targetList, entry)) return refuse(fold);
	return done(fold, offset.get);
}

// `compiler.emit_artifact(s, path)`: records the file the build writes once it succeeds (O-Artifact).
private doir.core.host.HookResult emitArtifact(ref Fold fold) {
	const handle = integerAt(fold, 0);
	if (sectionAt(fold, 0) is null) return doir.core.host.HookResult.failed;
	const path = bytesAt(fold, 1);
	if (path is null) return reject(fold, "O-Artifact: a file's path is a string", "pass a name bound to a string literal");
	immutable problem = pathProblem(path);
	if (problem.length) return rejectJoined(fold, "name a path relative to the output directory, below it, such as `image.bin` or `out/image.bin`", null, "O-Artifact: the path `", path, "` ", problem);
	foreach (ref earlier; fp.dynarray.slice(fold.emission.artifacts)) {
		if (fp.string.slice(earlier.path) != path) continue;
		const doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([earlier.site], "the path is first written here")];
		return rejectJoined(fold, "give one of the files another name", first[], "O-Artifact: the build writes `", path, "` twice, and each file is written once");
	}
	Artifact artifact;
	artifact.site = fold.call;
	artifact.section = cast(size_t) handle.get;
	std.typecons.Nullable!(fp.string.String) copied;
	copied = fp.string.clone(path);
	if (copied.isNull) return refuse(fold);
	artifact.path = copied.get;
	if (!fp.dynarray.pushBack(fold.emission.artifacts, artifact)) return refuse(fold);
	return done(fold, handle.get);
}

// Why `path` may not name a file under the output directory, or empty if it may.
private string pathProblem(const(char)[] path) {
	if (path.length == 0) return "is empty";
	if (path[0] == '/' || path[0] == '\\' || (path.length >= 2 && path[1] == ':')) return "is absolute";
	size_t start = 0;
	foreach (i; 0 .. path.length + 1) {
		if (i < path.length && path[i] != '/' && path[i] != '\\') continue;
		if (path[start .. i] == "..") return "leaves the output directory through `..`";
		if (i == start) return "has an empty component";
		start = i + 1;
	}
	return null;
}

// `compiler.assembler.bit_order(order)`: the one order the target's bits fill a byte in (O-Bits).
private doir.core.host.HookResult declareBitOrder(ref Fold fold) {
	const order = integerAt(fold, 0);
	if (order.isNull || order.get > 1) return reject(fold, "O-Bits: a bit order is `compiler.assembler.most_significant_first` or `least_significant_first`", "pass one of those two");
	if (fold.emission.bitOrder != BitOrder.undeclared) {
		const doir.core.diagnostics.Related[1] first = [doir.core.diagnostics.Related([fold.emission.bitOrderSite], "the bit order is first declared here")];
		return reject(fold, "O-Bits: a target has one bit order, and this declares a second", "remove one of the declarations", first[]);
	}
	fold.emission.bitOrder = order.get == 0 ? BitOrder.mostSignificantFirst : BitOrder.leastSignificantFirst;
	fold.emission.bitOrderSite = fold.call;
	return done(fold, order.get);
}

// `compiler.sections.set_address(s, address)`: fixes a section's virtual or load address before placement (`O-Section`).
private doir.core.host.HookResult setAddress(ref Fold fold) {
	auto section = sectionAt(fold, 0);
	if (section is null) return doir.core.host.HookResult.failed;
	const address = integerAt(fold, 1);
	if (address.isNull) return reject(fold, "O-Section: `compiler.sections.set_address` expects an integer address", "pass a comptime `pointer_sized` address");
	section.fixedAddress = address.get;
	section.hasFixedAddress = true;
	return done(fold, integerAt(fold, 0).get);
}

private bool foldOverlaySectionQuery(ref Fold fold, Builtin builtin, ref doir.core.host.HookResult outResult) @trusted {
	if (!fold.emission.patchOverlay.active) return false;
	if (builtin != Builtin.sectionsByteAt && builtin != Builtin.sectionsSize) return false;
	const overlayHandle = integerAt(fold, 0);
	if (overlayHandle.isNull || cast(size_t) overlayHandle.get != fold.emission.patchOverlay.section)
		return false;
	if (builtin == Builtin.sectionsSize) {
		outResult = done(fold, fold.emission.patchOverlay.length);
		return true;
	}
	const offset = integerAt(fold, 1);
	if (offset.isNull || offset.get >= fold.emission.patchOverlay.length) {
		outResult = reject(fold, "O-Format: `compiler.sections.byte_at` offset out of bounds", "pass an offset below `compiler.sections.size(s)`");
		return true;
	}
	outResult = done(fold, fold.emission.patchOverlay.data[cast(size_t) offset.get]);
	return true;
}

// Folds `compiler.sections.{count, at, name, flags, address, size, byte_at}` (`O-Format`, `O-Fixup`).
private doir.core.host.HookResult foldSectionQuery(ref Fold fold, Builtin builtin) @trusted {
	if (builtin == Builtin.sectionsName || builtin == Builtin.sectionsFlags) {
		const section = sectionAt(fold, 0);
		if (section is null) return doir.core.host.HookResult.failed;
		if (builtin == Builtin.sectionsFlags) return done(fold, section.flags);
		return stringResult(fold, fp.string.slice(section.name));
	}
	doir.core.host.HookResult overlayResult;
	if (foldOverlaySectionQuery(fold, builtin, overlayResult)) return overlayResult;
	if (fold.emission.placed is null)
		return reject(fold, "O-Format: placed section queries are available only after `place_sections` inside `compiler_impl.write_object`", "read placed section layout inside `compiler_impl.write_object`");
	const placed = fold.emission.placed;
	if (builtin == Builtin.sectionsCount) return done(fold, fp.dynarray.size(placed.sections));
	if (builtin == Builtin.sectionsAt) {
		const index = integerAt(fold, 0);
		if (index.isNull || index.get >= fp.dynarray.size(placed.sections))
			return reject(fold, "O-Format: `compiler.sections.at` index out of bounds", "pass an index below `compiler.sections.count()`");
		return done(fold, placed.sections[cast(size_t) index.get].section);
	}
	const handle = integerAt(fold, 0);
	if (handle.isNull || handle.get >= fp.dynarray.size(fold.emission.sections))
		return reject(fold, "O-Format: this section was not made by `compiler.sections.make`", "pass a valid section handle");
	if (handle.get >= fp.dynarray.size(placed.sections)) {
		if (builtin == Builtin.sectionsAddress)
			return reject(fold, "O-Format: this section was not present when `place_sections` ran", "pass a placed object section handle");
		const created = &fold.emission.sections[cast(size_t) handle.get];
		if (builtin == Builtin.sectionsSize) return done(fold, size(*created));
		if (builtin == Builtin.sectionsContentAlignment) return done(fold, 1);
		const offset = integerAt(fold, 1);
		if (offset.isNull || offset.get >= size(*created))
			return reject(fold, "O-Format: `compiler.sections.byte_at` offset out of bounds", "pass an offset below `compiler.sections.size(s)`");
		immutable createdByte = (created.flags & SectionFlags.zeroFilled) != 0 ? 0UL : created.bytes[cast(size_t) offset.get];
		return done(fold, createdByte);
	}
	const placedSec = &placed.sections[cast(size_t) handle.get];
	if (builtin == Builtin.sectionsAddress) return done(fold, placedSec.address);
	if (builtin == Builtin.sectionsSize) return done(fold, placedSize(*placedSec));
	if (builtin == Builtin.sectionsContentAlignment) return done(fold, placedSec.contentAlignment == 0 ? 1 : placedSec.contentAlignment);
	const offset = integerAt(fold, 1);
	if (offset.isNull || offset.get >= placedSize(*placedSec))
		return reject(fold, "O-Format: `compiler.sections.byte_at` offset out of bounds", "pass an offset below `compiler.sections.size(s)`");
	immutable byteVal = (placedSec.flags & SectionFlags.zeroFilled) != 0 ? 0UL : placedSec.bytes[cast(size_t) offset.get];
	return done(fold, byteVal);
}

// Folds `compiler.symbols.{count, at, name, section, offset, size, is_imported, is_exported, library_path, library_path_count, library_path_at, entry}` (`O-Format`, `O-Visibility`, `FP-Library`).
private doir.core.host.HookResult foldSymbolQuery(ref Fold fold, Builtin builtin) {
	if (fold.emission.placed is null)
		return reject(fold, "O-Format: symbol queries are available only after `place_sections` inside `compiler_impl.write_object`", "read symbols inside `compiler_impl.write_object`");
	const placed = fold.emission.placed;
	if (builtin == Builtin.symbolsCount) return done(fold, fp.dynarray.size(placed.symbols));
	if (builtin == Builtin.symbolsEntry) return entityResult(fold, placed.entry);
	if (builtin == Builtin.symbolsAt) {
		const index = integerAt(fold, 0);
		if (index.isNull || index.get >= fp.dynarray.size(placed.symbols))
			return reject(fold, "O-Format: `compiler.symbols.at` index out of bounds", "pass an index below `compiler.symbols.count()`");
		return entityResult(fold, placed.symbols[cast(size_t) index.get].entity);
	}
	if (builtin == Builtin.symbolsCallTarget) {
		if (fold.arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
			return reject(fold, "O-Format: `compiler.symbols.call_target` expects a call entity", "pass a lowered call statement entity");
		foreach (ref mapping; fp.dynarray.slice(placed.callTargets))
			if (mapping.call == fold.arguments[0].entity) return entityResult(fold, mapping.symbol);
		return entityResult(fold, ecrs.registry.invalidEntity);
	}
	if (fold.arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return reject(fold, "O-Format: symbol accessor expects a symbol entity", "pass an entity from `compiler.symbols.at` or `compiler.symbols.entry`");
	const sym = findPlacedSymbol(*placed, fold.arguments[0].entity);
	if (sym is null)
		return reject(fold, "O-Format: this entity is not a symbol in the placed object", "pass an entity returned by `compiler.symbols.at` or `compiler.symbols.entry`");
	if (builtin == Builtin.symbolsLoweredBody) return entityResult(fold, sym.loweredRoot);
	if (builtin == Builtin.symbolsName) return stringResult(fold, fp.string.slice(sym.name));
	if (builtin == Builtin.symbolsSection) return done(fold, sym.section);
	if (builtin == Builtin.symbolsOffset) return done(fold, sym.offset);
	if (builtin == Builtin.symbolsSize) return done(fold, sym.size);
	if (builtin == Builtin.symbolsIsImported) return done(fold, sym.isImported ? 1 : 0);
	if (builtin == Builtin.symbolsIsExported) return done(fold, sym.isExported ? 1 : 0);
	if (builtin == Builtin.symbolsLibraryPathCount) return foldSymbolLibraryPaths(fold, sym.entity, true);
	if (builtin == Builtin.symbolsLibraryPathAt) return foldSymbolLibraryPaths(fold, sym.entity, false);
	return stringResult(fold, fp.string.slice(sym.libraryPath));
}

private doir.core.host.HookResult foldSymbolLibraryPaths(ref Fold fold, ecrs.registry.EntityId symEntity, bool countOnly) {
	const imported = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*fold.evaluation.store, symEntity);
	if (imported is null) {
		if (countOnly) return done(fold, 0);
		return reject(fold, "FP-Library: `library_path_at` called on a non-imported symbol", "check `compiler.symbols.library_path_count` before calling `library_path_at`");
	}
	const library = ecrs.context.findComponent!(doir.core.components.types.Library)(*fold.evaluation.store, imported.library);
	const paths = library is null ? null : fp.dynarray.slice(library.paths);
	if (countOnly) return done(fold, paths.length);
	const index = integerAt(fold, 1);
	if (index.isNull || index.get >= paths.length)
		return reject(fold, "FP-Library: `library_path_at` index out of bounds", "pass an index below `compiler.symbols.library_path_count(sym)`");
	return stringResult(fold, fold.evaluation.strings is null ? null : doir.core.strings.text(*fold.evaluation.strings, paths[cast(size_t) index.get]));
}

// Folds `compiler.build.output_kind` and `compiler.build.output_path` for format writers (`O-Build`, `O-Format`).
private doir.core.host.HookResult foldBuildOutputQuery(ref Fold fold, Builtin builtin) {
	if (builtin == Builtin.buildOutputKind)
		return done(fold, cast(ulong) fold.emission.outputKind);
	return stringResult(fold, fp.string.slice(fold.emission.outputPathOverride));
}

// Folds `compiler.relocations.{count, section, offset, kind, addend, target}` (`O-Format`).
private doir.core.host.HookResult foldRelocationQuery(ref Fold fold, Builtin builtin) {
	if (fold.emission.placed is null)
		return reject(fold, "O-Format: relocation queries are available only after `place_sections` inside `compiler_impl.write_object`", "read relocations inside `compiler_impl.write_object`");
	const placed = fold.emission.placed;
	if (builtin == Builtin.relocationsCount) return done(fold, fp.dynarray.size(placed.relocations));
	const index = integerAt(fold, 0);
	if (index.isNull || index.get >= fp.dynarray.size(placed.relocations))
		return reject(fold, "O-Format: relocation index out of bounds", "pass an index below `compiler.relocations.count()`");
	const reloc = &placed.relocations[cast(size_t) index.get];
	if (builtin == Builtin.relocationsSection) return done(fold, reloc.section);
	if (builtin == Builtin.relocationsOffset) return done(fold, reloc.offset);
	if (builtin == Builtin.relocationsKind) return done(fold, cast(ulong) reloc.kind);
	if (builtin == Builtin.relocationsAddend) return done(fold, cast(ulong) reloc.addend);
	return entityResult(fold, reloc.target);
}

// Folds `compiler.artifacts.{count, size, slice, path, byte_at, copy}` inside `compiler_impl.write_bundle` (`O-Bundle`).
private doir.core.host.HookResult foldArtifactQuery(ref Fold fold, Builtin builtin) {
	const artifacts = fp.dynarray.slice(fold.emission.thinArtifacts);
	if (builtin == Builtin.artifactsCount) return done(fold, artifacts.length);
	if (builtin == Builtin.artifactsCopy) {
		WriteTarget target;
		if (!writeTargetAt(fold, 0, target)) return doir.core.host.HookResult.failed;
		const index = integerAt(fold, 1);
		if (index.isNull || index.get >= artifacts.length)
			return reject(fold, "O-Bundle: `compiler.artifacts.copy` index out of bounds", "pass an index below `compiler.artifacts.count()`");
		if ((target.meta.flags & SectionFlags.zeroFilled) != 0) {
			const doir.core.diagnostics.Related[1] made = [doir.core.diagnostics.Related([target.meta.made], "the section is made zero-filled here")];
			return reject(fold, "O-Section: a zero-filled section holds a size and no bytes, so nothing can be copied into it", "copy into a section that is not zero-filled", made[]);
		}
		if (*target.partialBits != 0) return rejectPartialTarget(fold, target, "`compiler.artifacts.copy`");
		const payload = fp.dynarray.slice(artifacts[cast(size_t) index.get].bytes);
		if (payload.length > maxSectionBytes - fp.dynarray.size(*target.bytes))
			return rejectJoined(fold, sizeHint, null, "O-Section: this copy grows section `", target.meta.name, "` past the ", maxSectionBytes, " bytes one section holds");
		if (payload.length > 0 && !fp.dynarray.concatenate(*target.bytes, payload)) return refuse(fold);
		*target.lastWrite = fold.call;
		return done(fold, integerAt(fold, 0).get);
	}
	const index = integerAt(fold, 0);
	if (index.isNull || index.get >= artifacts.length)
		return reject(fold, "O-Bundle: artifact index out of bounds", "pass an index below `compiler.artifacts.count()`");
	const item = &artifacts[cast(size_t) index.get];
	if (builtin == Builtin.artifactsSize) return done(fold, fp.dynarray.size(item.bytes));
	if (builtin == Builtin.artifactsSlice) return done(fold, item.slice);
	if (builtin == Builtin.artifactsPath) return stringResult(fold, fp.string.slice(item.path));
	const offset = integerAt(fold, 1);
	if (offset.isNull || offset.get >= fp.dynarray.size(item.bytes))
		return reject(fold, "O-Bundle: `compiler.artifacts.byte_at` offset out of bounds", "pass an offset below `compiler.artifacts.size(i)`");
	return done(fold, item.bytes[cast(size_t) offset.get]);
}

private doir.core.host.HookResult entityResult(ref Fold fold, ecrs.registry.EntityId entity) {
	*fold.result = doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult stringResult(ref Fold fold, const(char)[] text) {
	if (fold.evaluation.strings is null) return refuse(fold);
	immutable id = doir.core.strings.intern(*fold.evaluation.strings, text);
	if (id == doir.core.strings.refused) return refuse(fold);
	*fold.result = doir.core.components.semantics.Comptime([typeOf(*fold.evaluation, fold.call)], id.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}


// --- placement implementation ------------------------------------------------

private bool abortPlacement(ref PlacedObject output) {
	free(output);
	return false;
}

private const(PlacedSymbol)* findPlacedSymbol(ref const PlacedObject placed, ecrs.registry.EntityId entity) {
	foreach (ref sym; fp.dynarray.slice(placed.symbols)) {
		if (sym.entity == entity) return &sym;
	}
	return null;
}

private bool seedPlacedSections(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ref PlacedObject output, ref fp.dynarray.DynamicArray!Relocation pendingRelocs) {
	foreach (i, ref section; fp.dynarray.slice(emission.sections)) {
		PlacedSection placedSec;
		placedSec.section = i;
		placedSec.flags = section.flags;
		placedSec.alignment = section.alignment == 0 ? 1 : section.alignment;
		placedSec.reserved = section.reserved;
		if ((section.flags & SectionFlags.zeroFilled) == 0 && !fp.dynarray.concatenate(placedSec.bytes, fp.dynarray.slice(section.bytes))) {
			evaluation.refused = true;
			return false;
		}
		if (!fp.dynarray.pushBack(output.sections, placedSec)) {
			evaluation.refused = true;
			return false;
		}
	}
	foreach (ref reloc; fp.dynarray.slice(emission.relocations)) {
		if (!fp.dynarray.pushBack(pendingRelocs, reloc)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private bool placeSectionPointers(ref doir.core.evaluation.Evaluation evaluation, MangleDispatch mangle, ref PlacedObject output) {
	auto store = evaluation.store;
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.SectionPointer)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, compId);
	if (storage is null) return true;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const pointer = ecrs.context.getComponent!(doir.core.components.types.SectionPointer)(*store, owner);
		if (pointer.section >= fp.dynarray.size(output.sections)) continue;
		if (!addPlacedSymbol(evaluation, mangle, output, owner, pointer.section, pointer.offset, 0, PlacedSymbolKind.declaration, null)) return false;
	}
	return true;
}

private bool hasNonZeroByte(const(ubyte)[] bytes) {
	foreach (value; bytes)
		if (value != 0) return true;
	return false;
}

private size_t chooseStaticSlotSection(doir.core.components.types.StaticRole role, bool initialized, bool hasRelocs, bool isDynamicTarget, size_t roSec, size_t roRelocSec, size_t dataSec, size_t zeroSec, size_t tlsDataSec, size_t tlsZeroSec) {
	final switch (role) {
		case doir.core.components.types.StaticRole.readOnly:
			if (!hasRelocs) return roSec;
			if (roRelocSec != fp.pointer.notFound) return roRelocSec;
			if (isDynamicTarget && dataSec != fp.pointer.notFound) return dataSec;
			return roSec;
		case doir.core.components.types.StaticRole.data:
			return dataSec;
		case doir.core.components.types.StaticRole.zero:
			return (initialized && dataSec != fp.pointer.notFound) ? dataSec : zeroSec;
		case doir.core.components.types.StaticRole.threadLocal:
			if (initialized && tlsDataSec != fp.pointer.notFound) return tlsDataSec;
			return tlsZeroSec != fp.pointer.notFound ? tlsZeroSec : tlsDataSec;
	}
}

private bool emitStaticSlotRelocations(
	ref doir.core.evaluation.Evaluation evaluation,
	ref PlacedSection placedSec,
	size_t secIdx,
	ulong slotOffset,
	ecrs.registry.EntityId site,
	const(doir.core.components.types.StaticRelocation)[] slotRelocs,
	const(doir.core.std.memory.ComptimeRelocation)[] ctRelocs,
	bool useComptimeRelocs,
	ref fp.dynarray.DynamicArray!Relocation pendingRelocs,
) {
	auto secBytes = (placedSec.flags & SectionFlags.zeroFilled) != 0 ? null : fp.dynarray.slice(placedSec.bytes);
	if (useComptimeRelocs) {
		foreach (ref reloc; ctRelocs) {
			immutable kind = reloc.widthBytes == 4 ? RelocationKind.absolute32 : RelocationKind.absolute64;
			immutable absOff = slotOffset + reloc.offset;
			if (secBytes.length != 0 && absOff + reloc.widthBytes <= secBytes.length)
				secBytes[cast(size_t) absOff .. cast(size_t) (absOff + reloc.widthBytes)] = 0;
			if (!fp.dynarray.pushBack(pendingRelocs, Relocation([site, reloc.target], secIdx, absOff, kind, reloc.addend))) {
				evaluation.refused = true;
				return false;
			}
		}
		return true;
	}
	foreach (ref reloc; slotRelocs) {
		immutable kind = reloc.widthBytes == 4 ? RelocationKind.absolute32 : RelocationKind.absolute64;
		immutable absOff = slotOffset + reloc.offset;
		if (secBytes.length != 0 && absOff + reloc.widthBytes <= secBytes.length)
			secBytes[cast(size_t) absOff .. cast(size_t) (absOff + reloc.widthBytes)] = 0;
		if (!fp.dynarray.pushBack(pendingRelocs, Relocation([site, reloc.target], secIdx, absOff, kind, reloc.addend))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private struct MangleDispatch {
	SymbolManglerHook hook = null;
	void* context = null;
}

private size_t findSectionByName(ref const doir.core.evaluation.Evaluation evaluation, ref const Emission emission, doir.core.strings.StringId sectionName) {
	if (evaluation.strings is null || sectionName == doir.core.strings.unnamed) return fp.pointer.notFound;
	const wanted = doir.core.strings.text(*evaluation.strings, sectionName);
	if (wanted.length == 0) return fp.pointer.notFound;
	foreach (i, ref sec; fp.dynarray.slice(emission.sections))
		if (fp.string.slice(sec.name) == wanted) return i;
	return fp.pointer.notFound;
}

private size_t customSectionFor(ref const doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ecrs.registry.EntityId entity) {
	immutable meta = doir.core.attributes.effectiveLinkerMetadataOf(*evaluation.store, entity);
	if (meta.isNull || meta.get.sectionName == doir.core.strings.unnamed) return fp.pointer.notFound;
	return findSectionByName(evaluation, emission, meta.get.sectionName);
}

private enum PlacedSymbolKind : ubyte { declaration, imported, localLabel }

private bool placeStaticSlots(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ecrs.registry.EntityId target, MangleDispatch mangle, ref PlacedObject output, ref fp.dynarray.DynamicArray!Relocation pendingRelocs) {
	auto store = evaluation.store;
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.StaticSlot)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, compId);
	if (storage is null || fp.dynarray.size(output.sections) == 0) return true;
	immutable roSec = findObjectSection(evaluation, emission, target, "read_only");
	immutable roRelocSec = findObjectSection(evaluation, emission, target, "read_only_relocated");
	immutable dataSec = findObjectSection(evaluation, emission, target, "data");
	immutable zeroSec = findObjectSection(evaluation, emission, target, "zero");
	immutable tlsDataSec = findObjectSection(evaluation, emission, target, "thread_local_data");
	immutable tlsZeroSec = findObjectSection(evaluation, emission, target, "thread_local_zero");
	immutable isDynamicTarget = emission.outputKind == OutputKind.pieExecutable
		|| emission.outputKind == OutputKind.sharedLibrary
		|| targetObjectInteger(evaluation, target, "dynamic_imports", 0) != 0;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const slot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(*store, owner);
		const(ubyte)[] comptimeBytes = null;
		const(doir.core.std.memory.ComptimeRelocation)[] ctRelocs = null;
		if (slot.role != doir.core.components.types.StaticRole.readOnly) {
			comptimeBytes = doir.core.std.memory.findStaticBytes(evaluation.comptimeMemory, owner);
			ctRelocs = doir.core.std.memory.findStaticRelocations(evaluation.comptimeMemory, owner);
		}
		immutable useComptime = slot.role != doir.core.components.types.StaticRole.readOnly && comptimeBytes.length != 0;
		immutable hasRelocs = useComptime ? (ctRelocs.length != 0) : (fp.dynarray.size(slot.relocations) != 0);
		immutable initialized = fp.dynarray.size(slot.bytes) != 0 || hasNonZeroByte(comptimeBytes) || hasRelocs;
		immutable customSec = customSectionFor(evaluation, emission, owner);
		immutable secIdx = customSec != fp.pointer.notFound
			? customSec
			: chooseStaticSlotSection(slot.role, initialized, hasRelocs, isDynamicTarget, roSec, roRelocSec, dataSec, zeroSec, tlsDataSec, tlsZeroSec);
		if (secIdx == fp.pointer.notFound || secIdx >= fp.dynarray.size(output.sections)) continue;
		auto placedSec = &output.sections[secIdx];
		immutable alignVal = slot.alignBytes == 0 ? 1 : slot.alignBytes;
		if (alignVal > placedSec.contentAlignment) placedSec.contentAlignment = alignVal;
		if (alignVal > placedSec.alignment) placedSec.alignment = alignVal;
		if (!alignPlacedSection(*placedSec, alignVal)) {
			evaluation.refused = true;
			return false;
		}
		immutable offset = placedSize(*placedSec);
		if (!appendStaticPayload(*placedSec, slot, comptimeBytes)) {
			evaluation.refused = true;
			return false;
		}
		if (hasRelocs && !emitStaticSlotRelocations(evaluation, *placedSec, secIdx, offset, slot.site, fp.dynarray.slice(slot.relocations), ctRelocs, useComptime, pendingRelocs))
			return false;
		immutable slotSize = slot.sizeBytes == 0 ? 1 : slot.sizeBytes;
		if (!addPlacedSymbol(evaluation, mangle, output, owner, secIdx, offset, slotSize, PlacedSymbolKind.declaration, null)) return false;
	}
	return true;
}

private bool appendStaticPayload(ref PlacedSection section, ref const doir.core.components.types.StaticSlot slot, const(ubyte)[] comptimeBytes) {
	immutable sizeBytes = slot.sizeBytes == 0 ? 1 : slot.sizeBytes;
	if ((section.flags & SectionFlags.zeroFilled) != 0) {
		section.reserved += sizeBytes;
		return true;
	}
	const slotBytes = fp.dynarray.slice(slot.bytes);
	const initial = slotBytes.length != 0 ? slotBytes : comptimeBytes;
	immutable copyLen = initial.length < sizeBytes ? initial.length : cast(size_t) sizeBytes;
	if (copyLen != 0 && !fp.dynarray.concatenate(section.bytes, initial[0 .. copyLen])) return false;
	immutable pad = sizeBytes - copyLen;
	if (pad != 0) {
		immutable start = fp.dynarray.size(section.bytes);
		if (fp.dynarray.resize(section.bytes, cast(size_t) (start + pad)) is null) return false;
		fp.dynarray.slice(section.bytes)[start .. $] = 0;
	}
	return true;
}

private bool placeContributions(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ecrs.registry.EntityId target, const(PlacedContribution)[] contributions, MangleDispatch mangle, ref PlacedObject output, ref fp.dynarray.DynamicArray!Relocation pendingRelocs) {
	immutable codeSec = findObjectSection(evaluation, emission, target, "code");
	foreach (ref item; contributions) {
		immutable customSec = customSectionFor(evaluation, emission, item.symbol);
		if (item.contribution is null) {
			if (item.symbol != ecrs.registry.invalidEntity && findPlacedSymbol(output, item.symbol) is null) {
				immutable sec = customSec != fp.pointer.notFound ? customSec : (codeSec == fp.pointer.notFound ? 0 : codeSec);
				if (!addPlacedSymbol(evaluation, mangle, output, item.symbol, sec, 0, 0, PlacedSymbolKind.declaration, null, item.loweredRoot)) return false;
			}
			continue;
		}
		bool recordedSymbol = false;
		foreach (ref part; fp.dynarray.slice(item.contribution.sections)) {
			immutable destSec = (customSec != fp.pointer.notFound && part.section == codeSec) ? customSec : part.section;
			if (destSec >= fp.dynarray.size(output.sections)) continue;
			auto placedSec = &output.sections[destSec];
			immutable alignVal = placedSec.alignment > 16 ? 16 : placedSec.alignment;
			if (placedSize(*placedSec) != 0 && !alignPlacedSection(*placedSec, alignVal)) {
				evaluation.refused = true;
				return false;
			}
			immutable startOffset = placedSize(*placedSec);
			immutable partSize = (placedSec.flags & SectionFlags.zeroFilled) != 0 ? part.reserved : fp.dynarray.size(part.bytes);
			if (!recordedSymbol && item.symbol != ecrs.registry.invalidEntity && findPlacedSymbol(output, item.symbol) is null) {
				if (!addPlacedSymbol(evaluation, mangle, output, item.symbol, destSec, startOffset, partSize, PlacedSymbolKind.declaration, null, item.loweredRoot)) return false;
				recordedSymbol = true;
			}
			if ((placedSec.flags & SectionFlags.zeroFilled) != 0) placedSec.reserved += part.reserved;
			else if (!fp.dynarray.concatenate(placedSec.bytes, fp.dynarray.slice(part.bytes))) {
				evaluation.refused = true;
				return false;
			}
			foreach (ref reloc; fp.dynarray.slice(item.contribution.relocations)) {
				if (reloc.section != part.section) continue;
				Relocation adjusted = reloc;
				adjusted.section = destSec;
				adjusted.offset += startOffset;
				if (!fp.dynarray.pushBack(pendingRelocs, adjusted)) {
					evaluation.refused = true;
					return false;
				}
			}
			foreach (ref localLabel; fp.dynarray.slice(item.contribution.localLabels)) {
				if (localLabel.section != part.section || findPlacedSymbol(output, localLabel.entity) !is null) continue;
				if (!addPlacedSymbol(evaluation, mangle, output, localLabel.entity, destSec, startOffset + localLabel.startOffset, 0, PlacedSymbolKind.localLabel, null, ecrs.registry.invalidEntity))
					return false;
			}
			if (!appendContributionSpans(evaluation, *item.contribution, item.symbol, part.section, destSec, startOffset, partSize, output.spans))
				return false;
		}
	}
	return true;
}

private bool appendContributionSpans(ref doir.core.evaluation.Evaluation evaluation, ref const Contribution contribution, ecrs.registry.EntityId symbol, size_t sourceSection, size_t destSection, ulong startOffset, ulong partSize, ref fp.dynarray.DynamicArray!SpanEntry output) {
	bool sawSymbol = false;
	foreach (ref span; fp.dynarray.slice(contribution.spans)) {
		if (span.section != sourceSection) continue;
		if (span.entity == symbol) sawSymbol = true;
		SpanEntry adjusted = SpanEntry([span.entity], destSection, span.startOffset + startOffset, span.endOffset + startOffset);
		if (!fp.dynarray.pushBack(output, adjusted)) {
			evaluation.refused = true;
			return false;
		}
	}
	if (!sawSymbol && symbol != ecrs.registry.invalidEntity && partSize > 0) {
		if (!fp.dynarray.pushBack(output, SpanEntry([symbol], destSection, startOffset, startOffset + partSize))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private bool placeImportedSymbols(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] importedCallees, const(Relocation)[] pendingRelocs, MangleDispatch mangle, ref PlacedObject output) {
	foreach (entity; importedCallees) {
		if (!recordImportedEntity(evaluation, entity, mangle, output)) return false;
	}
	foreach (ref reloc; pendingRelocs) {
		if (!recordImportedEntity(evaluation, reloc.target, mangle, output)) return false;
	}
	return true;
}

private bool recordImportedEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, MangleDispatch mangle, ref PlacedObject output) {
	if (entity == ecrs.registry.invalidEntity || findPlacedSymbol(output, entity) !is null) return true;
	const imported = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, entity);
	if (imported is null) {
		if (!doir.core.types.isExternDataDeclaration(*evaluation.store, entity)
			&& !doir.core.types.isExternFunctionPrototype(*evaluation.store, entity))
			return true;
		return addPlacedSymbol(evaluation, mangle, output, entity, 0, 0, 0, PlacedSymbolKind.imported, null);
	}
	const(char)[] libPath = null;
	const library = ecrs.context.findComponent!(doir.core.components.types.Library)(*evaluation.store, imported.library);
	if (library !is null && fp.dynarray.size(library.paths) != 0 && evaluation.strings !is null)
		libPath = doir.core.strings.text(*evaluation.strings, library.paths[0]);
	return addPlacedSymbol(evaluation, mangle, output, entity, 0, 0, 0, PlacedSymbolKind.imported, libPath);
}

private ecrs.registry.EntityId findRootExportForStaticSlot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId slotEntity) {
	if (evaluation.program == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	auto store = evaluation.store;
	const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*store, slotEntity);
	if (slot is null) return ecrs.registry.invalidEntity;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, evaluation.program);
	if (rootBlock !is null) {
		foreach (entry; fp.dynarray.slice(rootBlock.related)) {
			if ((doir.core.types.flagsAt(evaluation, entry, doir.core.positions.end) & doir.core.components.ast.Flags.Export) == 0)
				continue;
			immutable resolved = doir.core.types.through(*store, entry);
			if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, resolved)) {
				if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer
					&& folded.entity == slotEntity && folded.bits == 0)
					return entry;
			}
		}
	}
	if (slot.site != ecrs.registry.invalidEntity && slot.site != slotEntity
		&& doir.core.modifiers.rootOf(*store, slot.site) == evaluation.program
		&& (doir.core.types.flagsAt(evaluation, slot.site, doir.core.positions.end) & doir.core.components.ast.Flags.Export) != 0)
		return slot.site;
	return ecrs.registry.invalidEntity;
}

/// Reports whether `slotEntity` is a root-exported non-hidden static slot that shared libraries must access via GOT (`O-Visibility`, ELF copy relocations).
package(doir.core) bool isInterposableStaticSlot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId slotEntity) {
	if (findRootExportForStaticSlot(evaluation, slotEntity) == ecrs.registry.invalidEntity) return false;
	immutable meta = doir.core.attributes.effectiveLinkerMetadataOf(*evaluation.store, slotEntity);
	return meta.isNull || meta.get.visibility != doir.core.components.types.LinkerVisibility.hidden;
}

private bool noEnclosingNamespaceInternal(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	auto cursor = entity;
	foreach (_; 0 .. doir.core.limits.maxNesting) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == evaluation.program)
			return true;
		cursor = parent.parent;
		immutable pFlags = doir.core.types.flagsAt(evaluation, cursor, doir.core.positions.end);
		if ((pFlags & doir.core.components.ast.Flags.Internal) != 0) return false;
	}
	return false;
}

private bool isRootExportedSymbol(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity || evaluation.program == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	if (doir.core.modifiers.rootOf(*store, entity) == evaluation.program) {
		immutable entFlags = doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end);
		if ((entFlags & doir.core.components.ast.Flags.Internal) != 0) return false;
		if ((entFlags & doir.core.components.ast.Flags.Export) != 0 && noEnclosingNamespaceInternal(evaluation, entity)) return true;
	}
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, evaluation.program);
	if (rootBlock is null) return false;
	foreach (entry; fp.dynarray.slice(rootBlock.related)) {
		immutable entryFlags = doir.core.types.flagsAt(evaluation, entry, doir.core.positions.end);
		if ((entryFlags & doir.core.components.ast.Flags.Export) == 0 || (entryFlags & doir.core.components.ast.Flags.Internal) != 0)
			continue;
		if (doir.core.types.through(*store, entry) == entity) return true;
	}
	return findRootExportForStaticSlot(evaluation, entity) != ecrs.registry.invalidEntity;
}

private bool resolvePlacedSymbolName(ref doir.core.evaluation.Evaluation evaluation, MangleDispatch mangle, ecrs.registry.EntityId entity, ecrs.registry.EntityId entry, PlacedSymbolKind kind, ref fp.string.String outName) {
	const explicitText = explicitSymbolNameText(evaluation, entity);
	if (explicitText.length != 0) return cloneSymbolName(evaluation, explicitText, outName);
	if (kind != PlacedSymbolKind.localLabel && entity != evaluation.program && mangle.hook !is null) {
		immutable mangleTarget = mangleTargetOf(evaluation, entity);
		if (mangleTarget != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.ast.Name)(*evaluation.store, mangleTarget)) {
			immutable manglerOv = doir.core.attributes.effectiveManglerOf(*evaluation.store, entity);
			if (!manglerOv.isNull && manglerOv.get.mode == doir.core.components.types.ManglerMode.hook && manglerOv.get.mangler != ecrs.registry.invalidEntity) {
				immutable outcome = mangle.hook(mangle.context, evaluation, manglerOv.get.mangler, mangleTarget, outName);
				if (outcome == SymbolMangleOutcome.failed) return false;
				if (outcome == SymbolMangleOutcome.mangled) return true;
			}
		}
	}
	const plainText = symbolNameText(evaluation, entity, entry);
	return plainText.length == 0 ? true : cloneSymbolName(evaluation, plainText, outName);
}

private bool cloneSymbolName(ref doir.core.evaluation.Evaluation evaluation, const(char)[] text, ref fp.string.String outName) {
	const copied = fp.string.clone(text);
	if (copied.isNull) {
		evaluation.refused = true;
		return false;
	}
	outName = fp.string.String(cast(char*) copied.get.ptr);
	return true;
}

private const(char)[] explicitSymbolNameText(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (evaluation.strings is null) return null;
	if (const renamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, entity))
		return doir.core.strings.text(*evaluation.strings, renamed.value);
	immutable expDecl = findRootExportForStaticSlot(evaluation, entity);
	if (expDecl != ecrs.registry.invalidEntity) {
		if (const expRenamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, expDecl))
			return doir.core.strings.text(*evaluation.strings, expRenamed.value);
	}
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, entity)) {
		if (const siteRenamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, slot.site))
			return doir.core.strings.text(*evaluation.strings, siteRenamed.value);
	}
	return null;
}

private ecrs.registry.EntityId mangleTargetOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (ecrs.context.hasComponent!(doir.core.components.ast.Name)(*evaluation.store, entity))
		return entity;
	immutable expDecl = findRootExportForStaticSlot(evaluation, entity);
	if (expDecl != ecrs.registry.invalidEntity) return expDecl;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, entity))
		return slot.site;
	return ecrs.registry.invalidEntity;
}

private bool placeAliasSymbols(ref doir.core.evaluation.Evaluation evaluation, MangleDispatch mangle, ref PlacedObject output) {
	if (evaluation.strings is null) return true;
	auto store = evaluation.store;
	immutable metaId = ecrs.registry.componentId!(doir.core.components.types.LinkerMetadata)();
	auto storage = metaId == fp.pointer.notFound ? null : ecrs.context.getStorage(*store, metaId);
	if (storage is null) return true;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const meta = ecrs.context.getComponent!(doir.core.components.types.LinkerMetadata)(*store, owner);
		if (meta.aliasTarget == doir.core.strings.unnamed) continue;
		if (findPlacedSymbol(output, owner) !is null) continue;
		const targetName = doir.core.strings.text(*evaluation.strings, meta.aliasTarget);
		if (targetName.length == 0) continue;
		size_t targetIdx = fp.pointer.notFound;
		foreach (index, ref existing; fp.dynarray.slice(output.symbols)) {
			if (!existing.isImported && fp.string.slice(existing.name) == targetName) {
				targetIdx = index;
				break;
			}
		}
		if (targetIdx == fp.pointer.notFound) continue;
		immutable tSec = output.symbols[targetIdx].section;
		immutable tOff = output.symbols[targetIdx].offset;
		immutable tSize = output.symbols[targetIdx].size;
		if (!addPlacedSymbol(evaluation, mangle, output, owner, tSec, tOff, tSize, PlacedSymbolKind.declaration, null))
			return false;
	}
	return true;
}

private bool addPlacedSymbol(ref doir.core.evaluation.Evaluation evaluation, MangleDispatch mangle, ref PlacedObject output, ecrs.registry.EntityId entity, size_t section, ulong offset, ulong symSize, PlacedSymbolKind kind, const(char)[] libPath, ecrs.registry.EntityId loweredRoot = ecrs.registry.invalidEntity) {
	PlacedSymbol sym;
	sym.entity = entity;
	sym.loweredRoot = loweredRoot;
	sym.section = section;
	sym.offset = offset;
	sym.size = symSize;
	sym.isImported = kind == PlacedSymbolKind.imported;
	sym.isExported = kind == PlacedSymbolKind.declaration && isRootExportedSymbol(evaluation, entity);
	if (!resolvePlacedSymbolName(evaluation, mangle, entity, output.entry, kind, sym.name))
		return false;
	if (libPath.length != 0) {
		const copiedLib = fp.string.clone(libPath);
		if (copiedLib.isNull) {
			fp.string.free(sym.name);
			evaluation.refused = true;
			return false;
		}
		sym.libraryPath = fp.string.String(cast(char*) copiedLib.get.ptr);
	}
	if (!fp.dynarray.pushBack(output.symbols, sym)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private const(char)[] symbolNameText(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ecrs.registry.EntityId entry) {
	if (evaluation.strings is null) return entity == entry ? "_start" : null;
	if (const renamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, entity))
		return doir.core.strings.text(*evaluation.strings, renamed.value);
	if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entity))
		return doir.core.strings.text(*evaluation.strings, named.value);
	immutable expDecl = findRootExportForStaticSlot(evaluation, entity);
	if (expDecl != ecrs.registry.invalidEntity) {
		if (const expRenamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, expDecl))
			return doir.core.strings.text(*evaluation.strings, expRenamed.value);
		if (const expNamed = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, expDecl))
			return doir.core.strings.text(*evaluation.strings, expNamed.value);
	}
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, entity)) {
		if (const siteRenamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*evaluation.store, slot.site))
			return doir.core.strings.text(*evaluation.strings, siteRenamed.value);
	}
	return entity == entry ? "_start" : null;
}

private void assignSectionAddresses(ref const Emission emission, ref PlacedObject output, ulong customSectionAlign = 1, size_t zeroSec = fp.pointer.notFound, size_t tlsZeroSec = fp.pointer.notFound) {
	ulong cursor = 0;
	foreach (i, ref sec; fp.dynarray.slice(output.sections)) {
		if (i < fp.dynarray.size(emission.sections) && emission.sections[i].hasFixedAddress)
			sec.address = emission.sections[i].fixedAddress;
		else {
			ulong effAlign = sec.alignment == 0 ? 1 : sec.alignment;
			if (customSectionAlign > effAlign && placedSize(sec) > 0 && i != zeroSec && i != tlsZeroSec)
				effAlign = customSectionAlign;
			sec.address = fp.algorithms.alignUp(cursor, effAlign);
		}
		immutable end = sec.address + placedSize(sec);
		if (end > cursor) cursor = end;
	}
}

private struct RelocationContext {
	bool bigEndian = false;
	size_t codeSection = fp.pointer.notFound;
	size_t tlsDataSection = fp.pointer.notFound;
	size_t tlsZeroSection = fp.pointer.notFound;
	bool tlsNegativeOffset = true;
	bool keepAllRelocations = false;
	bool keepDataAbsRelocations = false;
	bool allowUnboundExternal = false;
	TargetRelocationHook targetRelocHook = null;
	void* targetRelocContext = null;
}

private bool resolveRelocations(ref doir.core.evaluation.Evaluation evaluation, const(Relocation)[] pendingRelocs, ref RelocationContext context, ref PlacedObject output) @trusted {
	foreach (ref reloc; pendingRelocs) {
		if (reloc.section >= fp.dynarray.size(output.sections)) {
			cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: relocation refers to an unknown section", "pass a section created by `compiler.sections.make`");
			return false;
		}
		const targetSym = findPlacedSymbol(output, reloc.target);
		if (targetSym is null) {
			cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: relocation targets a symbol with no placed definition or import", "relocate only against a defined function, static slot, section pointer, or imported symbol");
			return false;
		}
		if (targetSym.isImported && fp.string.slice(targetSym.libraryPath).length == 0 && !context.allowUnboundExternal
			&& !ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, targetSym.entity)) {
			cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "I-Extern: unresolved external symbol has no definition or library binding", "define a body, bind it with `load_from_library`, or emit a relocatable object (`.o`) or shared library (`.so`)");
			return false;
		}
		immutable bool isTargetDefined = cast(ulong) reloc.kind >= firstTargetRelocationKind;
		immutable keepDataReloc = !isTargetDefined && context.keepDataAbsRelocations
			&& reloc.section != context.codeSection
			&& (output.sections[reloc.section].flags & SectionFlags.executable) == 0
			&& (reloc.kind == RelocationKind.absolute64 || reloc.kind == RelocationKind.absolute32);
		if (context.keepAllRelocations || targetSym.isImported || keepDataReloc
			|| (!isTargetDefined && (reloc.kind == RelocationKind.threadLocalIndirectOffset32 || reloc.kind == RelocationKind.gotPcRelative32))) {
			if (!fp.dynarray.pushBack(output.relocations, reloc)) {
				evaluation.refused = true;
				return false;
			}
			continue;
		}
		if (isTargetDefined) {
			if (context.targetRelocHook !is null) {
				auto section = &output.sections[reloc.section];
				auto buffer = fp.dynarray.slice(section.bytes);
				immutable ulong targetAddr = output.sections[targetSym.section].address + targetSym.offset;
				immutable ulong patchAddr = section.address + reloc.offset;
				final switch (context.targetRelocHook(context.targetRelocContext, evaluation, reloc, targetAddr, patchAddr, buffer.ptr, buffer.length)) {
					case TargetRelocationOutcome.resolved:
						continue;
					case TargetRelocationOutcome.unresolved:
						break;
					case TargetRelocationOutcome.failed:
						return false;
				}
			}
			if (!fp.dynarray.pushBack(output.relocations, reloc)) {
				evaluation.refused = true;
				return false;
			}
			continue;
		}
		if (!patchRelocation(evaluation, reloc, *targetSym, context, output)) return false;
	}
	return true;
}

private long computeTlsOffset(ref const RelocationContext context, ref const PlacedSymbol targetSym, ref const PlacedObject output) {
	immutable bool hasTdata = context.tlsDataSection != fp.pointer.notFound
		&& context.tlsDataSection < fp.dynarray.size(output.sections)
		&& placedSize(output.sections[context.tlsDataSection]) != 0;
	immutable bool hasTbss = context.tlsZeroSection != fp.pointer.notFound
		&& context.tlsZeroSection < fp.dynarray.size(output.sections)
		&& placedSize(output.sections[context.tlsZeroSection]) != 0;
	ulong tlsBaseAddr = output.sections[targetSym.section].address;
	if (hasTdata) tlsBaseAddr = output.sections[context.tlsDataSection].address;
	else if (hasTbss) tlsBaseAddr = output.sections[context.tlsZeroSection].address;
	ulong tlsEndAddr = tlsBaseAddr;
	if (hasTdata) {
		immutable tdataEnd = output.sections[context.tlsDataSection].address + placedSize(output.sections[context.tlsDataSection]);
		if (tdataEnd > tlsEndAddr) tlsEndAddr = tdataEnd;
	}
	if (hasTbss) {
		immutable tbssEnd = output.sections[context.tlsZeroSection].address + placedSize(output.sections[context.tlsZeroSection]);
		if (tbssEnd > tlsEndAddr) tlsEndAddr = tbssEnd;
	}
	immutable ulong symAddr = output.sections[targetSym.section].address + targetSym.offset;
	immutable ulong symTlsOffset = symAddr - tlsBaseAddr;
	if (!context.tlsNegativeOffset)
		return cast(long) symTlsOffset;
	ulong tlsAlign = 16;
	if (hasTdata && output.sections[context.tlsDataSection].contentAlignment > tlsAlign)
		tlsAlign = output.sections[context.tlsDataSection].contentAlignment;
	if (hasTbss && output.sections[context.tlsZeroSection].contentAlignment > tlsAlign)
		tlsAlign = output.sections[context.tlsZeroSection].contentAlignment;
	immutable ulong rawTlsSize = tlsEndAddr - tlsBaseAddr;
	immutable ulong alignedTlsSize = fp.algorithms.alignUp(rawTlsSize, tlsAlign);
	return cast(long) symTlsOffset - cast(long) alignedTlsSize;
}

private bool patchRelocation(ref doir.core.evaluation.Evaluation evaluation, ref const Relocation reloc, ref const PlacedSymbol targetSym, ref const RelocationContext context, ref PlacedObject output) {
	auto sec = &output.sections[reloc.section];
	auto buffer = fp.dynarray.slice(sec.bytes);
	immutable ulong targetAddr = output.sections[targetSym.section].address + targetSym.offset;
	immutable ulong patchAddr = sec.address + reloc.offset;
	immutable size_t width = reloc.kind == RelocationKind.absolute64 ? 8 : 4;
	if (reloc.offset > buffer.length || buffer.length - reloc.offset < width) {
		cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: relocation patch site extends past the end of its section", "emit enough placeholder bytes before recording a relocation at this offset");
		return false;
	}
	ulong encoded = 0;
	final switch (reloc.kind) {
		case RelocationKind.absolute64:
			encoded = cast(ulong) (cast(long) targetAddr + reloc.addend);
			break;
		case RelocationKind.absolute32:
			immutable long val32 = cast(long) targetAddr + reloc.addend;
			if (val32 < int.min || val32 > cast(long) uint.max) {
				cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: 32-bit absolute relocation target address does not fit in 32 bits", "use `compiler.relocations.absolute_64` or place the target below 4 GiB");
				return false;
			}
			encoded = cast(uint) val32;
			break;
		case RelocationKind.pcRelative32:
			immutable long disp = cast(long) targetAddr + reloc.addend - cast(long) patchAddr;
			if (disp < int.min || disp > int.max) {
				cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: 32-bit PC-relative relocation displacement is out of signed 32-bit range", "place the target within 2 GiB of the call or load site");
				return false;
			}
			encoded = cast(uint) cast(int) disp;
			break;
		case RelocationKind.threadLocalOffset32:
			immutable long tlsDisp = computeTlsOffset(context, targetSym, output) + reloc.addend;
			if (tlsDisp < int.min || tlsDisp > int.max) {
				cast(void) doir.core.evaluation.report(evaluation, reloc.site, diagnose.Kind.error, "O-Reloc: 32-bit TLS offset displacement is out of signed 32-bit range", "keep the static TLS segment under 2 GiB");
				return false;
			}
			encoded = cast(uint) cast(int) tlsDisp;
			break;
		case RelocationKind.threadLocalIndirectOffset32, RelocationKind.gotPcRelative32:
			return false;
	}
	immutable pos = cast(size_t) reloc.offset;
	foreach (byteIdx; 0 .. width) {
		immutable shift = (context.bigEndian ? (width - 1 - byteIdx) : byteIdx) * 8;
		buffer[pos + byteIdx] = cast(ubyte) ((encoded >> shift) & 0xFF);
	}
	return true;
}

private bool alignPlacedSection(ref PlacedSection section, ulong alignment) {
	immutable effective = alignment == 0 ? 1 : alignment;
	immutable current = placedSize(section);
	immutable aligned = fp.algorithms.alignUp(current, effective);
	immutable pad = aligned - current;
	if (pad == 0) return true;
	if ((section.flags & SectionFlags.zeroFilled) != 0) {
		section.reserved += pad;
		return true;
	}
	immutable start = fp.dynarray.size(section.bytes);
	if (fp.dynarray.resize(section.bytes, cast(size_t) (start + pad)) is null) return false;
	fp.dynarray.slice(section.bytes)[start .. $] = 0;
	return true;
}

private size_t findObjectSection(ref doir.core.evaluation.Evaluation evaluation, ref const Emission emission, ecrs.registry.EntityId target, string roleName) {
	if (target == ecrs.registry.invalidEntity || evaluation.strings is null) return fp.pointer.notFound;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, target);
	if (block is null) return fp.pointer.notFound;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "object") continue;
		const nsBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (nsBlock is null) continue;
		foreach (member; fp.dynarray.slice(nsBlock.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName is null || doir.core.strings.text(*evaluation.strings, memberName.value) != roleName) continue;
			immutable directTarget = doir.core.types.through(*evaluation.store, member);
			if (const directValue = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, directTarget)) {
				if (directValue.kind == doir.core.components.semantics.ComptimeKind.integer && directValue.bits < fp.dynarray.size(emission.sections))
					return cast(size_t) directValue.bits;
			}
			const resolved = doir.core.resolution.alpha(evaluation, member, member, null);
			immutable targetEntity = resolved.outcome == doir.core.resolution.Outcome.found ? doir.core.types.demandThrough(evaluation, resolved.entity) : doir.core.types.demandThrough(evaluation, member);
			const foundValue = doir.core.folding.valueOf(evaluation, targetEntity);
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer && foundValue.get.bits < fp.dynarray.size(emission.sections))
				return cast(size_t) foundValue.get.bits;
		}
	}
	return fp.pointer.notFound;
}

private ulong targetObjectInteger(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, string memberRole, ulong fallback) {
	if (target == ecrs.registry.invalidEntity || evaluation.strings is null) return fallback;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, target);
	if (block is null) return fallback;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "object") continue;
		const nsBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (nsBlock is null) continue;
		foreach (member; fp.dynarray.slice(nsBlock.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName is null || doir.core.strings.text(*evaluation.strings, memberName.value) != memberRole) continue;
			immutable directTarget = doir.core.types.through(*evaluation.store, member);
			if (const directValue = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, directTarget)) {
				if (directValue.kind == doir.core.components.semantics.ComptimeKind.integer) return directValue.bits;
			}
			const resolved = doir.core.resolution.alpha(evaluation, member, member, null);
			immutable targetEntity = resolved.outcome == doir.core.resolution.Outcome.found ? doir.core.types.demandThrough(evaluation, resolved.entity) : doir.core.types.demandThrough(evaluation, member);
			const foundValue = doir.core.folding.valueOf(evaluation, targetEntity);
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer) return foundValue.get.bits;
		}
	}
	return fallback;
}

private ulong targetByteOrder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	if (target == ecrs.registry.invalidEntity || evaluation.strings is null) return 0;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, target);
	if (block is null) return 0;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "machine") continue;
		const nsBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (nsBlock is null) continue;
		foreach (member; fp.dynarray.slice(nsBlock.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName is null || doir.core.strings.text(*evaluation.strings, memberName.value) != "byte_order") continue;
			const resolved = doir.core.resolution.alpha(evaluation, member, member, null);
			immutable targetEntity = resolved.outcome == doir.core.resolution.Outcome.found ? doir.core.types.demandThrough(evaluation, resolved.entity) : doir.core.types.demandThrough(evaluation, member);
			const foundValue = doir.core.folding.valueOf(evaluation, targetEntity);
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer) return foundValue.get.bits;
		}
	}
	return 0;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.paste;
	static import doir.core.positions;
	static import doir.core.semantics;

	// A builtin block with the output builtins over two base types, as `reference/compiler.doir` declares them.
	private enum builtinText = "type : type = {}\nnamespace : type = {}\ncompiler : namespace = {\n\tbase_type : (size_bits: pointer_sized, align_bits: pointer_sized) -> type\n\tcomptime_base_type : (size_bits: pointer_sized, align_bits: pointer_sized) -> type\n\tpointer : (T: type) -> type\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n\t%8 : pointer_sized = 8\n\tbyte : type = base_type(%8, %8)\n\tbyte_pointer : type = pointer(byte)\n\tsection : type = comptime_base_type(%64, %64)\n"
		~ "\temit_artifact : (s: section, path: byte_pointer) -> section\n\tsections : namespace = {\n\t\tmake : (name: byte_pointer, flags: pointer_sized, alignment: pointer_sized) -> section\n\t\tcopy : (into: section, source: section) -> section\n\t\tsize : (s: section) -> pointer_sized\n\t}\n"
		~ "\temit : (s: section, b: byte) -> byte\n\temit_bytes : (s: section, bytes: byte_pointer) -> byte\n\temit_bits : (s: section, value: pointer_sized, count: pointer_sized) -> pointer_sized\n\treserve : (s: section, size: pointer_sized) -> pointer_sized\n"
		~ "\tposition : (s: section) -> pointer_sized\n\tpatch : (s: section, offset: pointer_sized, b: byte) -> byte\n"
		~ "\tassembler : namespace = {\n\t\tmost_significant_first : pointer_sized = 0\n\t\tleast_significant_first : pointer_sized = 1\n\t\tbit_order : (order: pointer_sized) -> pointer_sized\n\t}\n}\n";

	// The program's prelude: a section `s` with flags `f` and alignment `a`, and the numbers the tests write.
	private enum preludeText = "n : compiler.byte_pointer = \"s\"\nf : compiler.pointer_sized = 0\na : compiler.pointer_sized = 1\ns : compiler.section = compiler.sections.make(n, f, a)\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		Emission emission;
		ecrs.registry.EntityId root;
	}

	// Parses `text` after the prelude, and the builtin block, and evaluates the builtin block under the full profile.
	private void setUp(ref Fixture fixture, const(char)[] text) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.evaluation.profile = doir.core.profile.Profile.full;
		fixture.evaluation.builtinHook = &fold;
		fixture.evaluation.builtinContext = &fixture.emission;
		auto program = fp.string.joined(preludeText, text).get;
		scope(exit) fp.string.free(program);
		fixture.root = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, fp.string.slice(program)).get.root;
		immutable builtin = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, builtinText).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "program level adds");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, builtin), "builtin level adds");
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(fixture.evaluation, builtin), "the builtin level evaluates");
		fixture.evaluation.pendingAt = ecrs.registry.invalidEntity; // what the builtin level leaves pending is not the program's
	}

	// Evaluates the program; false only on a refusal, its errors reported.
	private bool evaluateProgram(ref Fixture fixture) {
		return doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(fixture.evaluation, fixture.root);
	}

	private bool run(ref Fixture fixture, const(char)[] text) {
		setUp(fixture, text);
		return evaluateProgram(fixture);
	}

	private void tearDown(ref Fixture fixture) {
		free(fixture.emission);
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	private const(doir.core.diagnostics.Diagnostic)[] diagnosticsOf(ref Fixture fixture) {
		return fp.dynarray.slice(fixture.evaluation.diagnostics);
	}

	private ecrs.registry.EntityId entry(ref Fixture fixture, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related[i];
	}
}

@system unittest { // whole bytes need no bit order; emit_bytes writes a string; ModRM as 2, 3 and 3 bits, most significant first, is one byte (O-Bits)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "h : compiler.byte = 0x48\n_ : compiler.byte = compiler.emit(s, h)\nt : compiler.byte_pointer = \"i!\"\n_ : compiler.byte = compiler.emit_bytes(s, t)\n"
		~ "_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.most_significant_first)\nm : compiler.pointer_sized = 3\nw2 : compiler.pointer_sized = 2\nr : compiler.pointer_sized = 1\nz : compiler.pointer_sized = 0\nw3 : compiler.pointer_sized = 3\n"
		~ "_ : compiler.pointer_sized = compiler.emit_bits(s, m, w2)\n_ : compiler.pointer_sized = compiler.emit_bits(s, r, w3)\n_ : compiler.pointer_sized = compiler.emit_bits(s, z, w3)\nat : compiler.pointer_sized = compiler.position(s)\n"), "the program evaluates");
	assert(diagnosticsOf(fixture).length == 0, "nothing is reported");
	assert(fixture.evaluation.pendingAt == ecrs.registry.invalidEntity, "and nothing is pending");
	immutable ubyte[4] expected = [0x48, 'i', '!', 0xC8];
	assert(contents(fixture.emission.sections[0]) == expected[], "the bytes are written in order, ModRM whole");
	assert(fp.dynarray.size(fixture.emission.sections) == 1, "one section is made");
	assert(fp.string.slice(fixture.emission.sections[0].name) == "s", "the section keeps its name");
	immutable at = ecrs.context.getComponent!(doir.core.components.semantics.Comptime)(fixture.store, entry(fixture, 17));
	assert(at.bits == 4, "position is the size of the contribution");
	assert(fixture.emission.bitOrder == BitOrder.mostSignificantFirst, "the declared order is kept");
}

@system unittest { // least significant first lays a 32-bit word out little-endian; patch overwrites a written byte; reserve appends zeros (O-Bits, O-Fixup)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.least_significant_first)\nword : compiler.pointer_sized = 0x11223344\nw32 : compiler.pointer_sized = 32\n"
		~ "_ : compiler.pointer_sized = compiler.emit_bits(s, word, w32)\none : compiler.pointer_sized = 1\nb : compiler.byte = 0xAA\n_ : compiler.byte = compiler.patch(s, one, b)\ntwo : compiler.pointer_sized = 2\nstart : compiler.pointer_sized = compiler.reserve(s, two)\n"), "the program evaluates");
	assert(diagnosticsOf(fixture).length == 0, "nothing is reported");
	assert(fixture.evaluation.pendingAt == ecrs.registry.invalidEntity, "and nothing is pending");
	immutable ubyte[6] expected = [0x44, 0xAA, 0x22, 0x11, 0, 0];
	assert(contents(fixture.emission.sections[0]) == expected[], "the word is little-endian, byte 1 patched, two zeros reserved");
	assert(ecrs.context.getComponent!(doir.core.components.semantics.Comptime)(fixture.store, entry(fixture, 12)).bits == 4, "reserve gives where its zeros start");
}

@system unittest { // a zero-filled section takes reserve and no other write; a partial byte without a bit order, or at position, is reported (O-Section, O-Bits, O-Fixup)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "zn : compiler.byte_pointer = \".bss\"\nzf : compiler.pointer_sized = 4\nzeros : compiler.section = compiler.sections.make(zn, zf, a)\nk : compiler.pointer_sized = 64\n_ : compiler.pointer_sized = compiler.reserve(zeros, k)\n"
		~ "one : compiler.byte = 1\n_ : compiler.byte = compiler.emit(zeros, one)\nthree : compiler.pointer_sized = 3\n_ : compiler.pointer_sized = compiler.emit_bits(s, three, three)\n"), "the program evaluates, its errors reported");
	auto reported = diagnosticsOf(fixture);
	assert(reported.length == 2, "the write to the zero-filled section and the unordered partial byte");
	assert(fp.string.startsWith(fp.string.slice(reported[0].message), "O-Section: "), "a zero-filled write is O-Section");
	assert(reported[0].subject == entry(fixture, 10), "it is reported at the write");
	assert(fp.dynarray.size(reported[0].annotations) == 1, "it annotates the section's make");
	assert(reported[0].annotations[0].target == entry(fixture, 6), "the annotation is at the make");
	assert(fp.string.slice(reported[0].hint) == "grow it with `compiler.reserve` instead", "the hint names reserve");
	assert(fp.string.startsWith(fp.string.slice(reported[1].message), "O-Bits: "), "an unordered partial byte is O-Bits");
	assert(fp.string.contains(fp.string.slice(reported[1].hint), "bit_order"), "the hint names bit_order");
	assert(size(fixture.emission.sections[1]) == 64, "reserve grows the zero-filled section");
	assert(contents(fixture.emission.sections[1]).length == 0, "and gives it no bytes");
}

@system unittest { // position inside a byte, a patch past the contribution, a count of 0, two bit orders, and an unended byte are reported (O-Fixup, O-Bits)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.most_significant_first)\n_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.most_significant_first)\n"
		~ "v : compiler.pointer_sized = 5\nthree : compiler.pointer_sized = 3\nnone : compiler.pointer_sized = 0\n_ : compiler.pointer_sized = compiler.emit_bits(s, v, none)\n"
		~ "_ : compiler.pointer_sized = compiler.emit_bits(s, v, three)\n_ : compiler.pointer_sized = compiler.position(s)\n"), "the program evaluates, its errors reported");
	assert(!finishContributions(fixture.evaluation, fixture.emission), "the section ends inside a byte");
	auto reported = diagnosticsOf(fixture);
	assert(reported.length == 3, "two bit orders, a count of 0, and position in a byte, which the end does not report again");
	assert(fp.string.startsWith(fp.string.slice(reported[0].message), "O-Bits: "), "a second bit order is O-Bits");
	assert(reported[0].annotations[0].target == entry(fixture, 4), "it annotates the first declaration");
	assert(fp.string.contains(fp.string.slice(reported[1].message), "not 0"), "a count of 0 names it");
	assert(fp.string.startsWith(fp.string.slice(reported[2].message), "O-Fixup: "), "position in a byte is O-Fixup");
	assert(fp.string.contains(fp.string.slice(reported[2].message), "5 still missing"), "it gives the bits still missing");
	assert(reported[2].annotations[0].target == entry(fixture, 10), "it annotates the write that left the byte");

	Fixture unended;
	scope(exit) tearDown(unended);
	assert(run(unended, "_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.least_significant_first)\nv : compiler.pointer_sized = 5\nthree : compiler.pointer_sized = 3\n_ : compiler.pointer_sized = compiler.emit_bits(s, v, three)\n"), "the program evaluates");
	assert(!finishContributions(unended.evaluation, unended.emission), "a section left inside a byte is reported at the end");
	assert(diagnosticsOf(unended).length == 1, "once");
	assert(diagnosticsOf(unended)[0].subject == entry(unended, 7), "at the write that left the byte");
	assert(fp.string.slice(diagnosticsOf(unended)[0].hint) == partialByteHint, "with the hint to finish the byte");
	assert(diagnosticsOf(unended)[0].annotations[0].target == entry(unended, 3), "annotating the section's make");

	Fixture past;
	scope(exit) tearDown(past);
	assert(run(past, "p : compiler.byte = 0\n_ : compiler.byte = compiler.emit(s, p)\nfar : compiler.pointer_sized = 1\nt : compiler.byte = 0xEB\n_ : compiler.byte = compiler.patch(s, far, t)\n"), "the program evaluates, its errors reported");
	assert(diagnosticsOf(past).length == 1, "the patch past the contribution");
	assert(fp.string.contains(fp.string.slice(diagnosticsOf(past)[0].message), "past the 1 bytes"), "it gives the contribution's size");
}

@system unittest { // artifacts: a relative path is recorded; an absolute one, one through `..`, and one written twice are reported, the last annotating both (O-Artifact)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "good : compiler.byte_pointer = \"out/image.bin\"\n_ : compiler.section = compiler.emit_artifact(s, good)\nagain : compiler.byte_pointer = \"out/image.bin\"\n_ : compiler.section = compiler.emit_artifact(s, again)\n"
		~ "root : compiler.byte_pointer = \"/tmp/x\"\n_ : compiler.section = compiler.emit_artifact(s, root)\nup : compiler.byte_pointer = \"a/../../x\"\n_ : compiler.section = compiler.emit_artifact(s, up)\n"), "the program evaluates, its errors reported");
	assert(fp.dynarray.size(fixture.emission.artifacts) == 1, "only the good path is recorded");
	assert(fp.string.slice(fixture.emission.artifacts[0].path) == "out/image.bin", "with its path");
	auto reported = diagnosticsOf(fixture);
	assert(reported.length == 3, "the second write, the absolute path and the `..`");
	assert(reported[0].annotations[0].target == entry(fixture, 5), "the second write annotates the first");
	assert(fp.string.contains(fp.string.slice(reported[1].message), "is absolute"), "an absolute path is named");
	assert(fp.string.contains(fp.string.slice(reported[2].message), "`..`"), "a path through `..` is named");
	assert(pathProblem("a//b").length != 0, "an empty component is refused");
	assert(pathProblem("a\\b.bin") is null, "a backslash separates components");
	assert(pathProblem("C:x") == "is absolute", "a drive letter is absolute");
}

@system unittest { // a refused allocation fails the fold and sets refused, leaving the emission consistent; a builtin Phase 6 does not run is pending
	foreach (limit; 0 .. 16) {
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "h : compiler.byte = 1\n_ : compiler.byte = compiler.emit(s, h)\n");
		bool evaluated;
		auto previous = fp.testing.limitAllocations(limit);
		evaluated = evaluateProgram(fixture);
		fp.testing.restoreAllocator(previous);
		assert(evaluated || fixture.evaluation.refused, "a failure is a refusal");
		assert(validateInvariants(fixture.emission), "a refusal leaves the emission consistent");
	}
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "_ : compiler.pointer_sized = compiler.sections.size(s)\n"), "evaluating reports premature placement read");
	assert(diagnosticsOf(fixture).length == 1, "one O-Format error reported before placement");
	assert(fp.string.startsWith(fp.string.slice(diagnosticsOf(fixture)[0].message), "O-Format:"), "reports O-Format when read before place_sections");
}

@system unittest { // placeSections joins aligned contributions, static slots, section pointers, resolves internal relocations, retains imports, and handles refusal
	static assert(ecrs.registry.hasRemapEntities!PlacedSymbol, "PlacedSymbol implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PlacedObject, "PlacedObject implements remapEntities");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	Emission emission;
	scope(exit) free(emission);
	Section codeSec;
	codeSec.name = fp.string.clone(".text").get;
	codeSec.flags = SectionFlags.executable;
	codeSec.alignment = 16;
	codeSec.fixedAddress = 0x401000;
	codeSec.hasFixedAddress = true;
	assert(fp.dynarray.pushBack(emission.sections, codeSec), "adds code section");

	Section roSec;
	roSec.name = fp.string.clone(".rodata").get;
	roSec.flags = 0;
	roSec.alignment = 4096;
	assert(fp.dynarray.pushBack(emission.sections, roSec), "adds rodata section");

	immutable entryEntity = ecrs.context.addEntity(store);
	immutable helperEntity = ecrs.context.addEntity(store);
	immutable importEntity = ecrs.context.addEntity(store);
	immutable libEntity = ecrs.context.addEntity(store);
	immutable secPtrEntity = ecrs.context.addEntity(store);

	doir.core.components.types.Library lib;
	assert(fp.dynarray.pushBack(lib.paths, doir.core.strings.intern(strings, "libc.so.6")), "adds library path");
	assert(ecrs.context.setComponent!(doir.core.components.types.Library)(store, libEntity, lib), "attaches Library");
	assert(ecrs.context.setComponent!(doir.core.components.types.ImportedFrom)(store, importEntity, doir.core.components.types.ImportedFrom([libEntity, importEntity])), "attaches ImportedFrom");
	assert(ecrs.context.setComponent!(doir.core.components.types.SymbolName)(store, importEntity, doir.core.components.types.SymbolName(doir.core.strings.intern(strings, "write"))), "renames import");
	assert(ecrs.context.setComponent!(doir.core.components.types.SectionPointer)(store, secPtrEntity, doir.core.components.types.SectionPointer([secPtrEntity], 1, 4)), "attaches SectionPointer");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, helperEntity, doir.core.components.ast.Name(doir.core.strings.intern(strings, "helper"))), "names helper");

	// Entry contribution: 5-byte call rel32 to helper, 5-byte call rel32 to import, 8-byte abs64 to secPtr (total 18 bytes).
	Contribution entryContrib;
	scope(exit) free(entryContrib);
	SectionContribution entryPart;
	entryPart.section = 0;
	immutable ubyte[18] entryBytes = [0xE8, 0, 0, 0, 0, 0xE8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
	assert(fp.dynarray.concatenate(entryPart.bytes, entryBytes[]), "adds entry bytes");
	assert(fp.dynarray.pushBack(entryContrib.sections, entryPart), "adds entry section part");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryEntity, helperEntity], 0, 1, RelocationKind.pcRelative32, -4)), "reloc to helper");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryEntity, importEntity], 0, 6, RelocationKind.pcRelative32, -4)), "reloc to import");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryEntity, secPtrEntity], 0, 10, RelocationKind.absolute64, 0)), "abs64 to secPtr");

	// Helper contribution: 1-byte ret (0xC3); placed at alignUp(18, 16) == 32.
	Contribution helperContrib;
	scope(exit) free(helperContrib);
	SectionContribution helperPart;
	helperPart.section = 0;
	assert(fp.dynarray.pushBack(helperPart.bytes, cast(ubyte) 0xC3), "adds ret byte");
	assert(fp.dynarray.pushBack(helperContrib.sections, helperPart), "adds helper section part");

	const PlacedContribution[2] items = [
		PlacedContribution(entryEntity, &entryContrib),
		PlacedContribution(helperEntity, &helperContrib),
	];
	immutable ecrs.registry.EntityId[1] imports = [importEntity];
	PlacedObject placed;
	scope(exit) free(placed);
	assert(placeSections(evaluation, emission, ecrs.registry.invalidEntity, entryEntity, items[], imports[], placed), "placement succeeds");
	assert(placed.ok, "placed.ok is true");
	assert(placed.sections[0].address == 0x401000, "code placed at fixed address");
	assert(placed.sections[1].address == 0x402000, "rodata page-aligned after code");
	assert(placedSize(placed.sections[0]) == 33, "18 bytes padded to 32 plus 1-byte helper");
	assert(placed.sections[0].bytes[32] == 0xC3, "helper starts at offset 32");
	// pcRelative32 to helper at 0x401020 from patch at 0x401001 with addend -4 => 32 - 1 - 4 = 27 (0x1B).
	assert(placed.sections[0].bytes[1] == 27, "internal pc_relative_32 patched accurately");
	// abs64 to secPtr at 0x402004 => low bytes 0x04, 0x20, 0x40, 0x00.
	assert(placed.sections[0].bytes[10] == 0x04, "abs64 low byte");
	assert(placed.sections[0].bytes[11] == 0x20, "abs64 second byte");
	assert(placed.sections[0].bytes[12] == 0x40, "abs64 third byte");
	// Only the import relocation survives for the writer.
	assert(fp.dynarray.size(placed.relocations) == 1, "one unresolved import relocation kept");
	assert(placed.relocations[0].target == importEntity, "unresolved relocation targets import");
	assert(placed.relocations[0].offset == 6, "unresolved relocation offset preserved");
	const impSym = findPlacedSymbol(placed, importEntity);
	assert(impSym !is null, "import symbol present");
	assert(impSym.isImported, "import symbol marked imported");
	assert(fp.string.slice(impSym.name) == "write", "M-SymbolName honored");
	assert(fp.string.slice(impSym.libraryPath) == "libc.so.6", "library path recorded");

	// Out-of-range PC-relative relocation reports O-Reloc cleanly.
	{
		Contribution badContrib;
		scope(exit) free(badContrib);
		SectionContribution badPart;
		badPart.section = 0;
		immutable ubyte[5] badBytes = [0xE8, 0, 0, 0, 0];
		assert(fp.dynarray.concatenate(badPart.bytes, badBytes[]), "adds bad bytes");
		assert(fp.dynarray.pushBack(badContrib.sections, badPart), "adds bad section part");
		assert(fp.dynarray.pushBack(badContrib.relocations, Relocation([entryEntity, helperEntity], 0, 1, RelocationKind.pcRelative32, 0x1_0000_0000L)), "out-of-range reloc");
		const PlacedContribution[2] badItems = [
			PlacedContribution(entryEntity, &badContrib),
			PlacedContribution(helperEntity, &helperContrib),
		];
		PlacedObject badPlaced;
		scope(exit) free(badPlaced);
		immutable beforeDiag = fp.dynarray.size(evaluation.diagnostics);
		assert(!placeSections(evaluation, emission, ecrs.registry.invalidEntity, entryEntity, badItems[], null, badPlaced), "out-of-range relocation fails");
		assert(fp.dynarray.size(evaluation.diagnostics) == beforeDiag + 1, "one O-Reloc diagnostic reported");
		assert(fp.string.startsWith(fp.string.slice(evaluation.diagnostics[beforeDiag].message), "O-Reloc:"), "reports O-Reloc");
	}

	// Refusal sweep over placeSections leaves no leaks.
	foreach (limit; 0 .. 16) {
		PlacedObject limited;
		scope(exit) free(limited);
		auto previous = fp.testing.limitAllocations(limit);
		immutable ok = placeSections(evaluation, emission, ecrs.registry.invalidEntity, entryEntity, items[], imports[], limited);
		fp.testing.restoreAllocator(previous);
		assert(ok || evaluation.refused, "failure under budget sets refused");
		evaluation.refused = false;
	}
}

@system unittest { // copy appends a section's bytes, and a zero-filled section's size in zeros; a section copied into itself is reported (O-Format)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	assert(run(fixture, "h : compiler.byte_pointer = \"hi\"\n_ : compiler.byte = compiler.emit_bytes(s, h)\nzn : compiler.byte_pointer = \"z\"\nzf : compiler.pointer_sized = 4\nzeros : compiler.section = compiler.sections.make(zn, zf, a)\n"
		~ "k : compiler.pointer_sized = 3\n_ : compiler.pointer_sized = compiler.reserve(zeros, k)\nfn : compiler.byte_pointer = \"file\"\nfile : compiler.section = compiler.sections.make(fn, f, a)\n"
		~ "_ : compiler.section = compiler.sections.copy(file, s)\n_ : compiler.section = compiler.sections.copy(file, zeros)\n_ : compiler.section = compiler.sections.copy(file, file)\n"), "the program evaluates, its error reported");
	auto reported = diagnosticsOf(fixture);
	assert(reported.length == 1, "only the copy into itself is reported");
	assert(fp.string.startsWith(fp.string.slice(reported[0].message), "O-Format: a section cannot be copied into itself"), "with its rule");
	assert(fp.string.slice(reported[0].hint).length != 0, "and a hint");
	immutable ubyte[5] expected = ['h', 'i', 0, 0, 0];
	assert(contents(fixture.emission.sections[2]) == expected[], "the file holds the bytes, then the zeros");
	static assert(ecrs.registry.hasRemapEntities!SpanEntry, "SpanEntry remaps its entity id");
	static assert(ecrs.registry.hasRemapEntities!PlacedCallTarget, "PlacedCallTarget remaps its entity ids");
}

@system unittest { // Exported StaticSlots propagate root name/export; unbound externs fail in executables and survive in .o/.so (I-Extern)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);
	Emission emission;
	scope(exit) free(emission);

	immutable root = ecrs.context.addEntity(store);
	assert(doir.core.evaluation.addLevel(evaluation, root), "adds program level");
	evaluation.program = root;
	immutable target = ecrs.context.addEntity(store);
	immutable objNs = ecrs.context.addEntity(store);
	Section textSection;
	textSection.name = fp.string.clone(".text").get;
	textSection.flags = SectionFlags.executable;
	textSection.alignment = 16;
	assert(fp.dynarray.pushBack(emission.sections, textSection), "adds text section");
	Section dataSection;
	dataSection.name = fp.string.clone(".data").get;
	dataSection.flags = SectionFlags.writable;
	dataSection.alignment = 16;
	assert(fp.dynarray.pushBack(emission.sections, dataSection), "adds data section");
	immutable size_t codeSec = 0;
	immutable size_t dataSec = 1;
	// Bind target.object.{code, data} so placeStaticSlots places StaticSlot into .data.
	immutable objName = doir.core.strings.intern(strings, "object");
	immutable codeFieldName = doir.core.strings.intern(strings, "code");
	immutable dataFieldName = doir.core.strings.intern(strings, "data");
	immutable codeDecl = ecrs.context.addEntity(store);
	immutable dataDecl = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, objNs, doir.core.components.ast.Name(objName)), "names object");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, codeDecl, doir.core.components.ast.Name(codeFieldName)), "names code");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, dataDecl, doir.core.components.ast.Name(dataFieldName)), "names data");
	assert(ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(store, codeDecl, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], codeSec, doir.core.components.semantics.ComptimeKind.integer)), "binds code section");
	assert(ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(store, dataDecl, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], dataSec, doir.core.components.semantics.ComptimeKind.integer)), "binds data section");
	doir.core.components.ast.Block objBlock;
	assert(fp.dynarray.pushBack(objBlock.related, codeDecl), "adds code field");
	assert(fp.dynarray.pushBack(objBlock.related, dataDecl), "adds data field");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, objNs, objBlock), "sets object block");
	doir.core.components.ast.Block targetBlock;
	assert(fp.dynarray.pushBack(targetBlock.related, objNs), "adds object to target");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, target, targetBlock), "sets target block");

	// Exported root static pointer declaration + StaticSlot.
	immutable slotEntity = ecrs.context.addEntity(store);
	doir.core.components.types.StaticSlot slot;
	slot.role = doir.core.components.types.StaticRole.data;
	slot.sizeBytes = 4;
	slot.alignBytes = 4;
	immutable ubyte[4] payload = [42, 0, 0, 0];
	assert(fp.dynarray.concatenate(slot.bytes, payload[]), "copies payload");
	assert(ecrs.context.setComponent!(doir.core.components.types.StaticSlot)(store, slotEntity, slot), "creates StaticSlot");
	immutable rootStatic = ecrs.context.addEntity(store);
	immutable globalName = doir.core.strings.intern(strings, "doir_global");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, rootStatic, doir.core.components.ast.Parent([root])), "parents rootStatic");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, rootStatic, doir.core.components.ast.Name(globalName)), "names rootStatic");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(store, rootStatic, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Export)), "exports rootStatic");
	assert(ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(store, rootStatic, doir.core.components.semantics.Comptime([slotEntity], 0, doir.core.components.semantics.ComptimeKind.staticPointer)), "binds rootStatic to slot");
	doir.core.components.ast.Block rootBlock;
	assert(fp.dynarray.pushBack(rootBlock.related, rootStatic), "adds rootStatic to root");

	// Unbound extern data declaration (no ImportedFrom).
	immutable i32Type = ecrs.context.addEntity(store);
	immutable ptrType = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, i32Type, doir.core.components.ast.TypeDefinition(32, 32)), "defines i32");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, ptrType, doir.core.components.ast.TypeDefinition(64, 64)), "defines ptrType");
	assert(ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(store, ptrType, doir.core.components.types.PointerInformation([i32Type], 0, doir.core.components.types.PointerKind.pointer)), "marks ptrType");
	immutable extGlobal = ecrs.context.addEntity(store);
	immutable extName = doir.core.strings.intern(strings, "c_global");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, extGlobal, doir.core.components.ast.Parent([root])), "parents extGlobal");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(store, extGlobal, doir.core.components.ast.Name(extName)), "names extGlobal");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, extGlobal, doir.core.components.ast.TypeOf([ptrType])), "types extGlobal");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(store, extGlobal, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Valueless)), "marks extGlobal valueless");
	assert(fp.dynarray.pushBack(rootBlock.related, extGlobal), "adds extGlobal to root");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, root, rootBlock), "sets root block");

	immutable entryFn = ecrs.context.addEntity(store);
	Contribution entryContrib;
	scope(exit) free(entryContrib);
	SectionContribution codePart;
	codePart.section = codeSec;
	immutable ubyte[7] movGot = [0x48, 0x8B, 0x05, 0, 0, 0, 0];
	assert(fp.dynarray.concatenate(codePart.bytes, movGot[]), "emits mov rax, [rip+disp32]");
	assert(fp.dynarray.pushBack(entryContrib.sections, codePart), "adds code part");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryFn, extGlobal], codeSec, 3, RelocationKind.gotPcRelative32, -4)), "adds GOTPCREL reloc");
	const PlacedContribution[1] items = [PlacedContribution(entryFn, &entryContrib)];
	immutable ecrs.registry.EntityId[1] imports = [extGlobal];

	// Standalone executable rejects unbound external symbol with I-Extern.
	emission.outputKind = OutputKind.executable;
	PlacedObject execPlaced;
	scope(exit) free(execPlaced);
	assert(!placeSections(evaluation, emission, target, entryFn, items[], imports[], execPlaced), "standalone executable rejects unbound extern");
	assert(fp.dynarray.size(evaluation.diagnostics) >= 1, "diagnostic reported");
	assert(fp.string.startsWith(fp.string.slice(evaluation.diagnostics[0].message), "I-Extern:"), "reports I-Extern");

	// Relocatable object file (.o) accepts unbound extern and exports doir_global.
	emission.outputKind = OutputKind.objectFile;
	PlacedObject objPlaced;
	scope(exit) free(objPlaced);
	assert(placeSections(evaluation, emission, target, entryFn, items[], imports[], objPlaced), "objectFile placement succeeds");
	const exportedSlot = findPlacedSymbol(objPlaced, slotEntity);
	assert(exportedSlot !is null, "StaticSlot placed");
	assert(exportedSlot.isExported, "root export propagates to StaticSlot");
	assert(fp.string.slice(exportedSlot.name) == "doir_global", "root name propagates to StaticSlot");
	const extSym = findPlacedSymbol(objPlaced, extGlobal);
	assert(extSym !is null, "unbound extern placed");
	assert(extSym.isImported, "unbound extern marked imported");
	assert(fp.string.slice(extSym.name) == "c_global", "unbound extern keeps symbol name");
	assert(fp.string.slice(extSym.libraryPath).length == 0, "unbound extern has empty libraryPath");
	assert(fp.dynarray.size(objPlaced.relocations) == 1, "one relocation preserved");
	assert(objPlaced.relocations[0].kind == RelocationKind.gotPcRelative32, "GOTPCREL relocation preserved");
}

@system unittest { // placeStaticSlots routes readOnly+relocs to optional read_only_relocated or dynamic/static fallbacks and zeroes spans for H-Det
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	Emission emission;
	scope(exit) free(emission);
	static size_t appendSection(ref Emission targetEmission, string sectionName, uint sectionFlags) {
		Section sec;
		sec.name = fp.string.clone(sectionName).get;
		sec.flags = sectionFlags;
		sec.alignment = 16;
		assert(fp.dynarray.pushBack(targetEmission.sections, sec), "adds test section");
		return fp.dynarray.size(targetEmission.sections) - 1;
	}
	immutable codeSec = appendSection(emission, ".text", SectionFlags.executable);
	immutable roSec = appendSection(emission, ".rodata", 0);
	immutable relroSec = appendSection(emission, ".data.rel.ro", SectionFlags.writable);
	immutable dataSec = appendSection(emission, ".data", SectionFlags.writable);

	static void addSecField(ref ecrs.context.Context context, ref doir.core.strings.Strings textPool, ref doir.core.components.ast.Block blk, string fieldName, size_t index) {
		immutable ent = ecrs.context.addEntity(context);
		cast(void) ecrs.context.setComponent!(doir.core.components.ast.Name)(context, ent, doir.core.components.ast.Name(doir.core.strings.intern(textPool, fieldName)));
		cast(void) ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(context, ent, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], index, doir.core.components.semantics.ComptimeKind.integer));
		cast(void) fp.dynarray.pushBack(blk.related, ent);
	}
	static ecrs.registry.EntityId buildTarget(ref ecrs.context.Context context, ref doir.core.strings.Strings textPool, size_t codeIndex, size_t roIndex, size_t dataIndex, size_t relroIndex) {
		immutable targetEntity = ecrs.context.addEntity(context);
		immutable objectNs = ecrs.context.addEntity(context);
		doir.core.components.ast.Block targetBlock, objectBlock;
		assert(fp.dynarray.pushBack(targetBlock.related, objectNs), "adds object");
		assert(ecrs.context.setComponent!(doir.core.components.ast.Name)(context, objectNs, doir.core.components.ast.Name(doir.core.strings.intern(textPool, "object"))), "names object");
		addSecField(context, textPool, objectBlock, "code", codeIndex);
		addSecField(context, textPool, objectBlock, "read_only", roIndex);
		addSecField(context, textPool, objectBlock, "data", dataIndex);
		if (relroIndex != fp.pointer.notFound) addSecField(context, textPool, objectBlock, "read_only_relocated", relroIndex);
		assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(context, objectNs, objectBlock), "sets object block");
		assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(context, targetEntity, targetBlock), "sets target block");
		return targetEntity;
	}
	immutable targetWithRelro = buildTarget(store, strings, codeSec, roSec, dataSec, relroSec);
	immutable targetNoRelro = buildTarget(store, strings, codeSec, roSec, dataSec, fp.pointer.notFound);

	immutable targetData = ecrs.context.addEntity(store);
	immutable roRelocSlot = ecrs.context.addEntity(store);
	doir.core.components.types.StaticSlot tSlot = doir.core.components.types.StaticSlot([ecrs.registry.invalidEntity, targetData], doir.core.components.types.StaticRole.readOnly, 8, 8);
	immutable ubyte[8] tBytes = [1, 2, 3, 4, 5, 6, 7, 8];
	assert(fp.dynarray.concatenate(tSlot.bytes, tBytes[]), "fills targetData");
	assert(ecrs.context.setComponent!(doir.core.components.types.StaticSlot)(store, targetData, tSlot), "sets targetData");
	doir.core.components.types.StaticSlot rSlot = doir.core.components.types.StaticSlot([ecrs.registry.invalidEntity, roRelocSlot], doir.core.components.types.StaticRole.readOnly, 8, 8);
	immutable ubyte[8] dirtyBytes = [0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x11, 0x22];
	assert(fp.dynarray.concatenate(rSlot.bytes, dirtyBytes[]), "fills dirty bytes");
	assert(fp.dynarray.pushBack(rSlot.relocations, doir.core.components.types.StaticRelocation([targetData], 0, 4, 8)), "adds reloc");
	assert(ecrs.context.setComponent!(doir.core.components.types.StaticSlot)(store, roRelocSlot, rSlot), "sets roRelocSlot");

	emission.outputKind = OutputKind.pieExecutable;
	PlacedObject piePlaced;
	scope(exit) free(piePlaced);
	assert(placeSections(evaluation, emission, targetWithRelro, ecrs.registry.invalidEntity, null, null, piePlaced), "PIE places cleanly");
	const symPie = findPlacedSymbol(piePlaced, roRelocSlot);
	assert(symPie !is null, "finds roRelocSlot in PIE");
	assert(symPie.section == relroSec, "routes to read_only_relocated when declared");
	assert(fp.dynarray.size(piePlaced.relocations) == 1, "retains data relocation in PIE");
	foreach (byteVal; fp.dynarray.slice(piePlaced.sections[relroSec].bytes))
		assert(byteVal == 0, "PIE zeroes relocated bytes for H-Det");

	PlacedObject fallbackPie;
	scope(exit) free(fallbackPie);
	assert(placeSections(evaluation, emission, targetNoRelro, ecrs.registry.invalidEntity, null, null, fallbackPie), "fallback PIE places cleanly");
	assert(findPlacedSymbol(fallbackPie, roRelocSlot).section == dataSec, "dynamic fallback routes to data section");

	emission.outputKind = OutputKind.executable;
	PlacedObject staticPlaced;
	scope(exit) free(staticPlaced);
	assert(placeSections(evaluation, emission, targetNoRelro, ecrs.registry.invalidEntity, null, null, staticPlaced), "static exec places cleanly");
	assert(findPlacedSymbol(staticPlaced, roRelocSlot).section == roSec, "static fallback routes to read_only section");
	assert(fp.dynarray.size(staticPlaced.relocations) == 0, "static exec resolves data relocation in place");
}

@system unittest { // Wave B: target-defined relocation kinds >= 64 dispatch to targetRelocHook or survive into PlacedObject.relocations (O-Fixup)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	Emission emission;
	scope(exit) free(emission);
	Section textSection;
	textSection.name = fp.string.clone(".text").get;
	textSection.flags = SectionFlags.executable;
	textSection.alignment = 16;
	assert(fp.dynarray.pushBack(emission.sections, textSection), "adds text section");

	immutable entryEntity = ecrs.context.addEntity(store);
	immutable helperEntity = ecrs.context.addEntity(store);
	Contribution entryContrib, helperContrib;
	scope(exit) free(entryContrib);
	scope(exit) free(helperContrib);
	SectionContribution entryPart, helperPart;
	entryPart.section = 0;
	helperPart.section = 0;
	immutable ubyte[8] entryBytes = [0xAA, 0x00, 0x00, 0x00, 0x00, 0xBB, 0xCC, 0xDD];
	immutable ubyte[4] helperBytes = [0x90, 0x90, 0x90, 0xC3];
	assert(fp.dynarray.concatenate(entryPart.bytes, entryBytes[]), "fills entry bytes");
	assert(fp.dynarray.concatenate(helperPart.bytes, helperBytes[]), "fills helper bytes");
	assert(fp.dynarray.pushBack(entryContrib.sections, entryPart), "attaches entry part");
	assert(fp.dynarray.pushBack(helperContrib.sections, helperPart), "attaches helper part");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryEntity, helperEntity], 0, 1, cast(RelocationKind) 64, 3)), "adds resolved target reloc 64");
	assert(fp.dynarray.pushBack(entryContrib.relocations, Relocation([entryEntity, helperEntity], 0, 5, cast(RelocationKind) 72, 0)), "adds unresolved target reloc 72");

	static TargetRelocationOutcome testTargetRelocHook(void*, ref doir.core.evaluation.Evaluation, ref const Relocation relocation, ulong targetAddress, ulong placeAddress, ubyte* sectionBytes, size_t sectionSize) @trusted {
		if (cast(ulong) relocation.kind != 64) return TargetRelocationOutcome.unresolved;
		if (relocation.offset + 4 > sectionSize) return TargetRelocationOutcome.failed;
		immutable uint delta = cast(uint) (cast(long) targetAddress - cast(long) placeAddress + relocation.addend);
		foreach (byteIndex; 0 .. 4)
			sectionBytes[cast(size_t) relocation.offset + byteIndex] = cast(ubyte) ((delta >> (byteIndex * 8)) & 0xFF);
		return TargetRelocationOutcome.resolved;
	}

	PlacedContribution[2] items = [
		PlacedContribution(entryEntity, &entryContrib),
		PlacedContribution(helperEntity, &helperContrib),
	];
	PlacedObject placed;
	scope(exit) free(placed);
	assert(placeSections(evaluation, emission, ecrs.registry.invalidEntity, entryEntity, items[], null, placed, null, &testTargetRelocHook, null), "places target-defined relocations");
	assert(fp.dynarray.size(placed.relocations) == 1, "resolved kind 64 consumed while unresolved kind 72 preserved");
	assert(cast(ulong) placed.relocations[0].kind == 72, "preserved relocation keeps full kind >= 64");
	const placedBytes = fp.dynarray.slice(placed.sections[0].bytes);
	immutable uint patched = placedBytes[1] | (cast(uint) placedBytes[2] << 8) | (cast(uint) placedBytes[3] << 16) | (cast(uint) placedBytes[4] << 24);
	// helper is aligned at offset 16 (or 8), placeAddress is offset 1, addend 3.
	const helperSymbol = findPlacedSymbol(placed, helperEntity);
	assert(helperSymbol !is null, "finds placed helper symbol");
	assert(patched == cast(uint) (helperSymbol.offset - 1 + 3), "kind 64 relocation patched bytes in place");
}

@system unittest { // Wave F: Contribution.localLabels promotes cross-section .rodata -> .text local-label pcRelative32 relocations cleanly
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	Emission emission;
	scope(exit) free(emission);
	Section textSection, rodataSection;
	textSection.name = fp.string.clone(".text").get;
	textSection.flags = SectionFlags.executable;
	textSection.alignment = 16;
	rodataSection.name = fp.string.clone(".rodata").get;
	rodataSection.flags = 0;
	rodataSection.alignment = 16;
	assert(fp.dynarray.pushBack(emission.sections, textSection), "adds text section");
	assert(fp.dynarray.pushBack(emission.sections, rodataSection), "adds rodata section");

	immutable fnEntity = ecrs.context.addEntity(store);
	immutable caseLabel = ecrs.context.addEntity(store);
	Contribution contrib;
	scope(exit) free(contrib);
	SectionContribution textPart, roPart;
	textPart.section = 0;
	roPart.section = 1;
	immutable ubyte[12] textBytes = [0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xB8, 0x2A, 0x00, 0x00];
	immutable ubyte[8] roBytes = [0, 0, 0, 0, 0, 0, 0, 0];
	assert(fp.dynarray.concatenate(textPart.bytes, textBytes[]), "fills text bytes");
	assert(fp.dynarray.concatenate(roPart.bytes, roBytes[]), "fills rodata table bytes");
	assert(fp.dynarray.pushBack(contrib.sections, textPart), "attaches text part");
	assert(fp.dynarray.pushBack(contrib.sections, roPart), "attaches rodata part");
	assert(recordLocalLabel(contrib, caseLabel, 0, 8), "records caseLabel at .text+8");
	// Table entry 1 at .rodata+4 holds `caseLabel - .rodata+0` via pcRelative32 with addend +4.
	assert(fp.dynarray.pushBack(contrib.relocations, Relocation([fnEntity, caseLabel], 1, 4, RelocationKind.pcRelative32, 4)), "adds .rodata -> .text pcRelative32 reloc");

	PlacedContribution[1] items = [PlacedContribution(fnEntity, &contrib)];
	PlacedObject placed;
	scope(exit) free(placed);
	assert(placeSections(evaluation, emission, ecrs.registry.invalidEntity, fnEntity, items[], null, placed), "places cross-section local label cleanly");
	assert(fp.dynarray.size(placed.relocations) == 0, "cross-section local label relocation resolved in place");
	const labelSym = findPlacedSymbol(placed, caseLabel);
	assert(labelSym !is null, "local label promoted to PlacedSymbol");
	assert(labelSym.section == 0, "local label section is .text");
	assert(labelSym.offset == 8, "local label offset is .text+8");
	const roPlaced = placed.sections[1];
	const roSlice = fp.dynarray.slice(roPlaced.bytes);
	immutable int disp = cast(int) (roSlice[4] | (cast(uint) roSlice[5] << 8) | (cast(uint) roSlice[6] << 16) | (cast(uint) roSlice[7] << 24));
	immutable ulong targetAddr = placed.sections[labelSym.section].address + labelSym.offset;
	immutable long expected = cast(long) targetAddr - cast(long) roPlaced.address;
	assert(cast(long) disp == expected, "disp32 matches exact cross-section target - tableBase displacement");
}
