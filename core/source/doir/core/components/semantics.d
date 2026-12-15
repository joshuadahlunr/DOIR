/// The components the core's evaluation writes on what it evaluates, beside the entity-valued ones of `doir.core.components.ast` that resolution stands in for each `Lookup*` with.
/// Every one holding an entity id mixes in `ecrs.relation.Relates` (`E-Remap`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable block = ecrs.context.addEntity(store), entry = ecrs.context.addEntity(store);
/// assert(fp.dynarray.pushBack(ecrs.context.addComponent!NameIndex(store, block).related, entry));
/// assert(ecrs.context.getComponent!NameIndex(store, block).related[0] == entry);
/// ---
module doir.core.components.semantics;

static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;

@nogc nothrow:

/// A block's named entries sorted by name, those of one name in lexical order, so a lookup in it is a binary search (`findIn`, `R-Merge`).
/// Written once, the first time something looks in the block, after any paste into it.
struct NameIndex {
	mixin ecrs.relation.Relates;
}

/// Marks a declaration a paste moved into its includer's block: its `SourceSpan` is relative to `root`, the block the pasted file was parsed under, not to its `Parent` (`I-Paste`).
struct PastedFrom {
	mixin ecrs.relation.Relates!"root";
}

/// Marks a `compiler.paste_file` declaration whose file has been pasted, naming the root its declarations were parsed under, so no paste runs twice (`I-Paste`).
struct Pasted {
	mixin ecrs.relation.Relates!"root";
}

/// Attaches the finished imported module root and its export-filtered projection block to a `std.import` declaration (`I-Import`, `I-Export`).
struct ImportedView {
	mixin ecrs.relation.Relates!("importedRoot", "viewRoot");
}

/// Marks a synthetic alias or proxy namespace inside an `ImportedView.viewRoot`, pointing back to the original declaration in the imported module (`I-ExportPath`, `I-ExportNS`).
struct ImportProxy {
	mixin ecrs.relation.Relates!"source";
	bool fromExportedNamespace = false; /// True when visibility came from an enclosing `export namespace` (`I-ExportNS`).
}

/// Marks a function loaded from a `.bin.doir` module whose Tier 2 body has not yet been spliced into the store.
/// Demand-hydrating this function attaches its `Block` and removes `LazyBody`.
struct LazyBody {
	uint moduleIndex = 0; /// Index into the evaluation's loaded module table.
	uint bodySlot = 0; /// Index into the loaded module's Tier 2 body table.
}

/// Marks an entity evaluation made for `declaration`, such as a former's result, so it belongs to that declaration's level (`L-Tower`) and a diagnostic about it is located there.
struct MadeFor {
	mixin ecrs.relation.Relates!"declaration";
}

/// Marks a top-level call of the program that runs as code rather than folding (`C-Call`, `L-Entry`): its callee is never comptime, or an argument is itself runtime.
/// Lowering emits it, in lexical order, for the host target (`L-Lower`).
struct Runtime {
	ecrs.storage.Tag tag; /// A tag carries nothing.
	alias tag this;
}

/// What a comptime value is.
enum ComptimeKind : ubyte {
	none, /// No value: a call that returns nothing.
	entity, /// A type, function or other binding, named by `entity` (`std.meta.entity`).
	integer, /// An integer or `u1`, its bits in `bits`.
	bytes, /// A string literal, its interned bytes' `doir.core.strings.StringId` in `bits`.
	float_, /// A float, its `double`'s bits in `bits`.
	staticPointer, /// A static pointer targeting a `StaticSlot` or `SectionPointer` `entity`, with byte offset in `bits`.
	pointer, /// A live comptime memory pointer whose host address is in `bits` and pointer type is in `entity` (`MEM-Comptime`).
	vector, /// A fixed-width comptime SIMD vector (`SIMD-Vector`), its vector type in `entity` and raw little-endian lane bytes' `StringId` in `bits`.
	coreAttribute, /// Zero-allocation virtual handle for a pinned Level-0 core attribute (`AT-Core`, IDs 1..21), `entity` = target, `bits` = `id | (targetIndex << 32)`.
	wideInteger, /// A 128-bit integer (`u128`/`i128`), its type in `entity` and 16-byte little-endian payload's `StringId` in `bits`.
	wideFloat, /// An 80-bit IEEE extended float (`f80`), its type in `entity` and 16-byte little-endian payload's `StringId` in `bits`.
}

/// Reports whether `kind` stores a 16-byte wide scalar (`wideInteger` or `wideFloat`).
///
/// Params:
///   kind = Comptime payload kind.
///
/// Returns: True for `wideInteger` and `wideFloat`.
///
/// Examples:
/// ---
/// assert(isWideNumberKind(ComptimeKind.wideInteger));
/// assert(isWideNumberKind(ComptimeKind.wideFloat));
/// assert(!isWideNumberKind(ComptimeKind.integer));
/// ---
bool isWideNumberKind(ComptimeKind kind) {
	return kind == ComptimeKind.wideInteger || kind == ComptimeKind.wideFloat;
}

/// Reports whether `kind` stores an interned `doir.core.strings.StringId` in `Comptime.bits`.
///
/// Params:
///   kind = Comptime payload kind.
///
/// Returns: True for `bytes`, `vector`, `wideInteger`, and `wideFloat`.
///
/// Examples:
/// ---
/// assert(isInternedBytesKind(ComptimeKind.bytes));
/// assert(isInternedBytesKind(ComptimeKind.wideFloat));
/// assert(!isInternedBytesKind(ComptimeKind.entity));
/// ---
bool isInternedBytesKind(ComptimeKind kind) {
	return kind == ComptimeKind.bytes
		|| kind == ComptimeKind.vector
		|| kind == ComptimeKind.wideInteger
		|| kind == ComptimeKind.wideFloat;
}

/// High-32-bit tag carried on 64-bit comptime VM/JIT registers holding `ComptimeKind.bytes` string ids so `StringId(0)` never collides with null, `i64.min`, or `-0.0`.
enum ulong comptimeBytesTag = 0x8000_D012_0000_0000UL;

/// Mask matching the high 32-bit `comptimeBytesTag` prefix.
enum ulong comptimeBytesMask = 0xFFFF_FFFF_0000_0000UL;

/// A comptime value: what a folded declaration is (`C-Call`), and what a host hook takes and gives (`H-Services`).
/// An entity crosses as the binding it names, never as an id in memory (`MEM-Escape`).
struct Comptime {
	mixin ecrs.relation.Relates!"entity";
	ulong bits; /// An integer's bits, a float's, an interned `StringId`, or packed core attribute id and target index.
	ComptimeKind kind; /// Which it is.
}

/// Ordered comptime field values of a user-defined aggregate attribute (`AT-Set`, `MEM-Escape`, `E-Remap`).
struct ComptimeAggregate {
	mixin ecrs.relation.RelatesEach!Comptime;
}

/// One captured argument inside a `PackValue`, pairing its source binding entity with its folded comptime value (`F-Pack`, `F-Access`).
struct PackItem {
	mixin ecrs.relation.Relates!"source";
	Comptime value; /// Folded comptime value of this pack element.
}

/// Captured elements of a variadic `pack` parameter bound during comptime folding (`F-Pack`, `F-Access`).
struct PackValue {
	mixin ecrs.relation.RelatesEach!PackItem;
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!NameIndex, "NameIndex must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PastedFrom, "PastedFrom must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Pasted, "Pasted must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ImportedView, "ImportedView must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ImportProxy, "ImportProxy must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!MadeFor, "MadeFor must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Comptime, "Comptime must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ComptimeAggregate, "ComptimeAggregate must have remapEntities");
	static assert(ecrs.registry.hasSerialize!ComptimeAggregate, "ComptimeAggregate must have serialize hooks");
	static assert(ecrs.registry.hasRemapEntities!PackItem, "PackItem must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PackValue, "PackValue must have remapEntities");

	// ComptimeAggregate remaps entity-typed fields on store compaction (E-Remap, MEM-Escape).
	static import ecrs.context;
	static import fp.dynarray;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable spare = ecrs.context.addEntity(store);
	immutable target = ecrs.context.addEntity(store);
	immutable holder = ecrs.context.addEntity(store);
	auto agg = ecrs.context.addComponent!ComptimeAggregate(store, holder);
	assert(agg !is null, "adds ComptimeAggregate");
	assert(fp.dynarray.pushBack(agg.items, Comptime([target], 0, ComptimeKind.entity)), "pushes entity field");
	assert(fp.dynarray.pushBack(agg.items, Comptime([ecrs.registry.invalidEntity], 42, ComptimeKind.integer)), "pushes scalar field");
	assert(ecrs.context.removeEntity(store, spare), "removes spare entity");
	assert(ecrs.context.compact(store), "compacts store with ComptimeAggregate");
	const remapped = ecrs.context.getComponent!ComptimeAggregate(store, cast(ecrs.registry.EntityId) (holder - 1));
	assert(remapped.items[0].entity == target - 1, "ComptimeAggregate remaps entity field");
	assert(remapped.items[1].bits == 42, "ComptimeAggregate preserves scalar field");
}
