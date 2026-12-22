/// Two-tier `.bin.doir` binary module container (`DOIM` format): fast header-only staleness metadata, eager canonical Tier 1 thin interface (types, namespaces, modifiers, constants, function prototypes without bodies), and lazy per-body indexed Tier 2 internals spliced on demand via `ecrs.serialization.deserializeInto` with `preboundSlots`.
///
/// Examples:
/// ---
/// assert(isBinaryModulePath("math.bin.doir"));
/// assert(!isBinaryModulePath("math.doir"));
/// static immutable ubyte[4] magic = ['D', 'O', 'I', 'M'];
/// assert(isBinaryModuleBytes(magic[]));
/// ---
module doir.core.modules;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.imports;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.modifiers;
static import doir.core.modules_codec;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.serialization;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- format constants and public types ---------------------------------------

/// Binary module container magic header (`"DOIM"`).
immutable char[4] moduleMagic = "DOIM";

/// Current `.bin.doir` binary format version (v8: adds `LinkerMetadata.aliasTarget` and `LinkerMetadata.isUsed`).
enum uint moduleFormatVersion = 8;

/// Bit flags stored in `ModuleHeader.flags`.
enum ModuleFlag : uint {
	none = 0, /// Target-specific single-file module.
	portable = 1 << 0, /// Zero target-specific comptime reads observed; reusable across every backend.
	unified = 1 << 1, /// Linked unified library merging a root file and its directory subtree.
	includeAll = 1 << 2, /// Tier 1 includes all top-level declarations (used for level caches such as `std`).
}

/// Pasted source dependency recorded in `ModuleHeader` for staleness checking (`I-Paste`).
struct PastedDep {
	fp.string.String path; /// Relative or canonical pasted file path; owned.
	ulong textHash = 0; /// 64-bit hash of the pasted file's text.
}

/// Direct imported module dependency recorded in `ModuleHeader` for early-cutoff staleness checking.
struct ModuleDep {
	fp.string.String relPath; /// Path written in `std.import(...)` or normalized relative dependency path; owned.
	ulong interfaceHash = 0; /// Canonical Tier 1 interface hash of the dependency when built.
}

/// Parsed header of a `.bin.doir` container; reading it never touches Section 1 or Section 2.
struct ModuleHeader {
	uint version_ = 0; /// Format version (`moduleFormatVersion`).
	uint flags = ModuleFlag.none; /// Bitmask of `ModuleFlag`.
	uint targetSensitivity = 0; /// Bitmask of `doir.core.evaluation.TargetSensitivity`.
	ulong targetFingerprint = 0; /// 0 when `portable`, else the target configuration hash.
	ulong interfaceHash = 0; /// Canonical span-free hash of Tier 1 interface for early cutoff.
	ulong sourceHash = 0; /// 64-bit hash of the primary source text, or 0 if synthetic.
	fp.string.String sourcePath; /// Display/relative source path for diagnostics and `--humanize`; owned.
	fp.dynarray.DynamicArray!PastedDep pasted; /// Pasted files and their text hashes; owned.
	fp.dynarray.DynamicArray!ModuleDep dependencies; /// Direct imported dependencies and their interface hashes; owned.
	ulong tier1Offset = 0; /// Byte offset of Section 1 (Tier 1 interface).
	ulong tier1Length = 0; /// Byte length of Section 1.
	ulong tier2Offset = 0; /// Byte offset of Section 2 (Tier 2 lazy bodies).
	ulong tier2Length = 0; /// Byte length of Section 2.
}

/// Returns whether `header` marks the `.bin.doir` module as target-portable (`ModuleFlag.portable`).
///
/// Params:
///   header = Module header to inspect.
///
/// Returns: True when the module had zero target-specific comptime reads.
///
/// Examples:
/// ---
/// ModuleHeader header;
/// header.flags = ModuleFlag.portable;
/// assert(isPortable(header));
/// ---
bool isPortable(ref const ModuleHeader header) {
	return (header.flags & ModuleFlag.portable) != 0;
}

/// Returns whether `header` marks the `.bin.doir` module as a unified linked library (`ModuleFlag.unified`).
///
/// Params:
///   header = Module header to inspect.
///
/// Returns: True when the module was produced as a unified library build (`compiler.build.module`).
///
/// Examples:
/// ---
/// ModuleHeader header;
/// header.flags = ModuleFlag.unified;
/// assert(isUnified(header));
/// ---
bool isUnified(ref const ModuleHeader header) {
	return (header.flags & ModuleFlag.unified) != 0;
}

/// Borrowed pasted-file input passed to `writeModule`.
struct PastedInput {
	const(char)[] path; /// Pasted file path.
	ulong textHash = 0; /// Hash of pasted file text.
}

/// Borrowed direct dependency input passed to `writeModule`.
struct DepInput {
	const(char)[] relPath; /// Relative path for `std.import` on load.
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity; /// Loaded dependency root in `evaluation.store`.
	ulong interfaceHash = 0; /// Dependency's canonical Tier 1 interface hash.
}

/// Options controlling `writeModule` serialization.
struct WriteOptions {
	const(char)[] sourcePath; /// Source path embedded in header metadata.
	ulong sourceHash = 0; /// Hash of primary source text.
	const(PastedInput)[] pasted; /// Pasted files to record in header.
	const(DepInput)[] dependencies; /// Direct external module dependencies to record and bind symbolically.
	const(ecrs.registry.EntityId)[] extraRoots; /// Additional submodule roots merged into this module (unified library mode).
	bool unified = false; /// Mark header with `ModuleFlag.unified`.
	bool includeAll = false; /// Include all top-level declarations in Tier 1 (e.g. `standard.doir` level cache).
	bool eagerBodies = false; /// Inline function bodies directly into Tier 1 (avoids per-function Tier 2 hydration for backend caches).
	bool overrideSensitivity = false; /// When true, use `targetSensitivity` below instead of `evaluation.targetSensitivity`.
	uint targetSensitivity = 0; /// Explicit `TargetSensitivity` mask when `overrideSensitivity` is true.
	ulong targetFingerprint = 0; /// Explicit target fingerprint (falls back to `evaluation.targetFingerprint`).
}

/// Output of `writeModule`: ready-to-write `.bin.doir` bytes plus summary metrics.
struct SerializedModule {
	fp.dynarray.DynamicArray!ubyte bytes; /// Complete `.bin.doir` binary container; owned.
	ulong interfaceHash = 0; /// Canonical Tier 1 interface hash written in the header.
	bool portable = true; /// Whether the written module is target-portable.
	uint lazyBodyCount = 0; /// Number of exported function bodies placed in Tier 2.
	uint privateSlotCount = 0; /// Number of private helper slots placed in Tier 2.
}

/// Releases heap storage owned by `header`.
///
/// Params:
///   header = Module header to free.
///
/// Examples:
/// ---
/// ModuleHeader header;
/// free(header);
/// assert(header.sourcePath.isNull);
/// ---
void free(ref ModuleHeader header) {
	fp.string.free(header.sourcePath);
	foreach (ref item; fp.dynarray.slice(header.pasted)) fp.string.free(item.path);
	fp.dynarray.free(header.pasted);
	foreach (ref item; fp.dynarray.slice(header.dependencies)) fp.string.free(item.relPath);
	fp.dynarray.free(header.dependencies);
	header = ModuleHeader.init;
}

/// Releases heap storage owned by `serialized`.
///
/// Params:
///   serialized = Serialized module buffer to free.
///
/// Examples:
/// ---
/// SerializedModule serialized;
/// free(serialized);
/// assert(serialized.bytes.isNull);
/// ---
void free(ref SerializedModule serialized) {
	fp.dynarray.free(serialized.bytes);
	serialized = SerializedModule.init;
}

// wrapper: public entry point registering a frontend ECRS component for generic `.bin.doir` staging
/// Registers an external ECRS component type `T` (POD or implementing `serialize`/`deserialize`/`finalize`) so `.bin.doir` modules stage and splice it automatically without sidecar files.
/// Registration is thread-safe and idempotent.
///
/// Params:
///   T = Plain-data or custom-serialized ECRS component type to persist in `.bin.doir` files.
///
/// Returns: True on success, or false if the fixed-capacity registry is full.
///
/// Examples:
/// ---
/// static struct SampleTag { uint magic = 7; }
/// assert(registerPersistentComponent!SampleTag());
/// assert(registerPersistentComponent!SampleTag());
/// ---
bool registerPersistentComponent(T)() {
	return doir.core.modules_codec.registerPersistentComponent!T();
}


// --- path and hash predicates ------------------------------------------------

// wrapper: single authoritative `.bin.doir` extension predicate checked before `.doir` across packages
/// Returns true when `path` ends with `.bin.doir` (always check before `.doir`).
///
/// Params:
///   path = Candidate module path.
///
/// Returns: True if `path` has the `.bin.doir` extension.
///
/// Examples:
/// ---
/// assert(isBinaryModulePath("lib/vec.bin.doir"));
/// assert(!isBinaryModulePath("lib/vec.doir"));
/// ---
bool isBinaryModulePath(const(char)[] path) {
	return fp.string.endsWith(path, ".bin.doir");
}

/// Returns true when `data` begins with the 4-byte `"DOIM"` binary module magic.
///
/// Params:
///   data = Raw file bytes.
///
/// Returns: True if `data` starts with `"DOIM"`.
///
/// Examples:
/// ---
/// static immutable ubyte[4] good = ['D', 'O', 'I', 'M'];
/// static immutable ubyte[4] bad = ['D', 'O', 'I', 'R'];
/// assert(isBinaryModuleBytes(good[]));
/// assert(!isBinaryModuleBytes(bad[]));
/// ---
bool isBinaryModuleBytes(const(ubyte)[] data) {
	return data.length >= 4 && data[0] == 'D' && data[1] == 'O' && data[2] == 'I' && data[3] == 'M';
}

// wrapper: public hash entry point delegating to package-private `modules_codec.hashSlice`
/// Computes a deterministic 64-bit content hash over `data` for source/paste/interface checks.
///
/// Params:
///   data = Byte slice to hash.
///
/// Returns: 64-bit hash digest.
///
/// Examples:
/// ---
/// static immutable ubyte[3] sample = [1, 2, 3];
/// assert(hashBytes(sample[]) == hashBytes(sample[]));
/// ---
ulong hashBytes(const(ubyte)[] data) {
	return doir.core.modules_codec.hashSlice(data);
}

// wrapper: public UTF-8 hash entry point delegating to `modules_codec.hashSlice`
/// Computes a deterministic 64-bit content hash over UTF-8 text `text`.
///
/// Params:
///   text = Text slice to hash.
///
/// Returns: 64-bit hash digest.
///
/// Examples:
/// ---
/// assert(hashText("export x : std.u8 = 1\n") != hashText("export x : std.u8 = 2\n"));
/// ---
ulong hashText(const(char)[] text) @trusted {
	return doir.core.modules_codec.hashSlice(cast(const(ubyte)[]) text);
}


// --- header reader -----------------------------------------------------------

/// Parses ONLY the header of a `.bin.doir` binary buffer, validating magic, version, and section bounds without decoding Tier 1 or Tier 2.
///
/// Params:
///   data = Raw `.bin.doir` file bytes.
///
/// Returns: Parsed `ModuleHeader` (caller frees with `free`), or an empty `Nullable` if malformed or allocation fails.
///
/// Examples:
/// ---
/// static immutable ubyte[4] truncated = ['D', 'O', 'I', 'M'];
/// assert(readHeader(truncated[]).isNull);
/// ---
std.typecons.Nullable!ModuleHeader readHeader(const(ubyte)[] data) {
	ModuleHeader header;
	if (!parseHeaderFields(data, header)) {
		free(header);
		return typeof(return).init;
	}
	return typeof(return)(header);
}

private bool parseHeaderFields(const(ubyte)[] data, ref ModuleHeader header) {
	if (!isBinaryModuleBytes(data)) return false;
	const(ubyte)[] cursor = data[4 .. $];
	immutable version_ = doir.core.modules_codec.readPod!uint(cursor);
	immutable flags = doir.core.modules_codec.readPod!uint(cursor);
	immutable sensitivity = doir.core.modules_codec.readPod!uint(cursor);
	immutable fingerprint = doir.core.modules_codec.readPod!ulong(cursor);
	immutable ifaceHash = doir.core.modules_codec.readPod!ulong(cursor);
	immutable sourceHash = doir.core.modules_codec.readPod!ulong(cursor);
	const pathView = doir.core.modules_codec.readTextView(cursor);
	if (version_.isNull || version_.get != moduleFormatVersion || flags.isNull || sensitivity.isNull
		|| fingerprint.isNull || ifaceHash.isNull || sourceHash.isNull || !pathView.ok)
		return false;
	header.version_ = version_.get;
	header.flags = flags.get;
	header.targetSensitivity = sensitivity.get;
	header.targetFingerprint = fingerprint.get;
	header.interfaceHash = ifaceHash.get;
	header.sourceHash = sourceHash.get;
	if (pathView.text.length > 0) {
		const cloned = fp.string.clone(pathView.text);
		if (cloned.isNull) return false;
		header.sourcePath = cast(fp.string.String) cloned.get;
	}
	if (!readHeaderDeps(cursor, header)) return false;
	immutable tier1Offset = doir.core.modules_codec.readPod!ulong(cursor);
	immutable tier1Length = doir.core.modules_codec.readPod!ulong(cursor);
	immutable tier2Offset = doir.core.modules_codec.readPod!ulong(cursor);
	immutable tier2Length = doir.core.modules_codec.readPod!ulong(cursor);
	if (tier1Offset.isNull || tier1Length.isNull || tier2Offset.isNull || tier2Length.isNull) return false;
	header.tier1Offset = tier1Offset.get;
	header.tier1Length = tier1Length.get;
	header.tier2Offset = tier2Offset.get;
	header.tier2Length = tier2Length.get;
	if (header.tier1Offset > data.length || header.tier1Length > data.length - header.tier1Offset) return false;
	if (header.tier2Offset > data.length || header.tier2Length > data.length - header.tier2Offset) return false;
	return true;
}

private bool readHeaderDeps(ref const(ubyte)[] cursor, ref ModuleHeader header) {
	immutable pastedCount = doir.core.modules_codec.readPod!uint(cursor);
	if (pastedCount.isNull) return false;
	if (pastedCount.get > 0 && !fp.dynarray.reserve(header.pasted, pastedCount.get)) return false;
	foreach (_; 0 .. pastedCount.get) {
		const pathView = doir.core.modules_codec.readTextView(cursor);
		immutable textHash = doir.core.modules_codec.readPod!ulong(cursor);
		if (!pathView.ok || textHash.isNull) return false;
		PastedDep dep;
		dep.textHash = textHash.get;
		if (pathView.text.length > 0) {
			const cloned = fp.string.clone(pathView.text);
			if (cloned.isNull) return false;
			dep.path = cast(fp.string.String) cloned.get;
		}
		if (!fp.dynarray.pushBack(header.pasted, dep)) return false;
	}
	immutable depCount = doir.core.modules_codec.readPod!uint(cursor);
	if (depCount.isNull) return false;
	if (depCount.get > 0 && !fp.dynarray.reserve(header.dependencies, depCount.get)) return false;
	foreach (_; 0 .. depCount.get) {
		const relView = doir.core.modules_codec.readTextView(cursor);
		immutable ifaceHash = doir.core.modules_codec.readPod!ulong(cursor);
		if (!relView.ok || ifaceHash.isNull) return false;
		ModuleDep dep;
		dep.interfaceHash = ifaceHash.get;
		if (relView.text.length > 0) {
			const cloned = fp.string.clone(relView.text);
			if (cloned.isNull) return false;
			dep.relPath = cast(fp.string.String) cloned.get;
		}
		if (!fp.dynarray.pushBack(header.dependencies, dep)) return false;
	}
	return true;
}


// --- writer (two-tier module serializer) -------------------------------------

private enum SlotKind : ubyte {
	exportedFunctionBody = 0,
	privateDeclaration = 1,
}

private enum SlotExtKind : ubyte {
	tier1Local = 0,
	tier2Slot = 1,
	tier2ExternalRef = 2,
}

private struct SlotExtBinding {
	SlotExtKind kind = SlotExtKind.tier1Local;
	uint index = 0;
}

private struct PendingSlot {
	SlotKind kind = SlotKind.exportedFunctionBody;
	uint tier1LocalIndex = uint.max;
	ecrs.registry.EntityId hostRoot = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!uint depSlots;
	fp.dynarray.DynamicArray!SlotExtBinding extBindings;
	fp.dynarray.DynamicArray!ubyte blob;
}

private struct LazyFuncEntry {
	uint tier1LocalIndex = 0;
	uint bodySlot = 0;
}

private struct EntityIndexEntry {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	uint index = 0;
}

private struct ByEntityIndex {
	alias Slot = EntityIndexEntry;
	alias Key = ecrs.registry.EntityId;

	@nogc nothrow:
	ref const(Key) keyOf(return ref const Slot slot) const { return slot.entity; }
	size_t hash(ref const Key key) const { return cast(size_t) (cast(ulong) key * 0x9e37_79b9_7f4a_7c15UL); }
	bool equal(ref const Key first, ref const Key second) const { return first == second; }
}

private struct FileLineIndex {
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity;
	doir.core.strings.StringId pathId = doir.core.strings.unnamed;
	fp.dynarray.DynamicArray!uint lineStarts;
	size_t textLength = 0;
}

private struct WriterState {
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId primaryRoot = ecrs.registry.invalidEntity;
	const(ecrs.registry.EntityId)[] extraRoots;
	fp.dynarray.DynamicArray!(doir.core.modules_codec.DepRoot) depRoots;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tier1Entities;
	fp.hashtable.HashTable!EntityIndexEntry tier1Index;
	fp.dynarray.DynamicArray!LazyFuncEntry lazyFuncs;
	fp.dynarray.DynamicArray!PendingSlot slots;
	fp.hashtable.HashTable!EntityIndexEntry privateSlotIndex;
	fp.dynarray.DynamicArray!FileLineIndex lineIndices;
	bool includeAll = false;
	bool eagerBodies = false;
}

private void freeWriterState(ref WriterState state) {
	fp.dynarray.free(state.depRoots);
	fp.dynarray.free(state.tier1Entities);
	fp.hashtable.free(state.tier1Index);
	fp.dynarray.free(state.lazyFuncs);
	foreach (ref slot; fp.dynarray.slice(state.slots)) {
		fp.dynarray.free(slot.depSlots);
		fp.dynarray.free(slot.extBindings);
		fp.dynarray.free(slot.blob);
	}
	fp.dynarray.free(state.slots);
	fp.hashtable.free(state.privateSlotIndex);
	foreach (ref entry; fp.dynarray.slice(state.lineIndices))
		fp.dynarray.free(entry.lineStarts);
	fp.dynarray.free(state.lineIndices);
}

/// Serializes an evaluated and frozen module rooted at `root` (and optional `options.extraRoots`) into the two-tier `.bin.doir` binary format (`DOIM`).
///
/// Params:
///   evaluation = Evaluation owning the store, strings, and positions.
///   root = Frozen root block entity of the module to serialize.
///   options = Serialization metadata, dependency roots, and portability options.
///
/// Returns: Owned `SerializedModule` on success, or an empty `Nullable` on failure or allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.modifiers;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable root = doir.core.parse.parse(store, strings, positions, "export t : type = {}\n").get.root;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// cast(void) doir.core.modifiers.freeze(evaluation, root);
/// auto written = writeModule(evaluation, root);
/// assert(!written.isNull);
/// auto owned = written.get;
/// scope(exit) free(owned);
/// assert(isBinaryModuleBytes(fp.dynarray.slice(owned.bytes)));
/// ---
std.typecons.Nullable!SerializedModule writeModule(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const WriteOptions options = WriteOptions.init) {
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null || root == ecrs.registry.invalidEntity)
		return typeof(return).init;

	WriterState state;
	state.evaluation = &evaluation;
	state.primaryRoot = root;
	state.extraRoots = options.extraRoots;
	state.includeAll = options.includeAll;
	state.eagerBodies = options.eagerBodies;
	scope(exit) freeWriterState(state);

	foreach (index, dep; options.dependencies)
		if (dep.root != ecrs.registry.invalidEntity)
			if (!fp.dynarray.pushBack(state.depRoots, doir.core.modules_codec.DepRoot(dep.root, cast(uint) index)))
				return typeof(return).init;

	if (!collectTier1Entities(state)) return typeof(return).init;

	fp.dynarray.DynamicArray!ubyte tier1Bytes;
	fp.dynarray.DynamicArray!ubyte tier2Bytes;
	scope(exit) {
		fp.dynarray.free(tier1Bytes);
		fp.dynarray.free(tier2Bytes);
	}
	ulong interfaceHash = 0;
	if (!encodeTier1Section(state, tier1Bytes, interfaceHash)) return typeof(return).init;
	if (!encodeTier2Section(state, tier2Bytes)) return typeof(return).init;

	immutable sensitivity = options.overrideSensitivity ? options.targetSensitivity : evaluation.targetSensitivity;
	immutable portable = sensitivity == doir.core.evaluation.TargetSensitivity.none;
	immutable fingerprint = portable ? 0UL : (options.targetFingerprint != 0 ? options.targetFingerprint : evaluation.targetFingerprint);
	immutable uint flags = (portable ? ModuleFlag.portable : ModuleFlag.none)
		| (options.unified ? ModuleFlag.unified : ModuleFlag.none)
		| (options.includeAll ? ModuleFlag.includeAll : ModuleFlag.none);

	SerializedModule result;
	result.interfaceHash = interfaceHash;
	result.portable = portable;
	result.lazyBodyCount = cast(uint) fp.dynarray.size(state.lazyFuncs);
	result.privateSlotCount = cast(uint) (fp.dynarray.size(state.slots) - fp.dynarray.size(state.lazyFuncs));
	if (!assembleContainer(options, flags, sensitivity, fingerprint, interfaceHash, fp.dynarray.slice(tier1Bytes), fp.dynarray.slice(tier2Bytes), result.bytes)) {
		free(result);
		return typeof(return).init;
	}
	return typeof(return)(result);
}

private bool isOwnedRoot(ref const WriterState state, ecrs.registry.EntityId candidate) {
	if (candidate == state.primaryRoot) return true;
	foreach (extra; state.extraRoots)
		if (candidate == extra) return true;
	return false;
}

// bounded: `doir.core.limits.maxNesting * 3 + 4`, parent and `MadeFor` ownership depth
private bool isModuleOwned(ref const WriterState state, ecrs.registry.EntityId entity, size_t depth = 0) {
	if (entity == ecrs.registry.invalidEntity || depth > doir.core.limits.maxNesting * 3 + 4) return false;
	if (isOwnedRoot(state, entity)) return true;
	auto store = state.evaluation.store;
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. doir.core.limits.maxNesting * 3 + 4) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) break;
		at = parent.parent;
		if (isOwnedRoot(state, at)) return true;
	}
	if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, entity))
		if (made.declaration != entity) return isModuleOwned(state, made.declaration, depth + 1);
	return false;
}

private bool isDefinedFunction(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) return false;
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, entity);
	if (typeOf is null) return false;
	immutable targetType = doir.core.types.through(store, typeOf.type);
	return doir.core.types.shapeOf(store, targetType) == doir.core.types.Shape.function_;
}

private bool isAggregateType(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)
		&& ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity);
}

private bool isNamespaceBlock(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	return (doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end) & doir.core.components.ast.Flags.Namespace) != 0;
}

// bounded: `doir.core.limits.maxNesting`
private bool blockHasExport(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t depth) {
	if (depth > doir.core.limits.maxNesting) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return false;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		if (ecrs.context.hasComponent!(doir.core.components.semantics.ImportedView)(*evaluation.store, entry)
			|| ecrs.context.hasComponent!(doir.core.components.semantics.ImportProxy)(*evaluation.store, entry))
			continue;
		if (isModuleBindingCall(evaluation, entry)) return true;
		immutable flags = doir.core.types.flagsAt(evaluation, entry, doir.core.positions.end);
		if ((flags & doir.core.components.ast.Flags.Export) != 0) return true;
		if ((flags & doir.core.components.ast.Flags.Namespace) != 0 && blockHasExport(evaluation, entry, depth + 1)) return true;
	}
	return false;
}

private bool hasInheritedExport(ref const WriterState state, ecrs.registry.EntityId block) {
	if (state.includeAll) return true;
	auto store = state.evaluation.store;
	ecrs.registry.EntityId at = block;
	foreach (climb; 0 .. doir.core.limits.maxNesting + 2) {
		if (at == state.primaryRoot) return false;
		immutable atFlags = doir.core.types.flagsAt(*state.evaluation, at, doir.core.positions.end);
		if ((atFlags & doir.core.components.ast.Flags.Internal) != 0) return false;
		if ((atFlags & doir.core.components.ast.Flags.Export) != 0)
			return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

private size_t findTier1Index(ref const WriterState state, ecrs.registry.EntityId target) {
	if (state.tier1Index.isNull) return fp.pointer.notFound;
	const found = fp.hashtable.find(ByEntityIndex(), state.tier1Index, target);
	return found is null ? fp.pointer.notFound : found.index;
}

private bool enqueueTier1(ref WriterState state, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity || !isModuleOwned(state, entity)) return true;
	if (isOwnedRoot(state, entity) && entity != state.primaryRoot) return true;
	if (findTier1Index(state, entity) != fp.pointer.notFound) return true;
	immutable nextIndex = cast(uint) fp.dynarray.size(state.tier1Entities);
	return fp.dynarray.pushBack(state.tier1Entities, entity)
		&& fp.hashtable.insert(ByEntityIndex(), state.tier1Index, EntityIndexEntry(entity, nextIndex)) !is null;
}

private bool isModuleBindingCall(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (evaluation.strings is null) return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*evaluation.store, entity);
	if (call is null) return false;
	const text = doir.core.strings.text(*evaluation.strings, call.name);
	return text == "compiler.levels.bind_pass"
		|| text == "compiler.levels.bind_query"
		|| text == "compiler.levels.bind_frontend"
		|| text == "compiler.levels.bind_peg_frontend"
		|| text == "compiler.levels.bind_frontend_extension"
		|| text == "compiler.levels.bind_frontend_formatter";
}

private bool isTowerCall(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (evaluation.strings is null) return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*evaluation.store, entity);
	if (call is null) return false;
	const text = doir.core.strings.text(*evaluation.strings, call.name);
	return fp.string.startsWith(text, "compiler.levels.") || text == "compiler.jit_backend";
}

private bool collectFilteredBlockChildren(ref const WriterState state, ecrs.registry.EntityId blockEntity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) outChildren) {
	auto store = state.evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity);
	if (block is null) return true;
	immutable inherited = hasInheritedExport(state, blockEntity);
	foreach (entry; fp.dynarray.slice(block.related)) {
		if (const view = ecrs.context.findComponent!(doir.core.components.semantics.ImportedView)(*store, entry)) {
			// An `export`ed namespace re-exports members brought in via `std.import(...)` (`I-ExportNS`); inline its projection entries directly.
			if (inherited && view.viewRoot != ecrs.registry.invalidEntity) {
				if (const viewBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, view.viewRoot))
					foreach (proxy; fp.dynarray.slice(viewBlock.related))
						if (!fp.dynarray.pushBack(outChildren, proxy)) return false;
			}
			continue;
		}
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		if (named is null) {
			if ((state.includeAll && isTowerCall(*state.evaluation, entry)) || isModuleBindingCall(*state.evaluation, entry))
				if (!fp.dynarray.pushBack(outChildren, entry)) return false;
			continue;
		}
		immutable flags = doir.core.types.flagsAt(*state.evaluation, entry, doir.core.positions.end);
		immutable isSpace = (flags & doir.core.components.ast.Flags.Namespace) != 0;
		immutable isInternal = (flags & doir.core.components.ast.Flags.Internal) != 0;
		immutable exported = state.includeAll || (flags & doir.core.components.ast.Flags.Export) != 0 || (inherited && !isInternal);
		if (exported || (isSpace && blockHasExport(*state.evaluation, entry, 0)))
			if (!fp.dynarray.pushBack(outChildren, entry)) return false;
	}
	return true;
}

private bool collectTier1Entities(ref WriterState state) {
	state.tier1Index = fp.hashtable.create!EntityIndexEntry();
	if (state.tier1Index.isNull) return false;
	if (!fp.dynarray.pushBack(state.tier1Entities, state.primaryRoot)
		|| fp.hashtable.insert(ByEntityIndex(), state.tier1Index, EntityIndexEntry(state.primaryRoot, 0)) is null)
		return false;
	auto store = state.evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) filtered;
	scope(exit) fp.dynarray.free(filtered);

	for (size_t cursor = 0; cursor < fp.dynarray.size(state.tier1Entities); ++cursor) {
		immutable entity = state.tier1Entities[cursor];
		if (entity == state.primaryRoot || isNamespaceBlock(*state.evaluation, entity)) {
			fp.dynarray.clear(filtered);
			if (!collectFilteredBlockChildren(state, entity, filtered)) return false;
			foreach (child; fp.dynarray.slice(filtered))
				if (!enqueueTier1(state, child)) return false;
		} else if (isAggregateType(*store, entity) || (state.eagerBodies && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity))) {
			if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, entity))
				foreach (child; fp.dynarray.slice(block.related))
					if (!enqueueTier1(state, child)) return false;
		} else if (isDefinedFunction(*store, entity)) {
			immutable slotIndex = cast(uint) fp.dynarray.size(state.slots);
			PendingSlot slot;
			slot.kind = SlotKind.exportedFunctionBody;
			slot.tier1LocalIndex = cast(uint) cursor;
			slot.hostRoot = entity;
			if (!fp.dynarray.pushBack(state.slots, slot)) return false;
			if (!fp.dynarray.pushBack(state.lazyFuncs, LazyFuncEntry(cast(uint) cursor, slotIndex))) return false;
		}
		if (!enqueueTier1References(state, entity)) return false;
	}
	return true;
}

private bool enqueueTier1SemanticReferences(ref WriterState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (const overloads = ecrs.context.findComponent!(doir.core.components.effects.Overloads)(*store, entity))
		foreach (member; fp.dynarray.slice(overloads.related))
			if (!enqueueTier1(state, member)) return false;
	if (const attrs = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*store, entity))
		foreach (entry; fp.dynarray.slice(attrs.entries))
			if (!enqueueTier1(state, entry.effect.related[0]) || !enqueueTier1(state, entry.effect.related[1])) return false;
	if (const comptime = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, entity))
		if (comptime.kind == doir.core.components.semantics.ComptimeKind.entity
			|| comptime.kind == doir.core.components.semantics.ComptimeKind.staticPointer
			|| comptime.kind == doir.core.components.semantics.ComptimeKind.vector
			|| doir.core.components.semantics.isWideNumberKind(comptime.kind))
			if (!enqueueTier1(state, comptime.entity)) return false;
	if (const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, entity))
		foreach (item; fp.dynarray.slice(agg.items))
			if (item.entity != ecrs.registry.invalidEntity && !enqueueTier1(state, item.entity)) return false;
	if (const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*store, entity))
		foreach (item; fp.dynarray.slice(pack.items))
			if (!enqueueTier1(state, item.source) || !enqueueTier1(state, item.value.entity)) return false;
	return true;
}

private bool enqueueTier1References(ref WriterState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity))
		if (!enqueueTier1(state, parent.parent)) return false;
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity))
		if (!enqueueTier1(state, typeOf.type)) return false;
	if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity))
		if (!enqueueTier1(state, alias_.target)) return false;
	if (state.eagerBodies) {
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity))
			if (!enqueueTier1(state, call.callee)) return false;
	}
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity))
		foreach (item; fp.dynarray.slice(inputs.related))
			if (!enqueueTier1(state, item)) return false;
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, entity))
		if (!enqueueTier1(state, returned.type)) return false;
	if (const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, entity))
		if (!enqueueTier1(state, ptr.pointee)) return false;
	if (const personality = ecrs.context.findComponent!(doir.core.components.types.ExceptionPersonality)(*store, entity))
		if (!enqueueTier1(state, personality.personalityFunction)) return false;
	if (const abiOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(*store, entity))
		if (!enqueueTier1(state, abiOv.abiNamespace)) return false;
	if (const manglerOv = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(*store, entity))
		if (!enqueueTier1(state, manglerOv.mangler)) return false;
	if (const imp = ecrs.context.findComponent!(doir.core.components.types.ImportedFrom)(*store, entity))
		if (!enqueueTier1(state, imp.library)) return false;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*store, entity)) {
		if (!enqueueTier1(state, slot.type)) return false;
		foreach (ref reloc; fp.dynarray.slice(slot.relocations))
			if (!enqueueTier1(state, reloc.target)) return false;
	}
	return enqueueTier1SemanticReferences(state, entity);
}

private bool stageTier1Entities(ref WriterState state, ref ecrs.context.Context staging, ref doir.core.modules_codec.StagingMap map, ref doir.core.modules_codec.LocalTables tables, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) localStaged) {
	auto store = state.evaluation.store;
	auto entities = fp.dynarray.slice(state.tier1Entities);
	if (!fp.dynarray.reserve(localStaged, entities.length)) return false;
	// Map extraRoots directly to primaryRoot's staging entity so unified submodule children parent cleanly under primaryRoot.
	immutable stagedRoot = doir.core.modules_codec.stageEntity(map, state.primaryRoot);
	if (map.failed) return false;
	foreach (extra; state.extraRoots)
		if (!doir.core.modules_codec.aliasHostEntity(map, extra, stagedRoot)) return false;

	auto localStagedSet = fp.hashtable.create!(ecrs.registry.EntityId)();
	if (localStagedSet.isNull) return false;
	scope(exit) fp.hashtable.free(localStagedSet);

	foreach (entity; entities) {
		immutable staged = doir.core.modules_codec.stageEntity(map, entity);
		if (map.failed || !fp.dynarray.pushBack(localStaged, staged)
			|| fp.hashtable.insert(fp.hashtable.Set!(ecrs.registry.EntityId)(), localStagedSet, staged) is null)
			return false;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) filtered;
	scope(exit) fp.dynarray.free(filtered);
	foreach (index, entity; entities) {
		immutable staged = localStaged[index];
		immutable isRootOrNs = entity == state.primaryRoot || isNamespaceBlock(*state.evaluation, entity);
		immutable inlineBlock = isAggregateType(*store, entity)
			|| (state.eagerBodies && !isRootOrNs && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity));
		immutable copyMode = inlineBlock ? doir.core.modules_codec.CopyMode.withBlockNoSpans : doir.core.modules_codec.CopyMode.withoutBlockNoSpans;
		if (!doir.core.modules_codec.copyPersistentComponents(*store, map, tables, entity, staged, copyMode))
			return false;
		if (isRootOrNs) {
			fp.dynarray.clear(filtered);
			if (!collectFilteredBlockChildren(state, entity, filtered)) return false;
			if (!doir.core.modules_codec.copyBlockComponent(*store, map, entity, staged, fp.dynarray.slice(filtered), doir.core.modules_codec.BlockCopyMode.filteredChildren))
				return false;
		}
		// Keep `ImportedFrom.site`, `StaticSlot.site`, `Library.site`, and `MadeFor.declaration` inside Tier 1 (falling back to the nearest staged enclosing scope, or primaryRoot).
		sanitizeTier1Sites(*store, map, staging, staged, stagedRoot, localStagedSet);
	}
	return true;
}

private ecrs.registry.EntityId fallbackStagedSite(ref const ecrs.context.Context hostStore, ref const doir.core.modules_codec.StagingMap map, ref const fp.hashtable.HashTable!(ecrs.registry.EntityId) localStagedSet, ecrs.registry.EntityId stagedSite, ecrs.registry.EntityId stagedRoot) {
	if (fp.hashtable.contains(fp.hashtable.Set!(ecrs.registry.EntityId)(), localStagedSet, stagedSite))
		return stagedSite;
	ecrs.registry.EntityId cursor = doir.core.modules_codec.hostForStaged(map, stagedSite);
	foreach (_; 0 .. doir.core.limits.maxChain) {
		if (cursor == ecrs.registry.invalidEntity) break;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(hostStore, cursor);
		if (parent is null) break;
		cursor = parent.parent;
		immutable mapped = doir.core.modules_codec.findStaged(map, cursor);
		if (mapped != ecrs.registry.invalidEntity && fp.hashtable.contains(fp.hashtable.Set!(ecrs.registry.EntityId)(), localStagedSet, mapped))
			return mapped;
	}
	return stagedRoot;
}

private void sanitizeTier1Sites(ref const ecrs.context.Context hostStore, ref const doir.core.modules_codec.StagingMap map, ref ecrs.context.Context staging, ecrs.registry.EntityId staged, ecrs.registry.EntityId stagedRoot, ref const fp.hashtable.HashTable!(ecrs.registry.EntityId) localStagedSet) {
	if (auto imp = ecrs.context.findForWriting!(doir.core.components.types.ImportedFrom)(staging, staged))
		imp.site = fallbackStagedSite(hostStore, map, localStagedSet, imp.site, stagedRoot);
	if (auto lib = ecrs.context.findForWriting!(doir.core.components.types.Library)(staging, staged))
		lib.site = fallbackStagedSite(hostStore, map, localStagedSet, lib.site, stagedRoot);
	if (auto slot = ecrs.context.findForWriting!(doir.core.components.types.StaticSlot)(staging, staged))
		slot.site = fallbackStagedSite(hostStore, map, localStagedSet, slot.site, stagedRoot);
	if (auto made = ecrs.context.findForWriting!(doir.core.components.semantics.MadeFor)(staging, staged))
		made.declaration = fallbackStagedSite(hostStore, map, localStagedSet, made.declaration, stagedRoot);
}

private bool encodeTier1Section(ref WriterState state, ref fp.dynarray.DynamicArray!ubyte outBytes, ref ulong outInterfaceHash) {
	auto staging = ecrs.context.create();
	scope(exit) ecrs.context.free(staging);
	doir.core.modules_codec.StagingMap map;
	map.staging = &staging;
	scope(exit) doir.core.modules_codec.free(map);
	doir.core.modules_codec.LocalTables tables;
	tables.hostStrings = state.evaluation.strings;
	tables.hostPositions = state.evaluation.positions;
	scope(exit) doir.core.modules_codec.free(tables);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) localStaged;
	scope(exit) fp.dynarray.free(localStaged);

	if (!stageTier1Entities(state, staging, map, tables, localStaged)) return false;

	const encoded = ecrs.serialization.serializeSubgraph(staging, fp.dynarray.slice(localStaged));
	if (encoded.isNull) return false;
	auto subgraph = cast(ecrs.serialization.SerializedSubgraph) encoded.get;
	scope(exit) ecrs.serialization.free(subgraph);

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extEntities;
	fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) extRefs;
	fp.dynarray.DynamicArray!uint extSlotToRef;
	scope(exit) {
		fp.dynarray.free(extEntities);
		doir.core.modules_codec.freeExternalRefs(extRefs);
		fp.dynarray.free(extSlotToRef);
	}
	foreach (stagedExt; fp.dynarray.slice(subgraph.externals)) {
		immutable hostExt = doir.core.modules_codec.hostForStaged(map, stagedExt);
		immutable refIdx = doir.core.modules_codec.classifyExternal(*state.evaluation, hostExt, fp.dynarray.slice(state.depRoots), extEntities, extRefs);
		if (refIdx == fp.pointer.notFound || !fp.dynarray.pushBack(extSlotToRef, cast(uint) refIdx)) return false;
	}

	// Build canonical span-free Tier 1 semantic payload (hashed into `interfaceHash` for exact early cutoff).
	fp.dynarray.DynamicArray!ubyte semantic;
	scope(exit) fp.dynarray.free(semantic);
	if (!doir.core.modules_codec.encodeTables(tables, semantic)
		|| !doir.core.modules_codec.encodeExternalRefs(fp.dynarray.slice(extRefs), semantic)
		|| !writeUintArray(semantic, fp.dynarray.slice(extSlotToRef))
		|| !doir.core.modules_codec.writeBytes(semantic, fp.dynarray.slice(subgraph.bytes))
		|| !encodeLazyFuncTable(fp.dynarray.slice(state.lazyFuncs), semantic))
		return false;

	outInterfaceHash = doir.core.modules_codec.hashSlice(fp.dynarray.slice(semantic));
	if (!fp.dynarray.concatenate(outBytes, fp.dynarray.slice(semantic))) return false;
	// Append trailing spans & lexical positions outside `interfaceHash` so body edits shifting offsets preserve early cutoff.
	return encodeTier1Spans(state, outBytes);
}

private bool writeUintArray(ref fp.dynarray.DynamicArray!ubyte outBytes, const(uint)[] values) {
	if (values.length > uint.max || !doir.core.modules_codec.writePod!uint(outBytes, cast(uint) values.length)) return false;
	foreach (value; values)
		if (!doir.core.modules_codec.writePod!uint(outBytes, value)) return false;
	return true;
}

private bool encodeLazyFuncTable(const(LazyFuncEntry)[] entries, ref fp.dynarray.DynamicArray!ubyte outBytes) {
	if (entries.length > uint.max || !doir.core.modules_codec.writePod!uint(outBytes, cast(uint) entries.length)) return false;
	foreach (entry; entries)
		if (!doir.core.modules_codec.writePod!uint(outBytes, entry.tier1LocalIndex)
			|| !doir.core.modules_codec.writePod!uint(outBytes, entry.bodySlot))
			return false;
	return true;
}

private struct LineColumnResult {
	size_t line = 1;
	size_t column = 1;
}

private const(FileLineIndex)* findOrBuildLineIndex(ref WriterState state, ecrs.registry.EntityId fileRoot) {
	foreach (ref existing; fp.dynarray.slice(state.lineIndices))
		if (existing.root == fileRoot) return &existing;
	const file = doir.core.evaluation.fileOf(*state.evaluation, fileRoot);
	if (file is null || state.evaluation.strings is null) return null;
	immutable pathId = doir.core.strings.intern(*state.evaluation.strings, fp.string.slice(file.path));
	if (pathId == doir.core.strings.refused) return null;
	FileLineIndex built;
	built.root = fileRoot;
	built.pathId = pathId;
	const text = fp.string.slice(file.text);
	built.textLength = text.length;
	if (!fp.dynarray.pushBack(built.lineStarts, 0U)) return null;
	foreach (offset, character; text) {
		if (character == '\n' && offset + 1 <= uint.max) {
			if (!fp.dynarray.pushBack(built.lineStarts, cast(uint) (offset + 1))) {
				fp.dynarray.free(built.lineStarts);
				return null;
			}
		}
	}
	if (!fp.dynarray.pushBack(state.lineIndices, built)) return null;
	return &fp.dynarray.slice(state.lineIndices)[$ - 1];
}

private LineColumnResult lineColumnOf(ref const FileLineIndex lineIndex, size_t offset) {
	const starts = fp.dynarray.slice(lineIndex.lineStarts);
	if (starts.length == 0) return LineColumnResult(1, 1);
	immutable clamped = offset <= lineIndex.textLength ? offset : lineIndex.textLength;
	size_t lower = 0;
	size_t upper = starts.length;
	while (lower + 1 < upper) {
		immutable middle = lower + (upper - lower) / 2;
		if (starts[middle] <= clamped) lower = middle;
		else upper = middle;
	}
	return LineColumnResult(lower + 1, clamped - starts[lower] + 1);
}

private std.typecons.Nullable!(doir.core.components.types.SourceLocationValue) resolveEntityLocation(ref WriterState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (const stored = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*store, entity))
		return typeof(return)(*stored);
	if (const annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*store, entity)) {
		if (state.evaluation.strings is null) return typeof(return).init;
		immutable fileId = doir.core.strings.intern(*state.evaluation.strings, annotated.location.file);
		if (fileId == doir.core.strings.refused) return typeof(return).init;
		return typeof(return)(doir.core.components.types.SourceLocationValue(fileId, 0, 0, annotated.location.start.line, annotated.location.start.column, annotated.location.end.line, annotated.location.end.column));
	}
	const range = doir.core.locations.rootRange(*store, entity);
	if (range.isNull) return typeof(return).init;
	const lineIndex = findOrBuildLineIndex(state, range.get.root);
	if (lineIndex is null) return typeof(return).init;
	LineColumnResult startPair;
	LineColumnResult endPair;
	if (range.get.end <= lineIndex.textLength) {
		startPair = lineColumnOf(*lineIndex, range.get.start);
		endPair = lineColumnOf(*lineIndex, range.get.end);
	}
	return typeof(return)(doir.core.components.types.SourceLocationValue(lineIndex.pathId, range.get.start, range.get.end, startPair.line, startPair.column, endPair.line, endPair.column));
}

private bool writeLocationRecord(ref fp.dynarray.DynamicArray!ubyte outBytes, ref doir.core.modules_codec.LocalTables tables, ref const doir.core.components.types.SourceLocationValue location) {
	immutable mappedFile = doir.core.modules_codec.mapString(tables, location.file).value;
	return doir.core.modules_codec.writePod!uint(outBytes, mappedFile)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.startByte)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.endByte)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.startLine)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.startColumn)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.endLine)
		&& doir.core.modules_codec.writePod!uint(outBytes, cast(uint) location.endColumn);
}

private bool encodeTier1Spans(ref WriterState state, ref fp.dynarray.DynamicArray!ubyte outBytes) {
	auto store = state.evaluation.store;
	auto entities = fp.dynarray.slice(state.tier1Entities);
	doir.core.modules_codec.LocalTables posTables;
	posTables.hostStrings = state.evaluation.strings;
	posTables.hostPositions = state.evaluation.positions;
	scope(exit) doir.core.modules_codec.free(posTables);

	fp.dynarray.DynamicArray!ubyte spanRecords;
	scope(exit) fp.dynarray.free(spanRecords);
	if (!doir.core.modules_codec.writePod!uint(spanRecords, cast(uint) entities.length)) return false;
	foreach (entity; entities) {
		const span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(*store, entity);
		const pos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entity);
		const resolvedLocation = ecrs.context.hasComponent!(doir.core.components.types.SourceLocationValue)(*store, entity)
			? std.typecons.Nullable!(doir.core.components.types.SourceLocationValue).init
			: resolveEntityLocation(state, entity);
		immutable ubyte mask = (span !is null ? 1 : 0) | (pos !is null ? 2 : 0) | (!resolvedLocation.isNull ? 4 : 0);
		if (!doir.core.modules_codec.writePod!ubyte(spanRecords, mask)) return false;
		if (span !is null)
			if (!doir.core.modules_codec.writePod!uint(spanRecords, span.offset)
				|| !doir.core.modules_codec.writePod!uint(spanRecords, span.length))
				return false;
		if (pos !is null)
			if (!doir.core.modules_codec.writePod!uint(spanRecords, doir.core.modules_codec.mapPosition(posTables, pos.at).value))
				return false;
		if (!resolvedLocation.isNull) {
			const location = resolvedLocation.get;
			if (!writeLocationRecord(spanRecords, posTables, location))
				return false;
		}
	}
	if (posTables.failed) return false;
	return doir.core.modules_codec.encodeTables(posTables, outBytes) && fp.dynarray.concatenate(outBytes, fp.dynarray.slice(spanRecords));
}

private bool encodeTier2Section(ref WriterState state, ref fp.dynarray.DynamicArray!ubyte outBytes) {
	doir.core.modules_codec.LocalTables tables;
	tables.hostStrings = state.evaluation.strings;
	tables.hostPositions = state.evaluation.positions;
	scope(exit) doir.core.modules_codec.free(tables);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extEntities;
	fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) extRefs;
	scope(exit) {
		fp.dynarray.free(extEntities);
		doir.core.modules_codec.freeExternalRefs(extRefs);
	}

	// Process slot worklist; private module-owned helpers referenced by bodies append new slots dynamically.
	for (size_t slotIndex = 0; slotIndex < fp.dynarray.size(state.slots); ++slotIndex)
		if (!encodeOneTier2Slot(state, slotIndex, tables, extEntities, extRefs)) return false;

	if (!doir.core.modules_codec.encodeTables(tables, outBytes)
		|| !doir.core.modules_codec.encodeExternalRefs(fp.dynarray.slice(extRefs), outBytes))
		return false;

	auto slots = fp.dynarray.slice(state.slots);
	if (slots.length > uint.max || !doir.core.modules_codec.writePod!uint(outBytes, cast(uint) slots.length)) return false;
	uint blobOffset = 0;
	foreach (ref slot; slots) {
		immutable blobLen = cast(uint) fp.dynarray.size(slot.blob);
		if (!doir.core.modules_codec.writePod!ubyte(outBytes, cast(ubyte) slot.kind)
			|| !doir.core.modules_codec.writePod!uint(outBytes, slot.tier1LocalIndex)
			|| !doir.core.modules_codec.writePod!uint(outBytes, blobOffset)
			|| !doir.core.modules_codec.writePod!uint(outBytes, blobLen)
			|| !writeUintArray(outBytes, fp.dynarray.slice(slot.depSlots)))
			return false;
		auto bindings = fp.dynarray.slice(slot.extBindings);
		if (bindings.length > uint.max || !doir.core.modules_codec.writePod!uint(outBytes, cast(uint) bindings.length)) return false;
		foreach (binding; bindings)
			if (!doir.core.modules_codec.writePod!ubyte(outBytes, cast(ubyte) binding.kind)
				|| !doir.core.modules_codec.writePod!uint(outBytes, binding.index))
				return false;
		blobOffset += blobLen;
	}
	foreach (ref slot; slots)
		if (fp.dynarray.size(slot.blob) > 0 && !fp.dynarray.concatenate(outBytes, fp.dynarray.slice(slot.blob)))
			return false;
	return true;
}

private size_t findOrCreatePrivateSlot(ref WriterState state, ecrs.registry.EntityId hostDecl) {
	if (state.privateSlotIndex.isNull) {
		state.privateSlotIndex = fp.hashtable.create!EntityIndexEntry();
		if (state.privateSlotIndex.isNull) return fp.pointer.notFound;
	}
	if (const found = fp.hashtable.find(ByEntityIndex(), state.privateSlotIndex, hostDecl))
		return found.index;
	immutable nextIndex = fp.dynarray.size(state.slots);
	PendingSlot slot;
	slot.kind = SlotKind.privateDeclaration;
	slot.tier1LocalIndex = uint.max;
	slot.hostRoot = hostDecl;
	if (!fp.dynarray.pushBack(state.slots, slot)
		|| fp.hashtable.insert(ByEntityIndex(), state.privateSlotIndex, EntityIndexEntry(hostDecl, cast(uint) nextIndex)) is null)
		return fp.pointer.notFound;
	return nextIndex;
}

private bool encodeOneTier2Slot(
	ref WriterState state,
	size_t slotIndex,
	ref doir.core.modules_codec.LocalTables tables,
	ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extEntities,
	ref fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) extRefs,
) {
	auto store = state.evaluation.store;
	immutable kind = state.slots[slotIndex].kind;
	immutable hostRoot = state.slots[slotIndex].hostRoot;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) slotLocals;
	scope(exit) fp.dynarray.free(slotLocals);
	if (!collectSlotLocalEntities(state, kind, hostRoot, slotLocals)) return false;

	auto staging = ecrs.context.create();
	scope(exit) ecrs.context.free(staging);
	doir.core.modules_codec.StagingMap map;
	map.staging = &staging;
	scope(exit) doir.core.modules_codec.free(map);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) localStaged;
	scope(exit) fp.dynarray.free(localStaged);

	// Map extraRoots to primaryRoot so submodule private helpers parent onto primaryRoot.
	immutable stagedPrimaryRoot = doir.core.modules_codec.stageEntity(map, state.primaryRoot);
	if (map.failed) return false;
	foreach (extra; state.extraRoots)
		if (!doir.core.modules_codec.aliasHostEntity(map, extra, stagedPrimaryRoot)) return false;

	foreach (entity; fp.dynarray.slice(slotLocals)) {
		immutable staged = doir.core.modules_codec.stageEntity(map, entity);
		if (map.failed || !fp.dynarray.pushBack(localStaged, staged)) return false;
	}
	foreach (index, entity; fp.dynarray.slice(slotLocals)) {
		immutable staged = localStaged[index];
		if (index == 0 && kind == SlotKind.exportedFunctionBody) {
			// For an exported function body slot, local 0 carries ONLY `Block` (spliced onto existing Tier 1 entity via `preboundSlots`).
			if (!doir.core.modules_codec.copyBlockComponent(*store, map, entity, staged)) return false;
		} else {
			immutable isPrivateNsContainer = index == 0 && kind == SlotKind.privateDeclaration && isNamespaceBlock(*state.evaluation, entity);
			immutable copyMode = isPrivateNsContainer ? doir.core.modules_codec.CopyMode.withoutBlockWithSpans : doir.core.modules_codec.CopyMode.fullWithSpans;
			if (!doir.core.modules_codec.copyPersistentComponents(*store, map, tables, entity, staged, copyMode))
				return false;
			if (isPrivateNsContainer && !doir.core.modules_codec.copyBlockComponent(*store, map, entity, staged, null, doir.core.modules_codec.BlockCopyMode.filteredChildren))
				return false;
			if (!ecrs.context.hasComponent!(doir.core.components.types.SourceLocationValue)(staging, staged)) {
				const resolvedLocation = resolveEntityLocation(state, entity);
				if (!resolvedLocation.isNull) {
					doir.core.components.types.SourceLocationValue location = resolvedLocation.get;
					location.file = doir.core.modules_codec.mapString(tables, location.file);
					if (tables.failed || !ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(staging, staged, location))
						return false;
				}
			}
		}
	}

	const encoded = ecrs.serialization.serializeSubgraph(staging, fp.dynarray.slice(localStaged));
	if (encoded.isNull) return false;
	auto subgraph = cast(ecrs.serialization.SerializedSubgraph) encoded.get;
	scope(exit) ecrs.serialization.free(subgraph);

	foreach (stagedExt; fp.dynarray.slice(subgraph.externals)) {
		immutable hostExt = doir.core.modules_codec.hostForStaged(map, stagedExt);
		if (!bindSlotExternal(state, slotIndex, hostExt, extEntities, extRefs)) return false;
	}
	const blobBytes = fp.dynarray.slice(subgraph.bytes);
	return blobBytes.length == 0 || fp.dynarray.concatenate(state.slots[slotIndex].blob, blobBytes);
}

private bool bindSlotExternal(
	ref WriterState state,
	size_t slotIndex,
	ecrs.registry.EntityId hostExt,
	ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extEntities,
	ref fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) extRefs,
) {
	immutable tier1Idx = findTier1Index(state, hostExt);
	if (tier1Idx != fp.pointer.notFound)
		return fp.dynarray.pushBack(state.slots[slotIndex].extBindings, SlotExtBinding(SlotExtKind.tier1Local, cast(uint) tier1Idx));
	if (isModuleOwned(state, hostExt)) {
		immutable depSlot = findOrCreatePrivateSlot(state, hostExt);
		if (depSlot == fp.pointer.notFound) return false;
		if (depSlot != slotIndex && !containsUint(fp.dynarray.slice(state.slots[slotIndex].depSlots), cast(uint) depSlot))
			if (!fp.dynarray.pushBack(state.slots[slotIndex].depSlots, cast(uint) depSlot)) return false;
		return fp.dynarray.pushBack(state.slots[slotIndex].extBindings, SlotExtBinding(SlotExtKind.tier2Slot, cast(uint) depSlot));
	}
	immutable refIdx = doir.core.modules_codec.classifyExternal(*state.evaluation, hostExt, fp.dynarray.slice(state.depRoots), extEntities, extRefs);
	if (refIdx == fp.pointer.notFound) return false;
	return fp.dynarray.pushBack(state.slots[slotIndex].extBindings, SlotExtBinding(SlotExtKind.tier2ExternalRef, cast(uint) refIdx));
}

private bool containsUint(const(uint)[] list, uint value) {
	foreach (item; list)
		if (item == value) return true;
	return false;
}

private bool collectSlotLocalEntities(ref const WriterState state, SlotKind kind, ecrs.registry.EntityId hostRoot, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) locals) {
	auto store = state.evaluation.store;
	auto localSet = fp.hashtable.create!(ecrs.registry.EntityId)();
	if (localSet.isNull) return false;
	scope(exit) fp.hashtable.free(localSet);
	if (!fp.dynarray.pushBack(locals, hostRoot)
		|| fp.hashtable.insert(fp.hashtable.Set!(ecrs.registry.EntityId)(), localSet, hostRoot) is null)
		return false;
	if (kind == SlotKind.privateDeclaration && isNamespaceBlock(*state.evaluation, hostRoot))
		return true;
	for (size_t cursor = 0; cursor < fp.dynarray.size(locals); ++cursor) {
		immutable entity = locals[cursor];
		// Walk child declarations inside bodies, nested blocks, and local types.
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, entity))
			foreach (child; fp.dynarray.slice(block.related))
				if (!enqueueSlotLocal(state, hostRoot, locals, localSet, child)) return false;
		if (cursor == 0 && kind == SlotKind.exportedFunctionBody) continue; // local 0's signature lives in Tier 1
		if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity))
			if (isDescendantOf(*store, typeOf.type, hostRoot) && !enqueueSlotLocal(state, hostRoot, locals, localSet, typeOf.type)) return false;
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity))
			foreach (item; fp.dynarray.slice(inputs.related))
				if (isDescendantOf(*store, item, hostRoot) && !enqueueSlotLocal(state, hostRoot, locals, localSet, item)) return false;
		if (const comptime = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, entity))
			if ((comptime.kind == doir.core.components.semantics.ComptimeKind.entity
					|| comptime.kind == doir.core.components.semantics.ComptimeKind.staticPointer)
				&& isMadeInside(*store, comptime.entity, hostRoot))
				if (!enqueueSlotLocal(state, hostRoot, locals, localSet, comptime.entity)) return false;
		if (const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity))
			if (isMadeInside(*store, alias_.target, hostRoot))
				if (!enqueueSlotLocal(state, hostRoot, locals, localSet, alias_.target)) return false;
	}
	return true;
}

private bool enqueueSlotLocal(ref const WriterState state, ecrs.registry.EntityId hostRoot, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) locals, ref fp.hashtable.HashTable!(ecrs.registry.EntityId) localSet, ecrs.registry.EntityId candidate) {
	if (candidate == ecrs.registry.invalidEntity) return true;
	if (candidate != hostRoot && findTier1Index(state, candidate) != fp.pointer.notFound) return true;
	if (fp.hashtable.contains(fp.hashtable.Set!(ecrs.registry.EntityId)(), localSet, candidate)) return true;
	return fp.dynarray.pushBack(locals, candidate)
		&& fp.hashtable.insert(fp.hashtable.Set!(ecrs.registry.EntityId)(), localSet, candidate) !is null;
}

private bool isDescendantOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId ancestor) {
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. doir.core.limits.maxNesting * 3 + 4) {
		if (at == ancestor) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

private bool isMadeInside(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId ancestor) {
	if (isDescendantOf(store, entity, ancestor)) return true;
	if (const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(store, entity))
		return made.declaration != entity && isDescendantOf(store, made.declaration, ancestor);
	return false;
}

private bool assembleContainer(const WriteOptions options, uint flags, uint sensitivity, ulong fingerprint, ulong interfaceHash, const(ubyte)[] tier1Bytes, const(ubyte)[] tier2Bytes, ref fp.dynarray.DynamicArray!ubyte outBytes) {
	fp.dynarray.DynamicArray!ubyte headerPrefix;
	scope(exit) fp.dynarray.free(headerPrefix);
	if (!fp.dynarray.concatenate(headerPrefix, cast(const(ubyte)[]) moduleMagic[])
		|| !doir.core.modules_codec.writePod!uint(headerPrefix, moduleFormatVersion)
		|| !doir.core.modules_codec.writePod!uint(headerPrefix, flags)
		|| !doir.core.modules_codec.writePod!uint(headerPrefix, sensitivity)
		|| !doir.core.modules_codec.writePod!ulong(headerPrefix, fingerprint)
		|| !doir.core.modules_codec.writePod!ulong(headerPrefix, interfaceHash)
		|| !doir.core.modules_codec.writePod!ulong(headerPrefix, options.sourceHash)
		|| !doir.core.modules_codec.writeText(headerPrefix, options.sourcePath))
		return false;
	if (options.pasted.length > uint.max || !doir.core.modules_codec.writePod!uint(headerPrefix, cast(uint) options.pasted.length)) return false;
	foreach (item; options.pasted)
		if (!doir.core.modules_codec.writeText(headerPrefix, item.path)
			|| !doir.core.modules_codec.writePod!ulong(headerPrefix, item.textHash))
			return false;
	if (options.dependencies.length > uint.max || !doir.core.modules_codec.writePod!uint(headerPrefix, cast(uint) options.dependencies.length)) return false;
	foreach (item; options.dependencies)
		if (!doir.core.modules_codec.writeText(headerPrefix, item.relPath)
			|| !doir.core.modules_codec.writePod!ulong(headerPrefix, item.interfaceHash))
			return false;

	immutable ulong tier1Offset = fp.dynarray.size(headerPrefix) + ulong.sizeof * 4;
	immutable ulong tier1Length = tier1Bytes.length;
	immutable ulong tier2Offset = tier1Offset + tier1Length;
	immutable ulong tier2Length = tier2Bytes.length;

	return fp.dynarray.concatenate(outBytes, fp.dynarray.slice(headerPrefix))
		&& doir.core.modules_codec.writePod!ulong(outBytes, tier1Offset)
		&& doir.core.modules_codec.writePod!ulong(outBytes, tier1Length)
		&& doir.core.modules_codec.writePod!ulong(outBytes, tier2Offset)
		&& doir.core.modules_codec.writePod!ulong(outBytes, tier2Length)
		&& (tier1Length == 0 || fp.dynarray.concatenate(outBytes, tier1Bytes))
		&& (tier2Length == 0 || fp.dynarray.concatenate(outBytes, tier2Bytes));
}


// --- loader & lazy per-body hydration ----------------------------------------

private struct LoadedSlotMeta {
	SlotKind kind = SlotKind.exportedFunctionBody;
	uint tier1LocalIndex = uint.max;
	uint blobOffset = 0;
	uint blobLength = 0;
	fp.dynarray.DynamicArray!uint depSlots;
	fp.dynarray.DynamicArray!SlotExtBinding extBindings;
	ecrs.registry.EntityId targetEntity = ecrs.registry.invalidEntity;
	bool hydrated = false;
}

private struct LoadedModule {
	ModuleHeader header;
	fp.string.String loadPath;
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!ubyte rawBytes;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tier1Entities;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) depRoots;
	fp.dynarray.DynamicArray!size_t uniqueMap;
	bool tier2Parsed = false;
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) tier2Strings;
	fp.dynarray.DynamicArray!(doir.core.positions.Position) tier2Positions;
	fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) tier2ExtRefs;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tier2ExtResolved;
	fp.dynarray.DynamicArray!LoadedSlotMeta slots;
	size_t tier2BlobsStart = 0;
}

private struct ModuleRegistry {
	fp.dynarray.DynamicArray!LoadedModule modules;
}

private void freeLoadedModule(ref LoadedModule mod) {
	free(mod.header);
	fp.string.free(mod.loadPath);
	fp.dynarray.free(mod.rawBytes);
	fp.dynarray.free(mod.tier1Entities);
	fp.dynarray.free(mod.depRoots);
	fp.dynarray.free(mod.uniqueMap);
	fp.dynarray.free(mod.tier2Strings);
	fp.dynarray.free(mod.tier2Positions);
	doir.core.modules_codec.freeExternalRefs(mod.tier2ExtRefs);
	fp.dynarray.free(mod.tier2ExtResolved);
	foreach (ref slot; fp.dynarray.slice(mod.slots)) {
		fp.dynarray.free(slot.depSlots);
		fp.dynarray.free(slot.extBindings);
	}
	fp.dynarray.free(mod.slots);
}

private void destroyRegistry(void* raw) @trusted {
	if (raw is null) return;
	auto registry = cast(ModuleRegistry*) raw;
	foreach (ref mod; fp.dynarray.slice(registry.modules)) freeLoadedModule(mod);
	fp.dynarray.free(registry.modules);
	fp.pointer.free(registry);
}

private ModuleRegistry* ensureRegistry(ref doir.core.evaluation.Evaluation evaluation) @trusted {
	if (evaluation.loadedModules !is null) return cast(ModuleRegistry*) evaluation.loadedModules;
	auto registry = fp.pointer.allocate!ModuleRegistry(1);
	if (registry is null) {
		evaluation.refused = true;
		return null;
	}
	*registry = ModuleRegistry.init;
	evaluation.loadedModules = registry;
	evaluation.freeLoadedModules = &destroyRegistry;
	evaluation.hydrateBodyHook = &hydrateBody;
	return registry;
}

/// Whether `loadModuleInterface` validates `ModuleHeader.targetFingerprint` against `evaluation.targetFingerprint`.
enum TargetCheck : ubyte {
	enforce, /// Reject target-specific `.bin.doir` files built for a different target.
	ignore, /// Load regardless of target fingerprint (used by `--humanize` inspection).
}

/// Loads ONLY Tier 1 (the thin interface) of a `.bin.doir` binary module into `evaluation`, validating target compatibility and attaching `LazyBody` to every defined exported function without touching Tier 2.
///
/// Params:
///   evaluation = Active evaluation owning the store, strings, and positions.
///   site = Import site entity for diagnostics.
///   data = Complete `.bin.doir` file bytes.
///   path = File path of the `.bin.doir` module (for relative dependency resolution and diagnostics).
///   level = Importing level index.
///   targetCheck = Whether to reject mismatched non-portable target fingerprints.
///
/// Returns: Frozen imported root entity, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// static immutable ubyte[4] bad = [0, 1, 2, 3];
/// assert(loadModuleInterface(evaluation, ecrs.registry.invalidEntity, bad[], "bad.bin.doir", 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId loadModuleInterface(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ubyte)[] data, const(char)[] path, size_t level, TargetCheck targetCheck = TargetCheck.enforce) {
	cast(void) level;
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null) return ecrs.registry.invalidEntity;
	doir.core.modules_codec.registerModuleComponents();
	const parsedHeader = readHeader(data);
	if (parsedHeader.isNull) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: invalid or corrupted `.bin.doir` module header", "rebuild the `.bin.doir` module with the current compiler");
		return ecrs.registry.invalidEntity;
	}
	LoadedModule mod;
	mod.header = cast(ModuleHeader) parsedHeader.get;
	mod.site = site;
	if (!isPortable(mod.header) && targetCheck == TargetCheck.enforce && evaluation.targetFingerprint != 0 && mod.header.targetFingerprint != evaluation.targetFingerprint) {
		freeLoadedModule(mod);
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: target-specific `.bin.doir` module does not match the active target", "rebuild the module for this target, or make it target-portable (stopping at `std`)");
		return ecrs.registry.invalidEntity;
	}
	if (!isPortable(mod.header))
		doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.dependencyTargetSpecific, site);

	if (path.length > 0) {
		const pathCopy = fp.string.clone(path);
		if (pathCopy.isNull) {
			freeLoadedModule(mod);
			evaluation.refused = true;
			return ecrs.registry.invalidEntity;
		}
		mod.loadPath = cast(fp.string.String) pathCopy.get;
	}
	if (!fp.dynarray.concatenate(mod.rawBytes, data)) {
		freeLoadedModule(mod);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}

	// Load direct peer dependencies before resolving Tier 1 external symbolic refs.
	foreach (ref dep; fp.dynarray.slice(mod.header.dependencies)) {
		immutable depRoot = loadPeerDependency(evaluation, site, path, fp.string.slice(dep.relPath));
		if (depRoot == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(mod.depRoots, depRoot)) {
			freeLoadedModule(mod);
			return ecrs.registry.invalidEntity;
		}
	}

	auto registry = ensureRegistry(evaluation);
	if (registry is null) {
		freeLoadedModule(mod);
		return ecrs.registry.invalidEntity;
	}
	immutable moduleIndex = cast(uint) fp.dynarray.size(registry.modules);
	if (!spliceTier1(evaluation, site, mod, moduleIndex)) {
		freeLoadedModule(mod);
		return ecrs.registry.invalidEntity;
	}
	immutable root = mod.root;
	if (!fp.dynarray.pushBack(registry.modules, mod)) {
		freeLoadedModule(mod);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	++evaluation.hydratedModulesCount;
	return root;
}

private ecrs.registry.EntityId loadPeerDependency(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] modulePath, const(char)[] depRelPath) {
	const joined = doir.core.imports.normalizePath(modulePath, depRelPath);
	if (joined.isNull) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	auto resolved = cast(fp.string.String) joined.get;
	scope(exit) fp.string.free(resolved);
	return doir.core.imports.importNormalized(evaluation, site, fp.string.slice(resolved));
}

private bool spliceTier1(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ref LoadedModule mod, uint moduleIndex) {
	const raw = fp.dynarray.slice(mod.rawBytes);
	const(ubyte)[] cursor = raw[cast(size_t) mod.header.tier1Offset .. cast(size_t) (mod.header.tier1Offset + mod.header.tier1Length)];

	fp.dynarray.DynamicArray!(doir.core.strings.StringId) stringMap;
	fp.dynarray.DynamicArray!(doir.core.positions.Position) posMap;
	fp.dynarray.DynamicArray!(doir.core.modules_codec.ExternalRef) extRefs;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) resolvedRefs;
	fp.dynarray.DynamicArray!uint extSlotToRef;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) externalBindings;
	fp.dynarray.DynamicArray!LazyFuncEntry lazyFuncs;
	scope(exit) {
		fp.dynarray.free(stringMap);
		fp.dynarray.free(posMap);
		doir.core.modules_codec.freeExternalRefs(extRefs);
		fp.dynarray.free(resolvedRefs);
		fp.dynarray.free(extSlotToRef);
		fp.dynarray.free(externalBindings);
		fp.dynarray.free(lazyFuncs);
	}

	if (!doir.core.modules_codec.decodeTables(cursor, *evaluation.strings, *evaluation.positions, stringMap, posMap)
		|| !doir.core.modules_codec.decodeExternalRefs(cursor, extRefs)
		|| !readUintArray(cursor, extSlotToRef))
		return false;
	const subgraphView = doir.core.modules_codec.readBytesView(cursor);
	if (!subgraphView.ok || !readLazyFuncTable(cursor, lazyFuncs)) return false;
	const subgraphBytes = subgraphView.data;

	if (!doir.core.modules_codec.resolveExternalRefs(evaluation, site, fp.dynarray.slice(extRefs), fp.dynarray.slice(mod.depRoots), resolvedRefs)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: `.bin.doir` references an external symbol missing from the active environment", "check that `std` and any peer libraries match what this `.bin.doir` was built against");
		return false;
	}
	foreach (refIndex; fp.dynarray.slice(extSlotToRef)) {
		if (refIndex >= fp.dynarray.size(resolvedRefs) || !fp.dynarray.pushBack(externalBindings, resolvedRefs[refIndex]))
			return false;
	}

	const splicedOpt = ecrs.serialization.deserializeInto(*evaluation.store, subgraphBytes, fp.dynarray.slice(externalBindings));
	if (splicedOpt.isNull) return false;
	auto spliced = cast(ecrs.serialization.SplicedSubgraph) splicedOpt.get;
	scope(exit) ecrs.serialization.free(spliced);
	auto entities = fp.dynarray.slice(spliced.entities);
	if (entities.length == 0) return false;

	if (!doir.core.modules_codec.remapSplicedMetadata(evaluation, entities, fp.dynarray.slice(stringMap), fp.dynarray.slice(posMap), mod.uniqueMap))
		return false;
	if (!decodeAndAttachTier1Spans(evaluation, cursor, entities)) return false;

	mod.root = entities[0];
	if (!fp.dynarray.concatenate(mod.tier1Entities, entities)) {
		evaluation.refused = true;
		return false;
	}
	if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenRoot)(*evaluation.store, mod.root, doir.core.components.effects.FrozenRoot.init)) {
		evaluation.refused = true;
		return false;
	}
	foreach (entry; fp.dynarray.slice(lazyFuncs)) {
		if (entry.tier1LocalIndex >= entities.length) return false;
		if (!ecrs.context.setComponent!(doir.core.components.semantics.LazyBody)(*evaluation.store, entities[entry.tier1LocalIndex], doir.core.components.semantics.LazyBody(moduleIndex, entry.bodySlot))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private bool readUintArray(ref const(ubyte)[] cursor, ref fp.dynarray.DynamicArray!uint outValues) {
	immutable count = doir.core.modules_codec.readPod!uint(cursor);
	if (count.isNull || count.get > cursor.length / uint.sizeof) return false;
	if (count.get > 0 && !fp.dynarray.reserve(outValues, count.get)) return false;
	foreach (_; 0 .. count.get) {
		immutable value = doir.core.modules_codec.readPod!uint(cursor);
		if (value.isNull || !fp.dynarray.pushBack(outValues, value.get)) return false;
	}
	return true;
}

private bool readLazyFuncTable(ref const(ubyte)[] cursor, ref fp.dynarray.DynamicArray!LazyFuncEntry outEntries) {
	immutable count = doir.core.modules_codec.readPod!uint(cursor);
	if (count.isNull || count.get > cursor.length / (uint.sizeof * 2)) return false;
	if (count.get > 0 && !fp.dynarray.reserve(outEntries, count.get)) return false;
	foreach (_; 0 .. count.get) {
		immutable localIndex = doir.core.modules_codec.readPod!uint(cursor);
		immutable bodySlot = doir.core.modules_codec.readPod!uint(cursor);
		if (localIndex.isNull || bodySlot.isNull || !fp.dynarray.pushBack(outEntries, LazyFuncEntry(localIndex.get, bodySlot.get)))
			return false;
	}
	return true;
}

private bool readAndAttachLocationRecord(ref doir.core.evaluation.Evaluation evaluation, ref const(ubyte)[] cursor, const(doir.core.strings.StringId)[] stringSlice, ecrs.registry.EntityId target) {
	immutable rawFile = doir.core.modules_codec.readPod!uint(cursor);
	immutable startByte = doir.core.modules_codec.readPod!uint(cursor);
	immutable endByte = doir.core.modules_codec.readPod!uint(cursor);
	immutable startLine = doir.core.modules_codec.readPod!uint(cursor);
	immutable startCol = doir.core.modules_codec.readPod!uint(cursor);
	immutable endLine = doir.core.modules_codec.readPod!uint(cursor);
	immutable endCol = doir.core.modules_codec.readPod!uint(cursor);
	if (rawFile.isNull || startByte.isNull || endByte.isNull || startLine.isNull || startCol.isNull || endLine.isNull || endCol.isNull)
		return false;
	auto mappedFile = doir.core.strings.StringId(rawFile.get);
	if (mappedFile != doir.core.strings.unnamed && mappedFile != doir.core.strings.refused)
		mappedFile = mappedFile.value < stringSlice.length ? stringSlice[mappedFile.value] : doir.core.strings.unnamed;
	return ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(
		*evaluation.store,
		target,
		doir.core.components.types.SourceLocationValue(mappedFile, startByte.get, endByte.get, startLine.get, startCol.get, endLine.get, endCol.get),
	);
}

private bool decodeAndAttachTier1Spans(ref doir.core.evaluation.Evaluation evaluation, ref const(ubyte)[] cursor, const(ecrs.registry.EntityId)[] entities) {
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) stringMap;
	fp.dynarray.DynamicArray!(doir.core.positions.Position) posMap;
	scope(exit) {
		fp.dynarray.free(stringMap);
		fp.dynarray.free(posMap);
	}
	if (!doir.core.modules_codec.decodeTables(cursor, *evaluation.strings, *evaluation.positions, stringMap, posMap))
		return false;
	immutable count = doir.core.modules_codec.readPod!uint(cursor);
	if (count.isNull || count.get != entities.length) return false;
	auto stringSlice = fp.dynarray.slice(stringMap);
	auto posSlice = fp.dynarray.slice(posMap);
	foreach (index; 0 .. count.get) {
		immutable mask = doir.core.modules_codec.readPod!ubyte(cursor);
		if (mask.isNull) return false;
		if (mask.get & 1) {
			immutable offset = doir.core.modules_codec.readPod!uint(cursor);
			immutable length = doir.core.modules_codec.readPod!uint(cursor);
			if (offset.isNull || length.isNull) return false;
			if (!ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*evaluation.store, entities[index], doir.core.components.source.SourceSpan(offset.get, length.get)))
				return false;
		}
		if (mask.get & 2) {
			immutable rawPos = doir.core.modules_codec.readPod!uint(cursor);
			if (rawPos.isNull) return false;
			auto mapped = doir.core.positions.Position(rawPos.get);
			if (mapped != doir.core.positions.root && mapped != doir.core.positions.end && mapped != doir.core.positions.refused) {
				immutable posIdx = mapped.value - 1;
				mapped = posIdx < posSlice.length ? posSlice[posIdx] : doir.core.positions.end;
			}
			if (!ecrs.context.setComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, entities[index], doir.core.components.source.LexicalPosition(mapped)))
				return false;
		}
		if ((mask.get & 4) && !readAndAttachLocationRecord(evaluation, cursor, stringSlice, entities[index]))
			return false;
	}
	return true;
}

/// Demand-hydrates a `LazyBody` function entity `entity` and its exact transitive closure of private Tier 2 helper slots via `preboundSlots`, removing `LazyBody` and incrementing `evaluation.hydratedBodiesCount`.
///
/// Params:
///   evaluation = Active evaluation holding the store and loaded module registry.
///   entity = Function entity carrying `LazyBody`.
///
/// Returns: True if hydrated (or already hydrated), false on corruption or allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(hydrateBody(evaluation, ecrs.context.addEntity(store)));
/// ---
bool hydrateBody(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) @trusted {
	if (entity == ecrs.registry.invalidEntity || evaluation.store is null) return true;
	const lazyComp = ecrs.context.findComponent!(doir.core.components.semantics.LazyBody)(*evaluation.store, entity);
	if (lazyComp is null) return true;
	if (evaluation.loadedModules is null) return false;
	auto registry = cast(ModuleRegistry*) evaluation.loadedModules;
	if (lazyComp.moduleIndex >= fp.dynarray.size(registry.modules)) return false;
	return hydrateSlotClosure(evaluation, registry.modules[lazyComp.moduleIndex], lazyComp.bodySlot);
}

/// Hydrates every remaining `LazyBody` function slot belonging to the loaded `.bin.doir` module rooted at `moduleRoot` (used by `--humanize`).
///
/// Params:
///   evaluation = Active evaluation holding the store and loaded module registry.
///   moduleRoot = Root entity returned by `loadModuleInterface`.
///
/// Returns: True on success, false on corruption or allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(hydrateAll(evaluation, ecrs.context.addEntity(store)));
/// ---
bool hydrateAll(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId moduleRoot) @trusted {
	if (evaluation.loadedModules is null) return true;
	auto registry = cast(ModuleRegistry*) evaluation.loadedModules;
	foreach (ref mod; fp.dynarray.slice(registry.modules)) {
		if (mod.root != moduleRoot) continue;
		if (!ensureTier2IndexParsed(evaluation, mod)) return false;
		foreach (slotIndex; 0 .. fp.dynarray.size(mod.slots))
			if (!mod.slots[slotIndex].hydrated && !hydrateSlotClosure(evaluation, mod, cast(uint) slotIndex))
				return false;
		return true;
	}
	return true;
}

/// Returns a pointer to the parsed `ModuleHeader` of a loaded `.bin.doir` module rooted at `moduleRoot`, or null if `moduleRoot` was not loaded from a `.bin.doir` file.
///
/// Params:
///   evaluation = Active evaluation.
///   moduleRoot = Module root entity id.
///
/// Returns: Pointer to `ModuleHeader`, or null.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(loadedHeaderOf(evaluation, ecrs.context.addEntity(store)) is null);
/// ---
const(ModuleHeader)* loadedHeaderOf(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId moduleRoot) @trusted {
	if (evaluation.loadedModules is null) return null;
	const registry = cast(const(ModuleRegistry)*) evaluation.loadedModules;
	foreach (ref mod; fp.dynarray.slice(registry.modules))
		if (mod.root == moduleRoot) return &mod.header;
	return null;
}

private bool ensureTier2IndexParsed(ref doir.core.evaluation.Evaluation evaluation, ref LoadedModule mod) {
	if (mod.tier2Parsed) return true;
	const raw = fp.dynarray.slice(mod.rawBytes);
	const section = raw[cast(size_t) mod.header.tier2Offset .. cast(size_t) (mod.header.tier2Offset + mod.header.tier2Length)];
	const(ubyte)[] cursor = section;
	if (!doir.core.modules_codec.decodeTables(cursor, *evaluation.strings, *evaluation.positions, mod.tier2Strings, mod.tier2Positions)
		|| !doir.core.modules_codec.decodeExternalRefs(cursor, mod.tier2ExtRefs))
		return false;
	immutable slotCount = doir.core.modules_codec.readPod!uint(cursor);
	if (slotCount.isNull) return false;
	if (slotCount.get > 0 && !fp.dynarray.reserve(mod.slots, slotCount.get)) {
		evaluation.refused = true;
		return false;
	}
	foreach (_; 0 .. slotCount.get) {
		LoadedSlotMeta meta;
		immutable rawKind = doir.core.modules_codec.readPod!ubyte(cursor);
		immutable tier1LocalIndex = doir.core.modules_codec.readPod!uint(cursor);
		immutable blobOffset = doir.core.modules_codec.readPod!uint(cursor);
		immutable blobLength = doir.core.modules_codec.readPod!uint(cursor);
		if (rawKind.isNull || rawKind.get > SlotKind.max || tier1LocalIndex.isNull || blobOffset.isNull || blobLength.isNull
			|| !readUintArray(cursor, meta.depSlots)
			|| !readSlotExtBindings(cursor, meta.extBindings))
			return false;
		meta.kind = cast(SlotKind) rawKind.get;
		meta.tier1LocalIndex = tier1LocalIndex.get;
		meta.blobOffset = blobOffset.get;
		meta.blobLength = blobLength.get;
		if (meta.kind == SlotKind.exportedFunctionBody) {
			if (meta.tier1LocalIndex >= fp.dynarray.size(mod.tier1Entities)) return false;
			meta.targetEntity = mod.tier1Entities[meta.tier1LocalIndex];
		}
		if (!fp.dynarray.pushBack(mod.slots, meta)) {
			evaluation.refused = true;
			return false;
		}
	}
	mod.tier2BlobsStart = cast(size_t) mod.header.tier2Offset + (section.length - cursor.length);
	mod.tier2Parsed = true;
	return true;
}

private bool readSlotExtBindings(ref const(ubyte)[] cursor, ref fp.dynarray.DynamicArray!SlotExtBinding outBindings) {
	immutable count = doir.core.modules_codec.readPod!uint(cursor);
	if (count.isNull) return false;
	if (count.get > 0 && !fp.dynarray.reserve(outBindings, count.get)) return false;
	foreach (_; 0 .. count.get) {
		immutable rawKind = doir.core.modules_codec.readPod!ubyte(cursor);
		immutable index = doir.core.modules_codec.readPod!uint(cursor);
		if (rawKind.isNull || rawKind.get > SlotExtKind.max || index.isNull
			|| !fp.dynarray.pushBack(outBindings, SlotExtBinding(cast(SlotExtKind) rawKind.get, index.get)))
			return false;
	}
	return true;
}

private bool ensureTier2ExternalResolved(ref doir.core.evaluation.Evaluation evaluation, ref LoadedModule mod) {
	if (fp.dynarray.size(mod.tier2ExtResolved) == fp.dynarray.size(mod.tier2ExtRefs)) return true;
	fp.dynarray.clear(mod.tier2ExtResolved);
	return doir.core.modules_codec.resolveExternalRefs(evaluation, mod.site, fp.dynarray.slice(mod.tier2ExtRefs), fp.dynarray.slice(mod.depRoots), mod.tier2ExtResolved);
}

private bool hydrateSlotClosure(ref doir.core.evaluation.Evaluation evaluation, ref LoadedModule mod, uint startSlot) {
	if (!ensureTier2IndexParsed(evaluation, mod)) return false;
	if (startSlot >= fp.dynarray.size(mod.slots)) return false;
	if (mod.slots[startSlot].hydrated) return true;
	if (!ensureTier2ExternalResolved(evaluation, mod)) return false;

	// Collect minimal transitive closure of unhydrated slots reachable from `startSlot`.
	fp.dynarray.DynamicArray!uint closure;
	scope(exit) fp.dynarray.free(closure);
	if (!fp.dynarray.pushBack(closure, startSlot)) {
		evaluation.refused = true;
		return false;
	}
	for (size_t cursor = 0; cursor < fp.dynarray.size(closure); ++cursor) {
		immutable slotIdx = closure[cursor];
		foreach (dep; fp.dynarray.slice(mod.slots[slotIdx].depSlots)) {
			if (dep >= fp.dynarray.size(mod.slots)) return false;
			if (!mod.slots[dep].hydrated && !containsUint(fp.dynarray.slice(closure), dep))
				if (!fp.dynarray.pushBack(closure, dep)) {
					evaluation.refused = true;
					return false;
				}
		}
	}

	// Pre-allocate target entity stubs for every private slot in the closure so mutually recursive helpers bind cleanly.
	foreach (slotIdx; fp.dynarray.slice(closure)) {
		auto slot = &mod.slots[slotIdx];
		if (slot.targetEntity == ecrs.registry.invalidEntity) {
			immutable fresh = ecrs.context.addEntity(*evaluation.store);
			if (fresh == ecrs.registry.invalidEntity) {
				evaluation.refused = true;
				return false;
			}
			slot.targetEntity = fresh;
		}
	}

	// Splice each slot in the closure onto its prebound target entity.
	foreach (slotIdx; fp.dynarray.slice(closure))
		if (!spliceOneTier2Slot(evaluation, mod, slotIdx)) return false;
	return true;
}

private bool spliceOneTier2Slot(ref doir.core.evaluation.Evaluation evaluation, ref LoadedModule mod, uint slotIdx) {
	auto slot = &mod.slots[slotIdx];
	const raw = fp.dynarray.slice(mod.rawBytes);
	immutable start = mod.tier2BlobsStart + slot.blobOffset;
	if (start > raw.length || slot.blobLength > raw.length - start) return false;
	const blob = raw[start .. start + slot.blobLength];

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extBindings;
	scope(exit) fp.dynarray.free(extBindings);
	foreach (binding; fp.dynarray.slice(slot.extBindings)) {
		ecrs.registry.EntityId resolved = ecrs.registry.invalidEntity;
		final switch (binding.kind) {
			case SlotExtKind.tier1Local:
				if (binding.index >= fp.dynarray.size(mod.tier1Entities)) return false;
				resolved = mod.tier1Entities[binding.index];
				break;
			case SlotExtKind.tier2Slot:
				if (binding.index >= fp.dynarray.size(mod.slots)) return false;
				resolved = mod.slots[binding.index].targetEntity;
				break;
			case SlotExtKind.tier2ExternalRef:
				if (binding.index >= fp.dynarray.size(mod.tier2ExtResolved)) return false;
				resolved = mod.tier2ExtResolved[binding.index];
				break;
		}
		if (resolved == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(extBindings, resolved)) return false;
	}

	immutable ecrs.registry.EntityId[1] prebound = [slot.targetEntity];
	const splicedOpt = ecrs.serialization.deserializeInto(*evaluation.store, blob, fp.dynarray.slice(extBindings), prebound[], ecrs.serialization.SpliceConflict.replace);
	if (splicedOpt.isNull) return false;
	auto spliced = cast(ecrs.serialization.SplicedSubgraph) splicedOpt.get;
	scope(exit) ecrs.serialization.free(spliced);

	immutable scopeMode = slot.kind == SlotKind.exportedFunctionBody ? doir.core.modules_codec.RemapScope.skipFirstEntity : doir.core.modules_codec.RemapScope.allEntities;
	if (!doir.core.modules_codec.remapSplicedMetadata(evaluation, fp.dynarray.slice(spliced.entities), fp.dynarray.slice(mod.tier2Strings), fp.dynarray.slice(mod.tier2Positions), mod.uniqueMap, scopeMode))
		return false;

	slot.hydrated = true;
	if (ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(*evaluation.store, slot.targetEntity))
		cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.LazyBody)(*evaluation.store, slot.targetEntity);
	++evaluation.hydratedBodiesCount;
	return true;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.attributes;
	static import doir.core.folding;
	static import doir.core.parse;
	static import doir.core.semantics;

	private enum string testPrelude = "type : type = {}\n"
		~ "u8_base : type\n"
		~ "u64_base : type\n"
		~ "compiler : namespace = {\n"
		~ "\tpointer : (T: type) -> type\n"
		~ "}\n"
		~ "c_str_base : type = compiler.pointer(u8_base)\n"
		~ "machine : namespace = {\n"
		~ "\tword_bits : u64_base = 64\n"
		~ "}\n"
		~ "std : namespace = {\n"
		~ "\tnull_terminated_string : alias = c_str_base\n"
		~ "\tbyte_pointer : alias = c_str_base\n"
		~ "\tu8 : alias = u8_base\n"
		~ "\tu64 : alias = u64_base\n"
		~ "\timport : (path: c_str_base) -> u8_base\n"
		~ "\treturn : (v: u64_base) -> u64_base\n"
		~ "\tinteger : namespace = {\n"
		~ "\t\tadd : (a: u64_base, b: u64_base) -> u64_base\n"
		~ "\t}\n"
		~ "\tmeta : namespace = {\n"
		~ "\t\ttypes : namespace = {\n"
		~ "\t\t\tsize_bits : (T: type) -> u64_base\n"
		~ "\t\t\tdistinct_copy : (T: type) -> type\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "}\n";

	private ecrs.registry.EntityId buildTestModule(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions, ref doir.core.evaluation.Evaluation evaluation, const(char)[] source) {
		evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
		immutable modRoot = doir.core.parse.parse(store, strings, positions, source).get.root;
		immutable preludeRoot = doir.core.parse.parse(store, strings, positions, testPrelude).get.root;
		auto preludeItems = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, preludeRoot).related);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, preludeItems[1]) = doir.core.components.ast.TypeDefinition(8, 8);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, preludeItems[2]) = doir.core.components.ast.TypeDefinition(64, 64);
		cast(void) doir.core.evaluation.addLevel(evaluation, modRoot);
		cast(void) doir.core.evaluation.addLevel(evaluation, preludeRoot);
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, preludeRoot);
		cast(void) doir.core.modifiers.freeze(evaluation, preludeRoot);
		evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
		evaluation.sensitivitySite = ecrs.registry.invalidEntity;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, modRoot);
		cast(void) doir.core.modifiers.freeze(evaluation, modRoot);
		return modRoot;
	}
}

@system unittest {
	// Two-tier round-trip: Tier 1 hydrates 0 bodies; calling 1 function hydrates ONLY that function + its private helper, leaving sibling exported functions lazy.
	const libSource = "priv_add : (x: std.u64) -> std.u64 = {\n"
		~ "\tone : std.u64 = 1\n"
		~ "\tout : std.u64 = std.integer.add(x, one)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n"
		~ "unused_priv : (x: std.u64) -> std.u64 = {\n"
		~ "\t_ : _ = std.return(x)\n"
		~ "}\n"
		~ "export factor : std.u64 = 7\n"
		~ "export pair : type = {\n\ta : std.u64\n\tb : std.u64\n}\n"
		~ "export tag_t : type = std.meta.types.distinct_copy(std.u8)\n"
		~ "export bumped : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = priv_add(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n"
		~ "export untouched : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = unused_priv(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";

	SerializedModule serialized;
	scope(exit) free(serialized);
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, libSource);
		WriteOptions opts;
		opts.sourcePath = "math.doir";
		opts.sourceHash = hashText(libSource);
		const written = writeModule(evaluation, modRoot, opts);
		assert(!written.isNull, "writeModule succeeds");
		serialized = cast(SerializedModule) written.get;
		assert(serialized.portable, "pure std module is marked portable");
		assert(serialized.lazyBodyCount == 2, "two exported functions become lazy Tier 2 slots");
		assert(serialized.privateSlotCount == 2, "two private helpers become private Tier 2 slots");
	}

	// Header-only read succeeds without loading any store.
	auto header = readHeader(fp.dynarray.slice(serialized.bytes)).get;
	scope(exit) free(header);
	assert(isPortable(header), "header records portable flag");
	assert(fp.string.slice(header.sourcePath) == "math.doir", "header preserves sourcePath");

	// Load into a completely fresh store + evaluation with a different targetFingerprint (portable succeeds!).
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable dummyRoot = buildTestModule(store, strings, positions, evaluation, "x : std.u8 = 1\n");
		evaluation.targetFingerprint = 0xDEAD_BEEF_CAFE_0001UL;

		immutable loadedRoot = loadModuleInterface(evaluation, dummyRoot, fp.dynarray.slice(serialized.bytes), "math.bin.doir", 0);
		assert(loadedRoot != ecrs.registry.invalidEntity, "portable .bin.doir loads cleanly on different target");
		assert(evaluation.hydratedBodiesCount == 0, "loading Tier 1 hydrates zero Tier 2 bodies");

		immutable bumped = doir.core.modules_codec.resolvePathFromRoot(evaluation, loadedRoot, "bumped");
		immutable untouched = doir.core.modules_codec.resolvePathFromRoot(evaluation, loadedRoot, "untouched");
		assert(bumped != ecrs.registry.invalidEntity, "exported function bumped is in Tier 1");
		assert(untouched != ecrs.registry.invalidEntity, "exported function untouched is in Tier 1");
		assert(ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, bumped), "bumped starts lazy");
		assert(ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, untouched), "untouched starts lazy");
		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, bumped), "bumped has no Block before hydration");

		// Hydrate ONLY `bumped`: pulls `bumped` + `priv_add` (2 slots) while leaving `untouched` lazy!
		assert(doir.core.evaluation.ensureBodyHydrated(evaluation, bumped), "hydrating bumped succeeds");
		assert(evaluation.hydratedBodiesCount == 2, "hydrating bumped hydrates only bumped and priv_add");
		assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, bumped), "bumped now has its Block");
		assert(!ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, bumped), "bumped is no longer lazy");
		assert(ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, untouched), "untouched remains lazy");
	}
}

@system unittest {
	// Early cutoff (`interfaceHash` stability across private body edits) and target-sensitivity fingerprinting.
	const versionA = "export f : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\nexport k : std.u64 = 5\n";
	const versionB = "export f : (x: std.u64) -> std.u64 = {\n\t// extra comment shifting k's byte offset\n\tone : std.u64 = 1\n\ts : std.u64 = std.integer.add(x, one)\n\t_ : _ = std.return(s)\n}\nexport k : std.u64 = 5\n";
	const versionC = "export f : (x: std.u64) -> std.u64 = {\n\t_ : _ = std.return(x)\n}\nexport k : std.u64 = 6\n";

	ulong hashA = 0, hashB = 0, hashC = 0;
	foreach (round; 0 .. 3) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		const source = round == 0 ? versionA : (round == 1 ? versionB : versionC);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, source);
		auto written = writeModule(evaluation, modRoot).get;
		scope(exit) free(written);
		if (round == 0) hashA = written.interfaceHash;
		else if (round == 1) hashB = written.interfaceHash;
		else hashC = written.interfaceHash;
	}
	assert(hashA == hashB, "editing a function body preserves canonical interfaceHash for early cutoff");
	assert(hashA != hashC, "editing an exported constant changes interfaceHash");

	// Target-sensitive module reading `machine.word_bits` is marked non-portable and rejects mismatched targets.
	SerializedModule targetMod;
	scope(exit) free(targetMod);
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, "export bits : std.u64 = machine.word_bits\n");
		evaluation.targetFingerprint = 0x1111_2222_3333_4444UL;
		targetMod = writeModule(evaluation, modRoot).get;
		assert(!targetMod.portable, "reading machine.* marks module non-portable");
	}
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable dummyRoot = buildTestModule(store, strings, positions, evaluation, "x : std.u8 = 1\n");
		evaluation.targetFingerprint = 0x9999_8888_7777_6666UL;
		assert(loadModuleInterface(evaluation, dummyRoot, fp.dynarray.slice(targetMod.bytes), "target.bin.doir", 0) == ecrs.registry.invalidEntity, "mismatched target fingerprint is rejected");
		evaluation.targetFingerprint = 0x1111_2222_3333_4444UL;
		assert(loadModuleInterface(evaluation, dummyRoot, fp.dynarray.slice(targetMod.bytes), "target.bin.doir", 0) != ecrs.registry.invalidEntity, "matching target fingerprint succeeds");
	}
}

version(unittest) {
	private __gshared const(ubyte)[] mockBinaryModuleBytes;

	private std.typecons.Nullable!(fp.string.String) readMockBinaryModule(const(char)[] path) @trusted @nogc nothrow {
		if (path != "math.bin.doir") return typeof(return).init;
		return fp.string.clone(cast(const(char)[]) mockBinaryModuleBytes);
	}
}

@system unittest {
	// Mutually recursive private helpers hydrate cleanly in one pass, and `std.import("math.bin.doir")` hydrates on demand during comptime folding.
	const mutualSource = "helper_a : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = helper_b(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n"
		~ "helper_b : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = helper_a(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n"
		~ "priv_bump : (v: std.u64) -> std.u64 = {\n"
		~ "\tthree : std.u64 = 3\n"
		~ "\ts : std.u64 = std.integer.add(v, three)\n"
		~ "\t_ : _ = std.return(s)\n"
		~ "}\n"
		~ "export mutual_entry : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = helper_a(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n"
		~ "export add_three : (v: std.u64) -> std.u64 = {\n"
		~ "\tr : std.u64 = priv_bump(v)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n";

	SerializedModule serialized;
	scope(exit) free(serialized);
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, mutualSource);
		serialized = cast(SerializedModule) writeModule(evaluation, modRoot).get;
	}

	// Folding `add_three(10)` hydrates only 2 slots; demanding `mutual_entry` hydrates its 3-slot recursive cycle.
	{
		mockBinaryModuleBytes = fp.dynarray.slice(serialized.bytes);
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
		scope(exit) doir.core.evaluation.free(evaluation);
		evaluation.readFile = &readMockBinaryModule;

		immutable consumerRoot = doir.core.parse.parse(store, strings, positions,
			"p : std.null_terminated_string = \"math.bin.doir\"\n_ : _ = std.import(p)\nten : std.u64 = 10\nanswer : std.u64 = add_three(ten)\n").get.root;
		immutable preludeRoot = doir.core.parse.parse(store, strings, positions, testPrelude).get.root;
		auto preludeItems = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, preludeRoot).related);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, preludeItems[1]) = doir.core.components.ast.TypeDefinition(8, 8);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, preludeItems[2]) = doir.core.components.ast.TypeDefinition(64, 64);
		assert(doir.core.evaluation.addLevel(evaluation, consumerRoot), "add consumer level");
		assert(doir.core.evaluation.addLevel(evaluation, preludeRoot), "add prelude level");
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, preludeRoot);
		cast(void) doir.core.modifiers.freeze(evaluation, preludeRoot);
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, consumerRoot);

		assert(fp.dynarray.size(evaluation.diagnostics) == 0, "importing and folding .bin.doir produces zero errors");
		immutable answerDecl = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, consumerRoot).related[3];
		const folded = doir.core.folding.valueOf(evaluation, answerDecl);
		assert(!folded.isNull, "add_three(10) folded from .bin.doir");
		assert(folded.get.bits == 13, "add_three(10) evaluated to 13");
		assert(evaluation.hydratedBodiesCount == 2, "only add_three and priv_bump hydrated on demand");

		immutable mutualRoot = evaluation.imports[0].root;
		immutable mutualEntry = doir.core.modules_codec.resolvePathFromRoot(evaluation, mutualRoot, "mutual_entry");
		assert(ecrs.context.hasComponent!(doir.core.components.semantics.LazyBody)(store, mutualEntry), "mutual_entry stayed lazy until demanded");
		assert(doir.core.evaluation.ensureBodyHydrated(evaluation, mutualEntry), "hydrating mutually recursive helpers succeeds");
		assert(evaluation.hydratedBodiesCount == 5, "mutual_entry + helper_a + helper_b add 3 slots");
	}
}

@system unittest { // .bin.doir Tier-1 round-trip preserves AbiOverride, ManglerOverride, and InheritableAttribute (AT-Inherit, ABI-Override, SYM-Mangle)
	const overrideSource = "export abi_ns : namespace = {}\n"
		~ "export tag_attr : type = {}\n"
		~ "export mangler_ns : namespace = {}\n"
		~ "export custom_ns : namespace = {\n"
		~ "\texport helper : (value: std.u64) -> std.u64 = {\n"
		~ "\t\t_ : _ = std.return(value)\n"
		~ "\t}\n"
		~ "}\n";

	SerializedModule serialized;
	scope(exit) free(serialized);
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, overrideSource);
		immutable abiNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, modRoot, "abi_ns");
		immutable tagAttr = doir.core.modules_codec.resolvePathFromRoot(evaluation, modRoot, "tag_attr");
		immutable manglerNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, modRoot, "mangler_ns");
		immutable customNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, modRoot, "custom_ns");
		assert(abiNs != ecrs.registry.invalidEntity, "resolves abi_ns");
		assert(tagAttr != ecrs.registry.invalidEntity, "resolves tag_attr");
		assert(manglerNs != ecrs.registry.invalidEntity, "resolves mangler_ns");
		assert(customNs != ecrs.registry.invalidEntity, "resolves custom_ns");
		*ecrs.context.addComponent!(doir.core.components.types.InheritableAttribute)(store, tagAttr) = doir.core.components.types.InheritableAttribute.init;
		*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, customNs) = doir.core.components.types.AbiOverride([abiNs]);
		*ecrs.context.addComponent!(doir.core.components.types.ManglerOverride)(store, customNs) = doir.core.components.types.ManglerOverride([manglerNs], doir.core.components.types.ManglerMode.hook);
		serialized = cast(SerializedModule) writeModule(evaluation, modRoot).get;
	}

	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable dummyRoot = buildTestModule(store, strings, positions, evaluation, "x : std.u8 = 1\n");
		immutable loaded = loadModuleInterface(evaluation, dummyRoot, fp.dynarray.slice(serialized.bytes), "overrides.bin.doir", 0);
		assert(loaded != ecrs.registry.invalidEntity, "loads overrides.bin.doir");
		immutable abiNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, loaded, "abi_ns");
		immutable tagAttr = doir.core.modules_codec.resolvePathFromRoot(evaluation, loaded, "tag_attr");
		immutable manglerNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, loaded, "mangler_ns");
		immutable customNs = doir.core.modules_codec.resolvePathFromRoot(evaluation, loaded, "custom_ns");
		immutable helper = doir.core.modules_codec.resolvePathFromRoot(evaluation, loaded, "custom_ns.helper");
		assert(ecrs.context.hasComponent!(doir.core.components.types.InheritableAttribute)(store, tagAttr), "round-trips InheritableAttribute");
		const abiOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(store, customNs);
		assert(abiOv !is null, "round-trips AbiOverride");
		assert(abiOv.abiNamespace == abiNs, "AbiOverride entity ref remaps to loaded abi_ns");
		const manglerOv = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(store, customNs);
		assert(manglerOv !is null, "round-trips ManglerOverride");
		assert(manglerOv.mode == doir.core.components.types.ManglerMode.hook, "ManglerOverride preserves mode");
		assert(manglerOv.mangler == manglerNs, "ManglerOverride entity ref remaps to loaded mangler_ns");
		assert(doir.core.attributes.effectiveAbiOf(store, helper) == abiNs, "loaded nested helper inherits AbiOverride");
		assert(doir.core.attributes.effectiveManglerOf(store, helper).get.mangler == manglerNs, "loaded nested helper inherits ManglerOverride");
	}
}

@system unittest { // generic persistent component staging round-trips both POD and custom-serialized frontend components inside `.bin.doir`
	static struct CustomPodMeta {
		uint version_ = 0;
		ulong fingerprint = 0;
	}
	static struct CustomBlobMeta {
		fp.dynarray.DynamicArray!ubyte bytes;
		static bool serialize(const ref CustomBlobMeta self, ref fp.dynarray.DynamicArray!ubyte output) @trusted @nogc nothrow {
			const payload = fp.dynarray.slice(self.bytes);
			immutable ulong length = payload.length;
			if (!fp.dynarray.concatenate(output, (cast(const(ubyte)*) &length)[0 .. length.sizeof])) return false;
			return length == 0 || fp.dynarray.concatenate(output, payload);
		}
		static bool deserialize(ref CustomBlobMeta self, ref const(ubyte)[] data) @trusted @nogc nothrow {
			if (data.length < ulong.sizeof) return false;
			ulong length = 0;
			fp.lifecycle.copy((cast(ubyte*) &length)[0 .. ulong.sizeof], data[0 .. ulong.sizeof]);
			auto rest = data[ulong.sizeof .. $];
			if (rest.length < length) return false;
			if (length > 0 && !fp.dynarray.concatenate(self.bytes, rest[0 .. cast(size_t) length])) return false;
			data = rest[cast(size_t) length .. $];
			return true;
		}
		void finalize() @nogc nothrow {
			fp.dynarray.free(bytes);
		}
	}

	assert(registerPersistentComponent!CustomPodMeta(), "registers POD component");
	assert(registerPersistentComponent!CustomBlobMeta(), "registers custom-serialized component");
	assert(registerPersistentComponent!CustomBlobMeta(), "registration is idempotent");

	SerializedModule serialized;
	scope(exit) free(serialized);
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable modRoot = buildTestModule(store, strings, positions, evaluation, "export k : std.u8 = 1\n");
		*ecrs.context.addComponent!CustomPodMeta(store, modRoot) = CustomPodMeta(3, 0xCAFE_BABEUL);
		CustomBlobMeta blob;
		static immutable ubyte[4] sample = [10, 20, 30, 40];
		assert(fp.dynarray.concatenate(blob.bytes, sample[]), "fills blob bytes");
		assert(ecrs.context.setComponent!CustomBlobMeta(store, modRoot, blob), "attaches blob component");
		serialized = cast(SerializedModule) writeModule(evaluation, modRoot).get;
	}

	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable dummyRoot = buildTestModule(store, strings, positions, evaluation, "x : std.u8 = 1\n");
		immutable loaded = loadModuleInterface(evaluation, dummyRoot, fp.dynarray.slice(serialized.bytes), "custom_comp.bin.doir", 0);
		assert(loaded != ecrs.registry.invalidEntity, "loads custom_comp.bin.doir");
		const pod = ecrs.context.findComponent!CustomPodMeta(store, loaded);
		assert(pod !is null, "POD component persisted");
		assert(pod.version_ == 3, "POD version preserved");
		assert(pod.fingerprint == 0xCAFE_BABEUL, "POD fingerprint preserved");
		const blob = ecrs.context.findComponent!CustomBlobMeta(store, loaded);
		assert(blob !is null, "custom-serialized component persisted");
		assert(fp.dynarray.size(blob.bytes) == 4, "blob length preserved");
		assert(blob.bytes[3] == 40, "blob contents preserved");
	}
}
