/// Level-0 direct ECRS attribute gateway, lexical `Parent`-chain property inheritance (`AT-Inherit`), pinned core component projection (`AT-Core`, IDs `1..37`), and zero-allocation flat-slice store queries (`AT-Query`, `AT-Id`, `AT-Set`, `MEM-Escape`, `L-Mono`).
/// For pinned core IDs `1..37`, `getAttribute` returns a zero-allocation POD virtual handle (`ComptimeKind.coreAttribute`) whose fields project directly from `libECRS`; user-defined struct attributes (`id >= 64`) store a `ComptimeAggregate` so `entity`-typed fields remap under `E-Remap` without entering comptime memory.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// immutable packed = packCoreHandle(ecrs.registry.EntityId(7), 9, 2);
/// immutable decoded = unpackCoreHandle(packed);
/// assert(decoded.target == 7);
/// assert(decoded.coreId == 9);
/// assert(decoded.targetIndex == 2);
/// ---
module doir.core.attributes;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.logs;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Metadata flag bit in `Comptime.bits` (bit 31, sitting at bit 63 in 64-bit register words) marking an effective field-merged core attribute handle (`AT-Inherit`).
enum ulong coreHandleEffectiveBit = 1UL << 31;

/// Scope mode carried by a `CoreHandle` (`AT-Core`, `AT-Inherit`).
enum CoreHandleScope : ubyte {
	direct, /// Project directly from the target entity's own core component.
	effective, /// Project effective inherited / field-merged values up the `Parent` chain.
}

/// Decoded zero-allocation Level-0 core attribute virtual handle (`ComptimeKind.coreAttribute`, `AT-Core`).
struct CoreHandle {
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity; /// Entity whose core component is being viewed.
	uint targetIndex = 0; /// Zero-based target index for target-keyed core components (`T-Split`).
	ubyte coreId = 0; /// Pinned core attribute id in `1..37`.
	bool effective = false; /// Whether fields project effective inherited values (`AT-Inherit`).
}


// --- virtual handle packing --------------------------------------------------

/// Packs `(target, coreId, targetIndex, scopeMode)` into a single 64-bit register word for zero-allocation JIT/VM passing (`AT-Core`, `AT-Inherit`).
///
/// Params:
///   target = Entity id being viewed.
///   coreId = Pinned core attribute id (`1..37`).
///   targetIndex = Zero-based target index (fits in 23 bits).
///   scopeMode = Whether fields project direct or effective inherited values (`AT-Inherit`).
///
/// Returns: Packed 64-bit handle word.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// immutable word = packCoreHandle(ecrs.registry.EntityId(12), 16, 1);
/// assert(unpackCoreHandle(word).target == 12);
/// assert(unpackCoreHandle(word).coreId == 16);
/// assert(unpackCoreHandle(word).targetIndex == 1);
/// assert(!unpackCoreHandle(word).effective);
/// assert(unpackCoreHandle(packCoreHandle(ecrs.registry.EntityId(5), 19, 0, CoreHandleScope.effective)).effective);
/// ---
ulong packCoreHandle(ecrs.registry.EntityId target, ubyte coreId, uint targetIndex, CoreHandleScope scopeMode = CoreHandleScope.direct) {
	return cast(ulong) target
		| (cast(ulong) coreId << 32)
		| ((cast(ulong) targetIndex & 0x7F_FFFFUL) << 40)
		| (scopeMode == CoreHandleScope.effective ? (1UL << 63) : 0UL);
}

/// Unpacks a 64-bit `ComptimeKind.coreAttribute` register word back into its `CoreHandle` fields (`AT-Core`, `AT-Inherit`).
///
/// Params:
///   packed = 64-bit packed handle word returned by `packCoreHandle`.
///
/// Returns: Decoded `CoreHandle`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// immutable handle = unpackCoreHandle(packCoreHandle(ecrs.registry.EntityId(3), 2, 0));
/// assert(handle.target == 3);
/// assert(handle.coreId == 2);
/// assert(handle.targetIndex == 0);
/// assert(!handle.effective);
/// ---
CoreHandle unpackCoreHandle(ulong packed) {
	return CoreHandle(
		cast(ecrs.registry.EntityId) (packed & 0xFFFF_FFFFUL),
		cast(uint) ((packed >> 40) & 0x7F_FFFFUL),
		cast(ubyte) ((packed >> 32) & 0xFFUL),
		(packed & (1UL << 63)) != 0,
	);
}

/// Reports whether `attributeId` is one of the 37 pinned Level-0 core component IDs (`AT-Core`).
///
/// Params:
///   attributeId = Positive attribute id.
///
/// Returns: True when `1 <= attributeId <= 37`.
///
/// Examples:
/// ---
/// assert(isCoreAttributeId(1));
/// assert(isCoreAttributeId(37));
/// assert(!isCoreAttributeId(0));
/// assert(!isCoreAttributeId(38));
/// assert(!isCoreAttributeId(64));
/// ---
bool isCoreAttributeId(ulong attributeId) {
	return attributeId >= doir.core.components.types.CoreAttributeId.location && attributeId <= doir.core.components.types.CoreAttributeId.mangler;
}

/// Reports whether pinned core attribute `attributeId` inherits lexically up the `Parent` chain (`AT-Inherit`).
///
/// Params:
///   attributeId = Positive attribute id.
///
/// Returns: True for `blockPasses` (18), `linkerMetadata` (19), `exceptionPersonality` (20), `abi` (36), and `mangler` (37).
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// assert(isInheritableCoreAttributeId(doir.core.components.types.CoreAttributeId.abi));
/// assert(isInheritableCoreAttributeId(doir.core.components.types.CoreAttributeId.mangler));
/// assert(isInheritableCoreAttributeId(doir.core.components.types.CoreAttributeId.linkerMetadata));
/// assert(!isInheritableCoreAttributeId(doir.core.components.types.CoreAttributeId.symbolName));
/// ---
bool isInheritableCoreAttributeId(ulong attributeId) {
	alias Core = doir.core.components.types.CoreAttributeId;
	return attributeId == Core.blockPasses
		|| attributeId == Core.linkerMetadata
		|| attributeId == Core.exceptionPersonality
		|| attributeId == Core.abi
		|| attributeId == Core.mangler;
}

/// Resolves the effective ABI namespace entity for `entity` (`ABI-Override`, `ABI-Ptr`, `AT-Inherit`).
/// Checks direct `AbiOverride` on `entity`, then (for non-type entities) direct `AbiOverride` on `TypeOf(entity)`, then enclosing `Parent` scopes; an `AbiOverride` holding `invalidEntity` explicitly resets to the target default ABI.
///
/// Params:
///   store = ECRS context containing AST and `AbiOverride` components.
///   entity = Namespace, function, prototype, or function type entity to inspect.
///
/// Returns: Resolved ABI namespace entity id, or `ecrs.registry.invalidEntity` for the target default ABI.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable abiNs = ecrs.context.addEntity(store);
/// immutable outer = ecrs.context.addEntity(store);
/// immutable fn = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, outer) = doir.core.components.types.AbiOverride([abiNs]);
/// *ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fn) = doir.core.components.ast.Parent([outer]);
/// assert(effectiveAbiOf(store, fn) == abiNs);
/// ---
ecrs.registry.EntityId effectiveAbiOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable resolved = doir.core.types.through(store, entity);
	if (const direct = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(store, resolved))
		return direct.abiNamespace == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.types.through(store, direct.abiNamespace);
	if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, resolved))
		return ecrs.registry.invalidEntity;
	if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, resolved)) {
		immutable typeEntity = doir.core.types.through(store, declared.type);
		if (typeEntity != ecrs.registry.invalidEntity) {
			if (const typeOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(store, typeEntity))
				return typeOv.abiNamespace == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.types.through(store, typeOv.abiNamespace);
		}
	}
	ecrs.registry.EntityId cursor = resolved;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
		if (const inherited = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(store, cursor))
			return inherited.abiNamespace == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.types.through(store, inherited.abiNamespace);
	}
	return ecrs.registry.invalidEntity;
}

/// Resolves the effective `ManglerOverride` for `entity` by walking `entity` (stepping `StaticSlot.site` when present) and its lexical `Parent` chain (`SYM-Mangle`, `AT-Inherit`).
///
/// Params:
///   store = ECRS context containing AST and `ManglerOverride` components.
///   entity = Declaration, static slot, or namespace entity to inspect.
///
/// Returns: Winning `ManglerOverride` with any alias on `mangler` resolved, or a null `Nullable` when none applies.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable hook = ecrs.context.addEntity(store);
/// immutable ns = ecrs.context.addEntity(store);
/// immutable fn = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.types.ManglerOverride)(store, ns) = doir.core.components.types.ManglerOverride([hook], doir.core.components.types.ManglerMode.hook);
/// *ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fn) = doir.core.components.ast.Parent([ns]);
/// assert(effectiveManglerOf(store, fn).get.mangler == hook);
/// ---
std.typecons.Nullable!(doir.core.components.types.ManglerOverride) effectiveManglerOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return typeof(return).init;
	ecrs.registry.EntityId cursor = staticMetadataTarget(store, doir.core.types.through(store, entity));
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (const ov = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(store, cursor)) {
			doir.core.components.types.ManglerOverride resolved = *ov;
			if (resolved.mangler != ecrs.registry.invalidEntity)
				resolved.mangler = doir.core.types.through(store, resolved.mangler);
			return typeof(return)(resolved);
		}
		immutable next = metadataParentOf(store, cursor);
		if (next == ecrs.registry.invalidEntity || next == cursor) break;
		cursor = next;
	}
	return typeof(return).init;
}

/// Resolves the effective field-merged `LinkerMetadata` for `entity` up its lexical `Parent` chain, normalizing `strong` and `explicitDefault` override sentinels to `default_` (`O-Visibility`, `AT-Inherit`).
///
/// Params:
///   store = ECRS context containing AST and `LinkerMetadata` components.
///   entity = Declaration, static slot, or namespace entity to inspect.
///
/// Returns: Merged, normalized `LinkerMetadata`, or a null `Nullable` when neither `entity` nor any enclosing scope carries `LinkerMetadata`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable ns = ecrs.context.addEntity(store);
/// immutable fn = ecrs.context.addEntity(store);
/// doir.core.components.types.LinkerMetadata nsMeta;
/// nsMeta.visibility = doir.core.components.types.LinkerVisibility.hidden;
/// doir.core.components.types.LinkerMetadata fnMeta;
/// fnMeta.binding = doir.core.components.types.LinkerBinding.weak;
/// *ecrs.context.addComponent!(doir.core.components.types.LinkerMetadata)(store, ns) = nsMeta;
/// *ecrs.context.addComponent!(doir.core.components.types.LinkerMetadata)(store, fn) = fnMeta;
/// *ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fn) = doir.core.components.ast.Parent([ns]);
/// immutable effective = effectiveLinkerMetadataOf(store, fn);
/// assert(!effective.isNull);
/// assert(effective.get.binding == doir.core.components.types.LinkerBinding.weak);
/// assert(effective.get.visibility == doir.core.components.types.LinkerVisibility.hidden);
/// ---
std.typecons.Nullable!(doir.core.components.types.LinkerMetadata) effectiveLinkerMetadataOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return typeof(return).init;
	doir.core.components.types.LinkerMetadata merged;
	bool found = false;
	ecrs.registry.EntityId cursor = staticMetadataTarget(store, doir.core.types.through(store, entity));
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (const meta = ecrs.context.findComponent!(doir.core.components.types.LinkerMetadata)(store, cursor)) {
			found = true;
			if (merged.binding == doir.core.components.types.LinkerBinding.default_ && meta.binding != doir.core.components.types.LinkerBinding.default_)
				merged.binding = meta.binding;
			if (merged.visibility == doir.core.components.types.LinkerVisibility.default_ && meta.visibility != doir.core.components.types.LinkerVisibility.default_)
				merged.visibility = meta.visibility;
			if (merged.sectionGroup == doir.core.strings.unnamed && meta.sectionGroup != doir.core.strings.unnamed)
				merged.sectionGroup = meta.sectionGroup;
			if (merged.symbolVersion == doir.core.strings.unnamed && meta.symbolVersion != doir.core.strings.unnamed)
				merged.symbolVersion = meta.symbolVersion;
			if (merged.sectionName == doir.core.strings.unnamed && meta.sectionName != doir.core.strings.unnamed)
				merged.sectionName = meta.sectionName;
			if (climb == 0 && meta.aliasTarget != doir.core.strings.unnamed)
				merged.aliasTarget = meta.aliasTarget;
			if (merged.initializationPriority == 0 && meta.initializationPriority != 0)
				merged.initializationPriority = meta.initializationPriority;
			if (merged.isUsed == 0 && meta.isUsed != 0)
				merged.isUsed = meta.isUsed;
		}
		immutable next = metadataParentOf(store, cursor);
		if (next == ecrs.registry.invalidEntity || next == cursor) break;
		cursor = next;
	}
	if (!found) return typeof(return).init;
	if (merged.binding == doir.core.components.types.LinkerBinding.strong)
		merged.binding = doir.core.components.types.LinkerBinding.default_;
	if (merged.visibility == doir.core.components.types.LinkerVisibility.explicitDefault)
		merged.visibility = doir.core.components.types.LinkerVisibility.default_;
	return typeof(return)(merged);
}

/// Resolves the effective `ExceptionPersonality` function entity for `entity` up its lexical `Parent` chain (`AT-Inherit`).
///
/// Params:
///   store = ECRS context containing AST and `ExceptionPersonality` components.
///   entity = Function or namespace entity to inspect.
///
/// Returns: Personality function entity id, or `ecrs.registry.invalidEntity` when absent or reset.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable pers = ecrs.context.addEntity(store);
/// immutable ns = ecrs.context.addEntity(store);
/// immutable fn = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.types.ExceptionPersonality)(store, ns) = doir.core.components.types.ExceptionPersonality([pers]);
/// *ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fn) = doir.core.components.ast.Parent([ns]);
/// assert(effectiveExceptionPersonalityOf(store, fn) == pers);
/// ---
ecrs.registry.EntityId effectiveExceptionPersonalityOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId cursor = doir.core.types.through(store, entity);
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (const pers = ecrs.context.findComponent!(doir.core.components.types.ExceptionPersonality)(store, cursor))
			return pers.personalityFunction == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.types.through(store, pers.personalityFunction);
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
	}
	return ecrs.registry.invalidEntity;
}

/// Resolves the effective `BlockPasses` schedule for `entity` up its lexical `Parent` chain (`OPT-Block`, `AT-Inherit`).
///
/// Params:
///   store = ECRS context containing AST and `BlockPasses` components.
///   entity = Block, function, or namespace entity to inspect.
///
/// Returns: Winning `BlockPasses` component, or a null `Nullable` when none applies.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable ns = ecrs.context.addEntity(store);
/// immutable fn = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.types.BlockPasses)(store, ns) = doir.core.components.types.BlockPasses(doir.core.strings.StringId(3));
/// *ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, fn) = doir.core.components.ast.Parent([ns]);
/// assert(effectiveBlockPassesOf(store, fn).get.passNames.value == 3);
/// ---
std.typecons.Nullable!(doir.core.components.types.BlockPasses) effectiveBlockPassesOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return typeof(return).init;
	ecrs.registry.EntityId cursor = doir.core.types.through(store, entity);
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (const bp = ecrs.context.findComponent!(doir.core.components.types.BlockPasses)(store, cursor))
			return typeof(return)(*bp);
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
	}
	return typeof(return).init;
}


// --- core ECRS queries -------------------------------------------------------

/// Reports whether `target` currently has pinned core component `coreId` visible at `at` (`AT-Core`).
///
/// Params:
///   evaluation = Active evaluation owning the store and active target index.
///   target = Entity id to inspect.
///   coreId = Pinned core attribute id (`1..21`).
///   at = Lexical position for positioned flags/attributes (`doir.core.positions.end` for frozen reads).
///
/// Returns: True when `target` carries core component `coreId`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import doir.core.positions;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.Flags)(store, entity).flags = doir.core.components.ast.Flags.Export;
/// assert(hasCoreAttribute(evaluation, entity, doir.core.components.types.CoreAttributeId.flags, doir.core.positions.end));
/// assert(!hasCoreAttribute(evaluation, entity, doir.core.components.types.CoreAttributeId.block, doir.core.positions.end));
/// ---
bool hasCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, doir.core.positions.Position at) {
	if (target == ecrs.registry.invalidEntity || !isCoreAttributeId(coreId)) return false;
	auto store = evaluation.store;
	if (coreId <= doir.core.components.types.CoreAttributeId.typeOf)
		return hasCoreAstAttribute(evaluation, target, coreId, at);
	if (coreId <= doir.core.components.types.CoreAttributeId.comptimeValue || coreId == doir.core.components.types.CoreAttributeId.fieldLayout)
		return hasCoreTypeAttribute(evaluation, target, coreId, at);
	return hasCoreLoweringAttribute(*store, target, coreId, evaluation.activeTarget);
}

/// Counts entities inside `scopeEntity` (or the whole store when `scopeEntity == invalidEntity`) carrying `attributeId`, with zero heap allocation (`AT-Query`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for lexical position visibility.
///   scopeEntity = Enclosing scope entity, or `invalidEntity` for the whole store.
///   attributeId = Positive pinned core or user attribute id.
///
/// Returns: Number of matching entities.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.Block)(store, entity);
/// assert(queryCount(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.components.types.CoreAttributeId.block) == 1);
/// ---
size_t queryCount(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId scopeEntity, ulong attributeId) {
	if (attributeId == 0) return 0;
	return scanAttribute(evaluation, site, scopeEntity, attributeId, size_t.max).count;
}

/// Returns the `index`-th entity inside `scopeEntity` (or the whole store when `scopeEntity == invalidEntity`) carrying `attributeId`, or `invalidEntity` if out of range, with zero heap allocation (`AT-Query`).
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for lexical position visibility.
///   scopeEntity = Enclosing scope entity, or `invalidEntity` for the whole store.
///   attributeId = Positive pinned core or user attribute id.
///   index = Zero-based match index.
///
/// Returns: Matching entity id, or `invalidEntity` if `index` is out of range.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.Block)(store, entity);
/// assert(queryAt(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.components.types.CoreAttributeId.block, 0) == entity);
/// assert(queryAt(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.components.types.CoreAttributeId.block, 1) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId queryAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId scopeEntity, ulong attributeId, size_t index) {
	if (attributeId == 0) return ecrs.registry.invalidEntity;
	return scanAttribute(evaluation, site, scopeEntity, attributeId, index).found;
}

/// Projects `fieldEntity` out of comptime aggregate value `aggregateValue` (`compiler.field_of`, `AT-Core`, `MEM-Escape`).
/// For `ComptimeKind.coreAttribute` handles, reads directly from `libECRS` with zero allocations; for `ComptimeAggregate` entities, reads the indexed comptime field directly.
///
/// Params:
///   evaluation = Active evaluation.
///   site = Call site for error reporting and lexical visibility.
///   aggregateValue = Comptime core attribute handle or aggregate value entity.
///   fieldEntity = Field declaration entity inside the aggregate type.
///   outValue = Destination receiving the projected field's `Comptime` value.
///
/// Returns: `HookResult.done` on success, `HookResult.failed` on error, or `HookResult.pending` if unresolved.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime value;
/// assert(projectField(evaluation, ecrs.registry.invalidEntity, doir.core.components.semantics.Comptime.init, ecrs.registry.invalidEntity, value) == doir.core.host.HookResult.pending);
/// ---
doir.core.host.HookResult projectField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, doir.core.components.semantics.Comptime aggregateValue, ecrs.registry.EntityId fieldEntity, ref doir.core.components.semantics.Comptime outValue) {
	if (fieldEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	immutable field = doir.core.types.demandThrough(evaluation, fieldEntity);
	if (aggregateValue.kind == doir.core.components.semantics.ComptimeKind.coreAttribute)
		return projectCoreField(evaluation, site, aggregateValue, field, outValue);
	if (aggregateValue.kind != doir.core.components.semantics.ComptimeKind.entity || aggregateValue.entity == ecrs.registry.invalidEntity)
		return doir.core.host.HookResult.pending;
	return projectAggregateEntityField(evaluation, site, aggregateValue.entity, field, outValue);
}


// --- package helpers & Level-0 HostServices hooks ----------------------------

/// Package-internal Level-0 `compiler.entity_of` hook.
package(doir.core) extern(C) doir.core.host.HookResult compilerEntityOfHook(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	if (count != 1 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	*result = arguments[0];
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.from_entity` hook.
package(doir.core) extern(C) doir.core.host.HookResult compilerFromEntityHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	if (const folded = findComptimeForTarget(*evaluation.store, arguments[0].entity, evaluation.activeTarget)) {
		if (folded.kind != doir.core.components.semantics.ComptimeKind.none) {
			*result = *folded;
			return doir.core.host.HookResult.done;
		}
	}
	*result = arguments[0];
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.field_of` hook (`AT-Core`, `MEM-Escape`).
package(doir.core) extern(C) doir.core.host.HookResult compilerFieldOfHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return projectField(*evaluation, site, arguments[0], arguments[1].entity, *result);
}

/// Package-internal `std.insert_field` comptime hook (`TF-Construct`).
package(doir.core) extern(C) doir.core.host.HookResult stdInsertFieldHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || arguments is null
		|| arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| arguments[0].entity == ecrs.registry.invalidEntity
		|| arguments[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	return updateAggregateEntityField(*evaluation, site, arguments[0].entity, arguments[1].entity, arguments[2], *result);
}

/// Package-internal `std.extract_element` comptime hook (`TF-Construct`).
package(doir.core) extern(C) doir.core.host.HookResult stdExtractElementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (arguments[0].kind == doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.std.vector.vectorExtractLaneHook(host, site, call, callee, arguments, count, result);
	if (arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[0].entity == ecrs.registry.invalidEntity)
		return doir.core.host.HookResult.pending;
	const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, arguments[0].entity);
	if (agg is null) return doir.core.host.HookResult.pending;
	immutable index = arguments[1].bits;
	if (index >= fp.dynarray.size(agg.items)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "TF-Construct: `std.extract_element` index is out of bounds", "pass an index strictly less than the array length");
		return doir.core.host.HookResult.failed;
	}
	*result = agg.items[cast(size_t) index];
	return doir.core.host.HookResult.done;
}

/// Package-internal `std.insert_element` comptime hook (`TF-Construct`).
package(doir.core) extern(C) doir.core.host.HookResult stdInsertElementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || arguments is null || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (arguments[0].kind == doir.core.components.semantics.ComptimeKind.vector) {
		doir.core.components.semantics.Comptime[3] reordered = [arguments[0], arguments[2], arguments[1]];
		return doir.core.std.vector.vectorInsertLaneHook(host, site, call, callee, reordered.ptr, 3, result);
	}
	if (arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[0].entity == ecrs.registry.invalidEntity)
		return doir.core.host.HookResult.pending;
	return cloneAggregateWithItem(*evaluation, site, arguments[0].entity, arguments[1].bits, arguments[2], *result);
}

/// Package-internal Level-0 `compiler.retype_string` hook (`H-Target`).
package(doir.core) extern(C) doir.core.host.HookResult compilerRetypeStringHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || arguments is null) return doir.core.host.HookResult.pending;
	if (arguments[0].kind != doir.core.components.semantics.ComptimeKind.bytes && arguments[0].kind != doir.core.components.semantics.ComptimeKind.pointer)
		return doir.core.host.HookResult.pending;
	ecrs.registry.EntityId outType = ecrs.registry.invalidEntity;
	if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call))
		outType = doir.core.types.demandThrough(*evaluation, declared.type);
	*result = doir.core.components.semantics.Comptime([outType], arguments[0].bits, arguments[0].kind);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.handle_equal` hook (`AT-Core`, `L-Mono`).
package(doir.core) extern(C) doir.core.host.HookResult compilerHandleEqualHook(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	if (count != 2 || arguments is null) return doir.core.host.HookResult.pending;
	immutable left = arguments[0];
	immutable right = arguments[1];
	bool equal = false;
	if (left.kind == doir.core.components.semantics.ComptimeKind.entity && right.kind == doir.core.components.semantics.ComptimeKind.entity)
		equal = left.entity == right.entity;
	else if (left.kind == doir.core.components.semantics.ComptimeKind.integer && right.kind == doir.core.components.semantics.ComptimeKind.integer)
		equal = left.bits == right.bits;
	else if (left.kind == right.kind)
		equal = left.entity == right.entity && left.bits == right.bits;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], equal ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.id_of_type` hook.
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesIdOfTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable typeEntity = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	if (doir.core.types.shapeOf(*evaluation.store, typeEntity) == doir.core.types.Shape.none) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: `compiler.attributes.id_of_type` expects a type entity", "pass an entity naming a type");
		return doir.core.host.HookResult.failed;
	}
	if (const existing = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity)) {
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], existing.value, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	immutable fresh = allocateUserAttributeId(*evaluation);
	if (!ecrs.context.setComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity, doir.core.components.types.AttributeId(fresh))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.AttributeId)(*evaluation, typeEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fresh, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.id_of_name` hook.
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesIdOfNameHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.bytes)
		return doir.core.host.HookResult.pending;
	immutable nameId = doir.core.strings.StringId(cast(uint) arguments[0].bits);
	foreach (ref item; fp.dynarray.slice(evaluation.namedAttributeIds))
		if (item.name == nameId) {
			*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.id, doir.core.components.semantics.ComptimeKind.integer);
			return doir.core.host.HookResult.done;
		}
	immutable fresh = allocateUserAttributeId(*evaluation);
	if (!fp.dynarray.pushBack(evaluation.namedAttributeIds, doir.core.evaluation.NamedAttributeId(nameId, fresh))) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fresh, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.set_attribute_id` hook.
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesSetAttributeIdHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable typeEntity = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	immutable wanted = arguments[1].bits;
	if (wanted == 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: attribute id must be non-zero", "choose a positive attribute id");
		return doir.core.host.HookResult.failed;
	}
	if (const existing = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity)) {
		if (existing.value == wanted) {
			*result = doir.core.components.semantics.Comptime([typeEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
			return doir.core.host.HookResult.done;
		}
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: type already has a different attribute id", "pin a type's attribute id at most once");
		return doir.core.host.HookResult.failed;
	}
	if (isAttributeIdTaken(*evaluation, wanted, typeEntity)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: attribute id is already taken by another type or name", "choose an unused positive attribute id");
		return doir.core.host.HookResult.failed;
	}
	if (!ecrs.context.setComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity, doir.core.components.types.AttributeId(wanted))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.AttributeId)(*evaluation, typeEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	*result = doir.core.components.semantics.Comptime([typeEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.set_inheritable` hook (`AT-Inherit`, `M-Freeze`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesSetInheritableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 1 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable typeEntity = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	if (doir.core.types.shapeOf(*evaluation.store, typeEntity) == doir.core.types.Shape.none) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Inherit: `compiler.attributes.set_inheritable` expects a type entity", "pass an entity naming a user-defined attribute type");
		return doir.core.host.HookResult.failed;
	}
	if (evaluation.readOnlyIr || isFrozenTarget(*evaluation, site, typeEntity)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "M-Freeze: cannot mark a frozen attribute type as inheritable", "call `set_inheritable` in the level that declares the attribute type");
		return doir.core.host.HookResult.failed;
	}
	if (!writeOwnedComponent(*evaluation, typeEntity, doir.core.components.types.InheritableAttribute.init))
		return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([typeEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.has` hook (`AT-Core`, `AT-Type`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesHasHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	if (!doir.core.evaluation.recordRead(*evaluation, target)) return doir.core.host.HookResult.failed;
	immutable attrId = arguments[1].bits;
	immutable at = readPositionFor(*evaluation, site, target);
	immutable present = isCoreAttributeId(attrId)
		? hasCoreAttribute(*evaluation, target, attrId, at)
		: hasUserAttributeById(*evaluation, target, attrId, at);
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], present ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.has_effective` hook (`AT-Inherit`, `AT-Core`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesHasEffectiveHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	immutable attrId = arguments[1].bits;
	immutable owner = isCoreAttributeId(attrId)
		? findEffectiveCoreOwner(*evaluation, site, target, attrId)
		: findEffectiveUserOwner(*evaluation, site, target, attrId);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], owner != ecrs.registry.invalidEntity ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.get` hook (`AT-Core`, `AT-Set`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesGetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	if (!doir.core.evaluation.recordRead(*evaluation, target)) return doir.core.host.HookResult.failed;
	immutable attrId = arguments[1].bits;
	immutable at = readPositionFor(*evaluation, site, target);
	if (isCoreAttributeId(attrId)) {
		if (!hasCoreAttribute(*evaluation, target, attrId, at)) {
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Core: entity does not carry this core attribute", "check `compiler.attributes.has` before calling `compiler.attributes.get`");
			return doir.core.host.HookResult.failed;
		}
		immutable packedMeta = (attrId & 0xFFUL) | ((cast(ulong) evaluation.activeTarget & 0x7F_FFFFUL) << 8);
		*result = doir.core.components.semantics.Comptime([target], packedMeta, doir.core.components.semantics.ComptimeKind.coreAttribute);
		return doir.core.host.HookResult.done;
	}
	return readUserAttributeById(*evaluation, site, target, attrId, at, *result);
}

/// Package-internal Level-0 `compiler.attributes.get_effective` hook (`AT-Inherit`, `AT-Core`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesGetEffectiveHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	immutable attrId = arguments[1].bits;
	if (isCoreAttributeId(attrId)) {
		immutable owner = findEffectiveCoreOwner(*evaluation, site, target, attrId);
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		if (owner == ecrs.registry.invalidEntity) {
			cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Core: entity does not carry this effective core attribute", "check `compiler.attributes.has_effective` before calling `compiler.attributes.get_effective`");
			return doir.core.host.HookResult.failed;
		}
		immutable isMergedLinker = attrId == doir.core.components.types.CoreAttributeId.linkerMetadata;
		immutable packedMeta = (attrId & 0xFFUL)
			| ((cast(ulong) evaluation.activeTarget & 0x7F_FFFFUL) << 8)
			| (isMergedLinker ? coreHandleEffectiveBit : 0UL);
		*result = doir.core.components.semantics.Comptime([isMergedLinker ? target : owner], packedMeta, doir.core.components.semantics.ComptimeKind.coreAttribute);
		return doir.core.host.HookResult.done;
	}
	immutable owner = findEffectiveUserOwner(*evaluation, site, target, attrId);
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	if (owner == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Get: entity does not carry the requested effective attribute", "check `std.attributes.has_effective` before calling `std.attributes.get_effective`");
		return doir.core.host.HookResult.failed;
	}
	return readUserAttributeById(*evaluation, site, owner, attrId, readPositionFor(*evaluation, site, owner), *result);
}

/// Package-internal Level-0 `compiler.attributes.mark` hook (`AT-Set`, `M-Freeze`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesMarkHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	immutable attrId = arguments[1].bits;
	if (!checkWritable(*evaluation, site, target, attrId, true)) return doir.core.host.HookResult.failed;
	if (attrId == doir.core.components.types.CoreAttributeId.noAlias) {
		if (!writeOwnedComponent(*evaluation, target, doir.core.components.types.NoAlias([ecrs.registry.invalidEntity])))
			return doir.core.host.HookResult.failed;
		*result = doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	immutable attrType = findTypeForAttributeId(*evaluation, attrId);
	if (attrType == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Set: unknown attribute id passed to `compiler.attributes.mark`", "obtain an attribute id via `compiler.attributes.id_of_type`");
		return doir.core.host.HookResult.failed;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*evaluation, attrType, fields)) return doir.core.host.HookResult.failed;
	if (fp.dynarray.size(fields) != 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Set: `attributes.mark` requires a marker attribute type with no fields", "use `attributes.set` to supply a value for an attribute with fields");
		return doir.core.host.HookResult.failed;
	}
	if (!appendAttributeLog(*evaluation, site, target, attrType, ecrs.registry.invalidEntity))
		return doir.core.host.HookResult.failed;
	*result = doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.set` hook (`AT-Core`, `AT-Set`, `M-Freeze`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesSetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, arguments[0].entity);
	immutable attrId = arguments[1].bits;
	if (!checkWritable(*evaluation, site, target, attrId, false)) return doir.core.host.HookResult.failed;
	if (isCoreAttributeId(attrId)) {
		if (!writeCoreAttribute(*evaluation, site, target, attrId, arguments[2])) return doir.core.host.HookResult.failed;
		*result = arguments[2];
		return doir.core.host.HookResult.done;
	}
	return writeUserAttribute(*evaluation, site, target, attrId, arguments[2], *result);
}

/// Package-internal Level-0 `compiler.attributes.query_count` hook (`AT-Query`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesQueryCountHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 2 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity || arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable matched = queryCount(*evaluation, site, arguments[0].entity, arguments[1].bits);
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], matched, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.query_at` hook (`AT-Query`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesQueryAtHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = evaluationOf(host);
	if (count != 3 || arguments is null || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity
		|| arguments[1].kind != doir.core.components.semantics.ComptimeKind.integer
		|| arguments[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable entity = queryAt(*evaluation, site, arguments[0].entity, arguments[1].bits, cast(size_t) arguments[2].bits);
	*result = doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

/// Package-internal Level-0 `compiler.attributes.active_target` hook (`T-Split`).
package(doir.core) extern(C) doir.core.host.HookResult compilerAttributesActiveTargetHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	if (count != 0) return doir.core.host.HookResult.pending;
	auto evaluation = evaluationOf(host);
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], evaluation.activeTarget, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}


// --- helpers -----------------------------------------------------------------

private doir.core.evaluation.Evaluation* evaluationOf(void* host) @trusted {
	assert(host !is null, "Level-0 attribute hook called without an evaluation");
	return cast(doir.core.evaluation.Evaluation*) host;
}

private doir.core.positions.Position positionOf(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	if (site == ecrs.registry.invalidEntity) return doir.core.positions.end;
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, site);
	return key is null ? doir.core.positions.end : key.at;
}

private bool isFrozenTarget(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	if (site == ecrs.registry.invalidEntity) return false;
	immutable siteRoot = doir.core.modifiers.rootOf(*evaluation.store, site);
	immutable targetRoot = doir.core.modifiers.rootOf(*evaluation.store, target);
	if (targetRoot == ecrs.registry.invalidEntity || siteRoot == targetRoot) return false;
	if (evaluation.rewriteRoot != ecrs.registry.invalidEntity && isWithinScope(*evaluation.store, target, evaluation.rewriteRoot)) return false;
	if (ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*evaluation.store, targetRoot)) return true;
	if (siteRoot == ecrs.registry.invalidEntity) return false;
	immutable siteLevel = doir.core.evaluation.levelOf(evaluation, siteRoot);
	immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
	return siteLevel != fp.pointer.notFound && targetLevel != fp.pointer.notFound && targetLevel > siteLevel;
}

private doir.core.positions.Position readPositionFor(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	if (evaluation.rewriteRoot != ecrs.registry.invalidEntity || evaluation.readOnlyIr || isFrozenTarget(evaluation, site, target))
		return doir.core.positions.end;
	immutable siteRoot = site == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.modifiers.rootOf(*evaluation.store, site);
	immutable targetRoot = target == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : doir.core.modifiers.rootOf(*evaluation.store, target);
	if (siteRoot != ecrs.registry.invalidEntity && targetRoot != ecrs.registry.invalidEntity && siteRoot != targetRoot) {
		immutable siteLevel = doir.core.evaluation.levelOf(evaluation, siteRoot);
		immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
		if (siteLevel != fp.pointer.notFound && targetLevel != fp.pointer.notFound && siteLevel != targetLevel)
			return doir.core.positions.end;
	}
	return positionOf(evaluation, site);
}

private bool entryVisible(ref const doir.core.evaluation.Evaluation evaluation, doir.core.positions.Position entryAt, doir.core.positions.Position readAt) {
	if (evaluation.positions is null || readAt == doir.core.positions.end) return true;
	return doir.core.positions.compare(*evaluation.positions, entryAt, readAt) <= 0;
}

private bool isOwnedByEvaluation(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (fp.dynarray.size(evaluation.levels) == 0 && fp.dynarray.size(evaluation.files) == 0)
		return true;
	immutable root = doir.core.modifiers.rootOf(*evaluation.store, entity);
	foreach (level; fp.dynarray.slice(evaluation.levels))
		if (level != ecrs.registry.invalidEntity && root == level) return true;
	foreach (ref imported; fp.dynarray.slice(evaluation.imports))
		if (imported.root != ecrs.registry.invalidEntity && root == imported.root) return true;
	foreach (ref file; fp.dynarray.slice(evaluation.files))
		if (file.root != ecrs.registry.invalidEntity && root == file.root) return true;
	return false;
}

private bool isAttributeIdTaken(ref const doir.core.evaluation.Evaluation evaluation, ulong wanted, ecrs.registry.EntityId excluding) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.AttributeId)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(*evaluation.store, compId);
	if (storage !is null) {
		foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
			if (owner == ecrs.registry.invalidEntity || owner == excluding) continue;
			if (!isOwnedByEvaluation(evaluation, owner)) continue;
			if (ecrs.context.getComponent!(doir.core.components.types.AttributeId)(*evaluation.store, owner).value == wanted) return true;
		}
	}
	foreach (ref item; fp.dynarray.slice(evaluation.namedAttributeIds))
		if (item.id == wanted) return true;
	return false;
}

private ulong allocateUserAttributeId(ref doir.core.evaluation.Evaluation evaluation) {
	if (evaluation.nextAttributeId < doir.core.components.types.firstUserAttributeId)
		evaluation.nextAttributeId = doir.core.components.types.firstUserAttributeId;
	while (isAttributeIdTaken(evaluation, evaluation.nextAttributeId, ecrs.registry.invalidEntity))
		++evaluation.nextAttributeId;
	return evaluation.nextAttributeId++;
}

private ecrs.registry.EntityId findTypeForAttributeId(ref const doir.core.evaluation.Evaluation evaluation, ulong attrId) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.AttributeId)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(*evaluation.store, compId);
	if (storage is null) return ecrs.registry.invalidEntity;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		if (!isOwnedByEvaluation(evaluation, owner)) continue;
		if (ecrs.context.getComponent!(doir.core.components.types.AttributeId)(*evaluation.store, owner).value == attrId)
			return owner;
	}
	return ecrs.registry.invalidEntity;
}

private const(doir.core.components.ast.TypeOf)* findTypeOfForTarget(ref const ecrs.context.Context store, ecrs.registry.EntityId target, uint targetIndex) {
	if (const perTarget = doir.core.components.lowering.findPerTarget!(doir.core.components.ast.TypeOf)(store, target, targetIndex))
		return perTarget;
	return targetIndex == 0 ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, target);
}

private const(doir.core.components.semantics.Comptime)* findComptimeForTarget(ref const ecrs.context.Context store, ecrs.registry.EntityId target, uint targetIndex) {
	if (const perTarget = doir.core.components.lowering.findPerTarget!(doir.core.components.semantics.Comptime)(store, target, targetIndex))
		return perTarget;
	return targetIndex == 0 ? null : ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, target);
}

private bool hasCoreAstAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, doir.core.positions.Position at) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.location) {
		if (ecrs.context.hasComponent!(doir.core.components.types.SourceLocationValue)(*store, target)
			|| ecrs.context.hasComponent!(doir.core.components.source.SourceAnnotation)(*store, target))
			return true;
		const range = doir.core.locations.rootRange(*store, target);
		return !range.isNull && doir.core.evaluation.fileOf(evaluation, range.get.root) !is null;
	}
	if (coreId == Core.flags)
		return doir.core.types.flagsAt(evaluation, target, at) != 0
			|| ecrs.context.hasComponent!(doir.core.components.ast.Flags)(*store, target)
			|| ecrs.context.hasComponent!(doir.core.components.effects.FrozenFlags)(*store, target);
	if (coreId == Core.name) return ecrs.context.hasComponent!(doir.core.components.ast.Name)(*store, target);
	if (coreId == Core.symbolName) return ecrs.context.hasComponent!(doir.core.components.types.SymbolName)(*store, staticMetadataTarget(*store, target));
	if (coreId == Core.parent) return ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*store, target);
	if (coreId == Core.block) return doir.core.evaluation.hasBody(*store, target);
	if (coreId == Core.typeOf)
		return findTypeOfForTarget(*store, target, evaluation.activeTarget) !is null;
	return false;
}

private bool hasCoreTypeAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, doir.core.positions.Position at) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.typeDefinition) return ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, target);
	if (coreId == Core.pointerInformation) return ecrs.context.hasComponent!(doir.core.components.types.PointerInformation)(*store, target);
	if (coreId == Core.callInformation) return ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, target);
	if (coreId == Core.functionSignature)
		return (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, target)
				|| ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, target))
			&& ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*store, target)
			&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, target);
	if (coreId == Core.comptimeValue)
		return findComptimeForTarget(*store, target, evaluation.activeTarget) !is null
			|| ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, target);
	if (coreId == Core.fieldLayout) {
		if (doir.core.components.lowering.findPerTarget!(doir.core.components.types.FieldLayout)(*store, target, evaluation.activeTarget) !is null)
			return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
		if (parent is null) return false;
		return !doir.core.types.fieldOffsetOf(evaluation, parent.parent, target, at).isNull;
	}
	return false;
}

private bool hasCoreLoweringAttribute(ref const ecrs.context.Context store, ecrs.registry.EntityId target, ulong coreId, uint activeTarget) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.loweredFrom) return ecrs.context.hasComponent!(doir.core.components.lowering.LoweredFrom)(store, target);
	if (coreId == Core.effectEdge) return ecrs.context.hasComponent!(doir.core.components.lowering.EffectEdge)(store, target);
	if (coreId == Core.extraSuccessor) return ecrs.context.hasComponent!(doir.core.components.lowering.ExtraSuccessor)(store, target);
	if (coreId == Core.physicalRegister)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(store, target, activeTarget) !is null;
	if (coreId == Core.codeSpan)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.CodeSpan)(store, target, activeTarget) !is null;
	if (coreId == Core.blockPasses) return ecrs.context.hasComponent!(doir.core.components.types.BlockPasses)(store, target);
	if (coreId == Core.linkerMetadata) return ecrs.context.hasComponent!(doir.core.components.types.LinkerMetadata)(store, staticMetadataTarget(store, target));
	if (coreId == Core.exceptionPersonality) return ecrs.context.hasComponent!(doir.core.components.types.ExceptionPersonality)(store, target);
	return hasCoreExtendedAttribute(store, target, coreId, activeTarget);
}

private bool hasCoreExtendedAttribute(ref const ecrs.context.Context store, ecrs.registry.EntityId target, ulong coreId, uint activeTarget) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.frameLayout)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(store, target, activeTarget) !is null;
	if (coreId == Core.stackOffset)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.StackOffset)(store, target, activeTarget) !is null;
	if (coreId == Core.syntaxNode) return ecrs.context.hasComponent!(doir.core.components.types.SyntaxNode)(store, target);
	if (coreId == Core.syntaxChildren) return ecrs.context.hasComponent!(doir.core.components.types.SyntaxChildren)(store, target);
	if (coreId == Core.syntaxParent) return ecrs.context.hasComponent!(doir.core.components.types.SyntaxParent)(store, target);
	if (coreId == Core.syntaxTokens) return ecrs.context.hasComponent!(doir.core.components.types.SyntaxTokens)(store, target);
	if (coreId == Core.syntaxDiagnostic) return ecrs.context.hasComponent!(doir.core.components.types.SyntaxDiagnostic)(store, target);
	if (coreId == Core.aliasScope) return ecrs.context.hasComponent!(doir.core.components.types.AliasScope)(store, target);
	if (coreId == Core.noAlias) return ecrs.context.hasComponent!(doir.core.components.types.NoAlias)(store, target);
	if (coreId == Core.tbaaType) return ecrs.context.hasComponent!(doir.core.components.types.TbaaType)(store, target);
	if (coreId == Core.pointerProvenance) return ecrs.context.hasComponent!(doir.core.components.types.PointerProvenance)(store, target);
	if (coreId == Core.gcRoot) return ecrs.context.hasComponent!(doir.core.components.types.GcRoot)(store, target);
	if (coreId == Core.gcSafepoint)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.GcSafepoint)(store, target, activeTarget) !is null;
	if (coreId == Core.unwindLsda)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.UnwindLsda)(store, target, activeTarget) !is null;
	if (coreId == Core.abi) return ecrs.context.hasComponent!(doir.core.components.types.AbiOverride)(store, target);
	if (coreId == Core.mangler) return ecrs.context.hasComponent!(doir.core.components.types.ManglerOverride)(store, staticMetadataTarget(store, target));
	return false;
}

private ecrs.registry.EntityId metadataParentOf(ref const ecrs.context.Context store, ecrs.registry.EntityId cursor) {
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor))
		return parent.parent;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(store, cursor))
		return slot.site;
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findEffectiveAbiOwner(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	auto store = evaluation.store;
	if (!doir.core.evaluation.recordRead(evaluation, target)) return ecrs.registry.invalidEntity;
	if (ecrs.context.hasComponent!(doir.core.components.types.AbiOverride)(*store, target)) return target;
	if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, target))
		return ecrs.registry.invalidEntity;
	if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target)) {
		immutable typeEntity = doir.core.types.demandThrough(evaluation, declared.type);
		if (typeEntity != ecrs.registry.invalidEntity) {
			if (!doir.core.evaluation.recordRead(evaluation, typeEntity)) return ecrs.registry.invalidEntity;
			if (ecrs.context.hasComponent!(doir.core.components.types.AbiOverride)(*store, typeEntity)) return typeEntity;
		}
	}
	ecrs.registry.EntityId cursor = target;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
		if (!doir.core.evaluation.recordRead(evaluation, cursor)) return ecrs.registry.invalidEntity;
		if (ecrs.context.hasComponent!(doir.core.components.types.AbiOverride)(*store, cursor)) return cursor;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findEffectiveCoreOwner(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId) {
	if (target == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.abi) return findEffectiveAbiOwner(evaluation, target);
	if (!isInheritableCoreAttributeId(coreId)) {
		if (!doir.core.evaluation.recordRead(evaluation, target)) return ecrs.registry.invalidEntity;
		return hasCoreAttribute(evaluation, target, coreId, readPositionFor(evaluation, site, target)) ? target : ecrs.registry.invalidEntity;
	}
	auto store = evaluation.store;
	immutable useStaticStart = coreId == Core.linkerMetadata || coreId == Core.mangler;
	ecrs.registry.EntityId cursor = useStaticStart ? staticMetadataTarget(*store, target) : target;
	if (cursor != target && !doir.core.evaluation.recordRead(evaluation, target)) return ecrs.registry.invalidEntity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (!doir.core.evaluation.recordRead(evaluation, cursor)) return ecrs.registry.invalidEntity;
		if (hasCoreAttribute(evaluation, cursor, coreId, readPositionFor(evaluation, site, cursor))) return cursor;
		immutable next = useStaticStart ? metadataParentOf(*store, cursor) : (ecrs.context.hasComponent!(doir.core.components.ast.Parent)(*store, cursor) ? ecrs.context.getComponent!(doir.core.components.ast.Parent)(*store, cursor).parent : ecrs.registry.invalidEntity);
		if (next == ecrs.registry.invalidEntity || next == cursor) break;
		cursor = next;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findEffectiveUserOwner(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong attrId) {
	if (target == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!doir.core.evaluation.recordRead(evaluation, target)) return ecrs.registry.invalidEntity;
	if (hasUserAttributeById(evaluation, target, attrId, readPositionFor(evaluation, site, target))) return target;
	immutable attrType = findTypeForAttributeId(evaluation, attrId);
	if (attrType == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.types.InheritableAttribute)(*evaluation.store, attrType))
		return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId cursor = target;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
		if (!doir.core.evaluation.recordRead(evaluation, cursor)) return ecrs.registry.invalidEntity;
		if (hasUserAttributeById(evaluation, cursor, attrId, readPositionFor(evaluation, site, cursor))) return cursor;
	}
	return ecrs.registry.invalidEntity;
}

private bool hasUserAttributeById(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong attrId, doir.core.positions.Position at) {
	const log = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*evaluation.store, target);
	if (log is null) return false;
	foreach (ref entry; fp.dynarray.slice(log.entries)) {
		if (!entryVisible(evaluation, entry.at, at)) continue;
		const idComp = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, entry.effect.related[0]);
		if (idComp !is null && idComp.value == attrId) return true;
	}
	return false;
}

private doir.core.host.HookResult readUserAttributeById(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong attrId, doir.core.positions.Position at, ref doir.core.components.semantics.Comptime outValue) {
	const log = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*evaluation.store, target);
	ecrs.registry.EntityId latestValue = ecrs.registry.invalidEntity;
	bool found = false;
	if (log !is null) {
		foreach (ref entry; fp.dynarray.slice(log.entries)) {
			if (!entryVisible(evaluation, entry.at, at)) continue;
			const idComp = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, entry.effect.related[0]);
			if (idComp !is null && idComp.value == attrId) {
				found = true;
				latestValue = entry.effect.related[1];
			}
		}
	}
	if (!found || latestValue == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "AT-Get: entity does not carry the requested attribute", "check `std.attributes.has` before calling `std.attributes.get`");
		return doir.core.host.HookResult.failed;
	}
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, latestValue)) {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, latestValue)) {
			outValue = *folded;
			return doir.core.host.HookResult.done;
		}
	}
	outValue = doir.core.components.semantics.Comptime([latestValue], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

private bool checkWritable(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong attrId, bool isMark) {
	if (evaluation.readOnlyIr) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot mutate attributes inside a read-only check or query", "perform attribute mutations during ascent or a lowering pass");
		return false;
	}
	if (isFrozenTarget(evaluation, site, target)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], "declared in a frozen level or imported file here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot modify attributes on a frozen entity", "attach attributes inside the level that declares the entity", related[]);
		return false;
	}
	if (!isCoreAttributeId(attrId)) return true;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (isMark) {
		if (attrId == Core.noAlias) return true;
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: this pinned core attribute is read-only", "use `compiler.builder` or `compiler.attributes.set` instead of `compiler.attributes.mark`");
		return false;
	}
	immutable writable = attrId == Core.symbolName
		|| attrId == Core.physicalRegister
		|| attrId == Core.blockPasses
		|| attrId == Core.linkerMetadata
		|| attrId == Core.exceptionPersonality
		|| attrId == Core.frameLayout
		|| attrId == Core.stackOffset
		|| attrId == Core.syntaxNode
		|| attrId == Core.syntaxParent
		|| attrId == Core.syntaxDiagnostic
		|| (attrId >= Core.aliasScope && attrId <= Core.mangler);
	if (writable) return true;
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: this pinned core attribute is read-only", "use `compiler.builder` or language modifiers instead of `compiler.attributes.set`");
	return false;
}

private bool appendAttributeLog(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ecrs.registry.EntityId attrType, ecrs.registry.EntityId valueEntity) {
	auto store = evaluation.store;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.AttributesLog)(*store, target);
	if (log is null) {
		evaluation.refused = true;
		return false;
	}
	immutable owner = evaluation.logOwner != ecrs.registry.invalidEntity ? evaluation.logOwner : site;
	ecrs.relation.Relation!2 pair;
	pair.related = [attrType, valueEntity];
	immutable entry = doir.core.logs.Entry!(ecrs.relation.Relation!2)([owner], positionOf(evaluation, site), pair);
	if (!fp.dynarray.pushBack(log.entries, entry)
		|| !doir.core.evaluation.wrote!(doir.core.components.effects.AttributesLog)(evaluation, target)) {
		evaluation.refused = true;
		return false;
	}
	++evaluation.storeMutations;
	return true;
}

private const(doir.core.components.semantics.Comptime)[] aggregateFieldsOf(ref const ecrs.context.Context store, doir.core.components.semantics.Comptime value) {
	if (value.kind != doir.core.components.semantics.ComptimeKind.entity || value.entity == ecrs.registry.invalidEntity)
		return null;
	if (const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(store, value.entity))
		return fp.dynarray.slice(agg.items);
	return null;
}

private ecrs.registry.EntityId staticMetadataTarget(ref const ecrs.context.Context store, ecrs.registry.EntityId target) {
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, target))
		if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer
			&& folded.bits == 0
			&& ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(store, folded.entity))
			return folded.entity;
	return target;
}

private doir.core.strings.StringId nonEmptyStringId(ref const doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime field) {
	if (field.kind != doir.core.components.semantics.ComptimeKind.bytes) return doir.core.strings.unnamed;
	immutable id = doir.core.strings.StringId(cast(uint) field.bits);
	if (id == doir.core.strings.unnamed) return doir.core.strings.unnamed;
	if (evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, id).length == 0)
		return doir.core.strings.unnamed;
	return id;
}

private bool writeCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, doir.core.components.semantics.Comptime value) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	const fields = aggregateFieldsOf(*store, value);
	if (coreId == Core.symbolName) {
		doir.core.strings.StringId textId = doir.core.strings.unnamed;
		if (value.kind == doir.core.components.semantics.ComptimeKind.bytes) textId = doir.core.strings.StringId(cast(uint) value.bits);
		else if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.bytes) textId = doir.core.strings.StringId(cast(uint) fields[0].bits);
		else return reportCoreWriteError(evaluation, site, "symbol_name");
		return writeOwnedComponent(evaluation, staticMetadataTarget(*store, target), doir.core.components.types.SymbolName(textId));
	}
	if (coreId == Core.blockPasses) {
		doir.core.strings.StringId textId = doir.core.strings.unnamed;
		if (value.kind == doir.core.components.semantics.ComptimeKind.bytes) textId = doir.core.strings.StringId(cast(uint) value.bits);
		else if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.bytes) textId = doir.core.strings.StringId(cast(uint) fields[0].bits);
		else return reportCoreWriteError(evaluation, site, "block_passes");
		return writeOwnedComponent(evaluation, target, doir.core.components.types.BlockPasses(textId));
	}
	if (coreId == Core.exceptionPersonality) {
		ecrs.registry.EntityId fnEntity = ecrs.registry.invalidEntity;
		if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.entity) fnEntity = fields[0].entity;
		else if (value.kind == doir.core.components.semantics.ComptimeKind.entity) fnEntity = value.entity;
		else return reportCoreWriteError(evaluation, site, "exception_personality");
		return writeOwnedComponent(evaluation, target, doir.core.components.types.ExceptionPersonality([fnEntity]));
	}
	if (coreId == Core.linkerMetadata && fields.length >= 5) {
		doir.core.components.types.LinkerMetadata metadata;
		metadata.binding = cast(doir.core.components.types.LinkerBinding) fields[0].bits;
		metadata.visibility = cast(doir.core.components.types.LinkerVisibility) fields[1].bits;
		metadata.sectionGroup = nonEmptyStringId(evaluation, fields[2]);
		metadata.symbolVersion = nonEmptyStringId(evaluation, fields[3]);
		metadata.initializationPriority = cast(int) fields[4].bits;
		if (fields.length >= 6)
			metadata.sectionName = nonEmptyStringId(evaluation, fields[5]);
		if (fields.length >= 7)
			metadata.aliasTarget = nonEmptyStringId(evaluation, fields[6]);
		if (fields.length >= 8)
			metadata.isUsed = cast(ubyte) (fields[7].bits != 0 ? 1 : 0);
		return writeOwnedComponent(evaluation, staticMetadataTarget(*store, target), metadata);
	}
	if (coreId == Core.physicalRegister || coreId == Core.frameLayout || coreId == Core.stackOffset)
		return writeRegallocCoreAttribute(evaluation, site, target, coreId, value, fields);
	if (coreId >= Core.syntaxNode && coreId <= Core.syntaxDiagnostic)
		return writeSyntaxCoreAttribute(evaluation, site, target, coreId, value, fields);
	if (coreId >= Core.aliasScope && coreId <= Core.unwindLsda)
		return writeSemanticCoreAttribute(evaluation, site, target, coreId, value, fields);
	if (coreId == Core.abi || coreId == Core.mangler)
		return writeOverrideCoreAttribute(evaluation, site, target, coreId, value, fields);
	return reportCoreWriteError(evaluation, site, "linker_metadata");
}

private bool writeOverrideCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, doir.core.components.semantics.Comptime value, const(doir.core.components.semantics.Comptime)[] fields) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.abi) {
		ecrs.registry.EntityId abiNs = ecrs.registry.invalidEntity;
		if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.entity) abiNs = fields[0].entity;
		else if (value.kind == doir.core.components.semantics.ComptimeKind.entity) abiNs = value.entity;
		else return reportCoreWriteError(evaluation, site, "abi");
		if (abiNs != ecrs.registry.invalidEntity) abiNs = doir.core.types.demandThrough(evaluation, abiNs);
		return writeOwnedComponent(evaluation, target, doir.core.components.types.AbiOverride([abiNs]));
	}
	if (coreId == Core.mangler && fields.length >= 2 && fields[0].kind == doir.core.components.semantics.ComptimeKind.entity) {
		ecrs.registry.EntityId manglerEnt = fields[0].entity;
		if (manglerEnt != ecrs.registry.invalidEntity) manglerEnt = doir.core.types.demandThrough(evaluation, manglerEnt);
		immutable mode = fields[1].bits != 0 ? doir.core.components.types.ManglerMode.hook : doir.core.components.types.ManglerMode.unmangled;
		return writeOwnedComponent(evaluation, staticMetadataTarget(*store, target), doir.core.components.types.ManglerOverride([manglerEnt], mode));
	}
	return reportCoreWriteError(evaluation, site, "mangler");
}

private bool writePerTargetOwned(C)(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, C component) {
	if (!doir.core.components.lowering.setPerTarget!C(*evaluation.store, target, evaluation.activeTarget, component)) {
		evaluation.refused = true;
		return false;
	}
	if (evaluation.activeTarget == 0 && !doir.core.evaluation.wrote!C(evaluation, target)) {
		evaluation.refused = true;
		return false;
	}
	++evaluation.storeMutations;
	return true;
}

private bool writeRegallocCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, doir.core.components.semantics.Comptime value, const(doir.core.components.semantics.Comptime)[] fields) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.physicalRegister && fields.length >= 3) {
		immutable kind = fields[0].bits != 0 ? doir.core.components.lowering.PhysicalReg.Kind.spill : doir.core.components.lowering.PhysicalReg.Kind.register;
		immutable slot = kind == doir.core.components.lowering.PhysicalReg.Kind.spill ? cast(uint) cast(int) fields[2].bits : cast(uint) fields[1].bits;
		return writePerTargetOwned(evaluation, target, doir.core.components.lowering.PhysicalReg(slot, kind));
	}
	if (coreId == Core.frameLayout && fields.length >= 4) {
		doir.core.components.lowering.FrameLayout layout;
		layout.frameSize = fields[0].bits;
		layout.frameAlignment = fields[1].bits != 0 ? fields[1].bits : 16;
		layout.calleeSavedMask = fields[3].bits;
		uint written = 0;
		foreach (uint reg; 0 .. 64) {
			if ((layout.calleeSavedMask & (1UL << reg)) == 0) continue;
			if (written < doir.core.components.lowering.maxCalleeSavedRegisters) layout.calleeSaved[written++] = reg;
		}
		immutable requested = cast(uint) fields[2].bits;
		immutable withinWritten = requested != 0 && requested <= written;
		layout.calleeSavedCount = withinWritten ? requested : written;
		return writePerTargetOwned(evaluation, target, layout);
	}
	if (coreId == Core.stackOffset) {
		long offset = 0;
		if (fields.length >= 1) offset = cast(long) fields[0].bits;
		else if (value.kind == doir.core.components.semantics.ComptimeKind.integer) offset = cast(long) value.bits;
		else return reportCoreWriteError(evaluation, site, "stack_offset");
		return writePerTargetOwned(evaluation, target, doir.core.components.lowering.StackOffset(offset));
	}
	return reportCoreWriteError(evaluation, site, "frame_layout");
}

private bool writeSyntaxCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, doir.core.components.semantics.Comptime value, const(doir.core.components.semantics.Comptime)[] fields) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.syntaxNode && fields.length >= 8) {
		doir.core.components.types.SyntaxNode node;
		node.startByte = cast(size_t) fields[0].bits;
		node.byteLength = cast(uint) fields[1].bits;
		node.firstToken = cast(uint) fields[2].bits;
		node.tokenCount = cast(uint) fields[3].bits;
		node.ruleId = cast(uint) fields[4].bits;
		node.tokenKind = cast(ushort) fields[5].bits;
		node.kind = cast(doir.core.components.types.SyntaxNodeKind) fields[6].bits;
		node.flags = cast(ubyte) fields[7].bits;
		return writeOwnedComponent(evaluation, target, node);
	}
	if (coreId == Core.syntaxParent) {
		ecrs.registry.EntityId parentEntity = ecrs.registry.invalidEntity;
		if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.entity) parentEntity = fields[0].entity;
		else if (value.kind == doir.core.components.semantics.ComptimeKind.entity) parentEntity = value.entity;
		else return reportCoreWriteError(evaluation, site, "syntax_parent");
		return writeOwnedComponent(evaluation, target, doir.core.components.types.SyntaxParent([parentEntity]));
	}
	if (coreId == Core.syntaxDiagnostic && fields.length >= 8) {
		doir.core.components.types.SyntaxDiagnostic diagnostic;
		diagnostic.startByte = cast(size_t) fields[0].bits;
		diagnostic.endByte = cast(size_t) fields[1].bits;
		diagnostic.code = fields[2].kind == doir.core.components.semantics.ComptimeKind.bytes ? doir.core.strings.StringId(cast(uint) fields[2].bits) : doir.core.strings.unnamed;
		diagnostic.message = fields[3].kind == doir.core.components.semantics.ComptimeKind.bytes ? doir.core.strings.StringId(cast(uint) fields[3].bits) : doir.core.strings.unnamed;
		diagnostic.expected = fields[4].kind == doir.core.components.semantics.ComptimeKind.bytes ? doir.core.strings.StringId(cast(uint) fields[4].bits) : doir.core.strings.unnamed;
		diagnostic.failureLabel = cast(uint) fields[5].bits;
		diagnostic.severity = cast(ubyte) fields[6].bits;
		diagnostic.targetNode = fields[7].kind == doir.core.components.semantics.ComptimeKind.entity ? fields[7].entity : ecrs.registry.invalidEntity;
		return writeOwnedComponent(evaluation, target, diagnostic);
	}
	return reportCoreWriteError(evaluation, site, "syntax_node");
}

private bool writeSemanticCoreAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, doir.core.components.semantics.Comptime value, const(doir.core.components.semantics.Comptime)[] fields) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.aliasScope && fields.length >= 2)
		return writeOwnedComponent(evaluation, target, doir.core.components.types.AliasScope([fields[0].entity], fields[1].bits));
	if (coreId == Core.noAlias) {
		ecrs.registry.EntityId scopeEntity = ecrs.registry.invalidEntity;
		if (fields.length >= 1 && fields[0].kind == doir.core.components.semantics.ComptimeKind.entity) scopeEntity = fields[0].entity;
		else if (value.kind == doir.core.components.semantics.ComptimeKind.entity) scopeEntity = value.entity;
		return writeOwnedComponent(evaluation, target, doir.core.components.types.NoAlias([scopeEntity]));
	}
	if (coreId == Core.tbaaType && fields.length >= 4) {
		immutable tag = fields[1].kind == doir.core.components.semantics.ComptimeKind.bytes ? doir.core.strings.StringId(cast(uint) fields[1].bits) : doir.core.strings.unnamed;
		return writeOwnedComponent(evaluation, target, doir.core.components.types.TbaaType([fields[0].entity], tag, fields[2].bits, cast(ubyte) fields[3].bits));
	}
	if (coreId == Core.pointerProvenance && fields.length >= 2)
		return writeOwnedComponent(evaluation, target, doir.core.components.types.PointerProvenance([fields[0].entity], cast(doir.core.components.types.PointerProvenanceKind) fields[1].bits));
	if (coreId == Core.gcRoot && fields.length >= 2)
		return writeOwnedComponent(evaluation, target, doir.core.components.types.GcRoot([fields[0].entity], cast(doir.core.components.types.GcRootKind) fields[1].bits));
	if (coreId == Core.gcSafepoint && fields.length >= 3)
		return writePerTargetOwned(evaluation, target, doir.core.components.lowering.GcSafepoint([fields[0].entity], fields[1].bits, fields[2].bits));
	if (coreId == Core.unwindLsda && fields.length >= 4)
		return writePerTargetOwned(evaluation, target, doir.core.components.lowering.UnwindLsda([fields[0].entity, fields[1].entity], fields[2].bits, cast(ubyte) fields[3].bits));
	return reportCoreWriteError(evaluation, site, "semantic_attribute");
}

private bool writeOwnedComponent(C)(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, C component) {
	if (!ecrs.context.setComponent!C(*evaluation.store, target, component)
		|| !doir.core.evaluation.wrote!C(evaluation, target)) {
		evaluation.refused = true;
		return false;
	}
	++evaluation.storeMutations;
	return true;
}

private bool reportCoreWriteError(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] name) {
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "AT-Core: invalid value payload for pinned core attribute", name);
	return false;
}

private doir.core.host.HookResult writeUserAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong attrId, doir.core.components.semantics.Comptime value, ref doir.core.components.semantics.Comptime outResult) {
	immutable attrType = findTypeForAttributeId(evaluation, attrId);
	if (attrType == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "AT-Set: unknown attribute id passed to `compiler.attributes.set`", "obtain an attribute id via `compiler.attributes.id_of_type`");
		return doir.core.host.HookResult.failed;
	}
	ecrs.registry.EntityId valueType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId storedEntity = ecrs.registry.invalidEntity;
	if (value.kind == doir.core.components.semantics.ComptimeKind.entity && value.entity != ecrs.registry.invalidEntity) {
		if (ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*evaluation.store, value.entity)) {
			if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, value.entity))
				valueType = doir.core.types.demandThrough(evaluation, declared.type);
			storedEntity = value.entity;
		}
	} else if (value.entity != ecrs.registry.invalidEntity) {
		valueType = doir.core.types.demandThrough(evaluation, value.entity);
	}
	if (doir.core.types.shapeOf(*evaluation.store, attrType) != doir.core.types.Shape.none
		&& valueType != ecrs.registry.invalidEntity && !doir.core.types.equivalent(evaluation, attrType, valueType)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "AT-Set: attribute value does not match the attribute type", "pass a value whose type is the attribute type");
		return doir.core.host.HookResult.failed;
	}
	if (storedEntity == ecrs.registry.invalidEntity) {
		storedEntity = doir.core.evaluation.createEntity(evaluation, site);
		if (storedEntity == ecrs.registry.invalidEntity
			|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, storedEntity, doir.core.components.ast.TypeOf([attrType]))
			|| !ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, storedEntity, value)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	}
	if (!appendAttributeLog(evaluation, site, target, attrType, storedEntity))
		return doir.core.host.HookResult.failed;
	outResult = value;
	return doir.core.host.HookResult.done;
}

private bool isWithinScope(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId scopeEntity) {
	if (scopeEntity == ecrs.registry.invalidEntity) return true;
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (cursor == scopeEntity) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
	}
	return false;
}

private size_t storageComponentIdForCore(ulong coreId, uint activeTarget) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.location) return ecrs.registry.componentId!(doir.core.components.source.SourceSpan)();
	if (coreId == Core.flags) return ecrs.registry.componentId!(doir.core.components.ast.Flags)();
	if (coreId == Core.name) return ecrs.registry.componentId!(doir.core.components.ast.Name)();
	if (coreId == Core.symbolName) return ecrs.registry.componentId!(doir.core.components.types.SymbolName)();
	if (coreId == Core.parent) return ecrs.registry.componentId!(doir.core.components.ast.Parent)();
	if (coreId == Core.block) return ecrs.registry.componentId!(doir.core.components.ast.Block)();
	if (coreId == Core.typeOf) return doir.core.components.lowering.perTargetComponent!(doir.core.components.ast.TypeOf)(activeTarget);
	if (coreId == Core.typeDefinition) return ecrs.registry.componentId!(doir.core.components.ast.TypeDefinition)();
	if (coreId == Core.pointerInformation) return ecrs.registry.componentId!(doir.core.components.types.PointerInformation)();
	if (coreId == Core.callInformation) return ecrs.registry.componentId!(doir.core.components.ast.Call)();
	if (coreId == Core.functionSignature) return ecrs.registry.componentId!(doir.core.components.ast.FunctionInputs)();
	if (coreId == Core.comptimeValue) return doir.core.components.lowering.perTargetComponent!(doir.core.components.semantics.Comptime)(activeTarget);
	if (coreId == Core.loweredFrom) return ecrs.registry.componentId!(doir.core.components.lowering.LoweredFrom)();
	if (coreId == Core.effectEdge) return ecrs.registry.componentId!(doir.core.components.lowering.EffectEdge)();
	if (coreId == Core.extraSuccessor) return ecrs.registry.componentId!(doir.core.components.lowering.ExtraSuccessor)();
	if (coreId == Core.physicalRegister) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.PhysicalReg)(activeTarget);
	if (coreId == Core.codeSpan) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.CodeSpan)(activeTarget);
	if (coreId == Core.blockPasses) return ecrs.registry.componentId!(doir.core.components.types.BlockPasses)();
	if (coreId == Core.linkerMetadata) return ecrs.registry.componentId!(doir.core.components.types.LinkerMetadata)();
	if (coreId == Core.exceptionPersonality) return ecrs.registry.componentId!(doir.core.components.types.ExceptionPersonality)();
	if (coreId == Core.fieldLayout) return doir.core.components.lowering.perTargetComponent!(doir.core.components.types.FieldLayout)(activeTarget);
	return storageComponentIdForExtendedCore(coreId, activeTarget);
}

private size_t storageComponentIdForExtendedCore(ulong coreId, uint activeTarget) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.frameLayout) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.FrameLayout)(activeTarget);
	if (coreId == Core.stackOffset) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.StackOffset)(activeTarget);
	if (coreId == Core.syntaxNode) return ecrs.registry.componentId!(doir.core.components.types.SyntaxNode)();
	if (coreId == Core.syntaxChildren) return ecrs.registry.componentId!(doir.core.components.types.SyntaxChildren)();
	if (coreId == Core.syntaxParent) return ecrs.registry.componentId!(doir.core.components.types.SyntaxParent)();
	if (coreId == Core.syntaxTokens) return ecrs.registry.componentId!(doir.core.components.types.SyntaxTokens)();
	if (coreId == Core.syntaxDiagnostic) return ecrs.registry.componentId!(doir.core.components.types.SyntaxDiagnostic)();
	if (coreId == Core.aliasScope) return ecrs.registry.componentId!(doir.core.components.types.AliasScope)();
	if (coreId == Core.noAlias) return ecrs.registry.componentId!(doir.core.components.types.NoAlias)();
	if (coreId == Core.tbaaType) return ecrs.registry.componentId!(doir.core.components.types.TbaaType)();
	if (coreId == Core.pointerProvenance) return ecrs.registry.componentId!(doir.core.components.types.PointerProvenance)();
	if (coreId == Core.gcRoot) return ecrs.registry.componentId!(doir.core.components.types.GcRoot)();
	if (coreId == Core.gcSafepoint) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.GcSafepoint)(activeTarget);
	if (coreId == Core.unwindLsda) return doir.core.components.lowering.perTargetComponent!(doir.core.components.lowering.UnwindLsda)(activeTarget);
	if (coreId == Core.abi) return ecrs.registry.componentId!(doir.core.components.types.AbiOverride)();
	if (coreId == Core.mangler) return ecrs.registry.componentId!(doir.core.components.types.ManglerOverride)();
	return fp.pointer.notFound;
}

private struct ScanResult {
	size_t count = 0;
	ecrs.registry.EntityId found = ecrs.registry.invalidEntity;
}

private ScanResult scanAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId scopeEntity, ulong attributeId, size_t wantedIndex) {
	ScanResult scan;
	auto store = evaluation.store;
	cast(void) doir.core.evaluation.recordRead(evaluation, scopeEntity != ecrs.registry.invalidEntity ? scopeEntity : evaluation.program);
	immutable compId = isCoreAttributeId(attributeId)
		? storageComponentIdForCore(attributeId, evaluation.activeTarget)
		: ecrs.registry.componentId!(doir.core.components.effects.AttributesLog)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(*store, compId);
	if (storage is null) return scan;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity || !isWithinScope(*store, owner, scopeEntity)) continue;
		immutable at = readPositionFor(evaluation, site, owner);
		immutable matched = isCoreAttributeId(attributeId)
			? hasCoreAttribute(evaluation, owner, attributeId, at)
			: hasUserAttributeById(evaluation, owner, attributeId, at);
		if (!matched) continue;
		cast(void) doir.core.evaluation.recordRead(evaluation, owner);
		if (scan.count == wantedIndex) {
			scan.found = owner;
			return scan;
		}
		++scan.count;
	}
	return scan;
}

private doir.core.host.HookResult projectCoreField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, doir.core.components.semantics.Comptime handle, ecrs.registry.EntityId field, ref doir.core.components.semantics.Comptime outValue) {
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	if (!doir.core.evaluation.recordRead(evaluation, handle.entity)) return doir.core.host.HookResult.failed;
	const fieldNameComp = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, field);
	if (fieldNameComp is null) return doir.core.host.HookResult.pending;
	const fieldName = doir.core.strings.text(*evaluation.strings, fieldNameComp.value);
	immutable coreId = handle.bits & 0xFFUL;
	immutable targetIndex = cast(uint) ((handle.bits >> 8) & 0x7F_FFFFUL);
	immutable effective = (handle.bits & coreHandleEffectiveBit) != 0;
	immutable at = readPositionFor(evaluation, site, handle.entity);
	if (coreId <= doir.core.components.types.CoreAttributeId.typeOf)
		return projectCoreAstField(evaluation, handle.entity, coreId, targetIndex, at, fieldName, outValue);
	if (coreId <= doir.core.components.types.CoreAttributeId.comptimeValue || coreId == doir.core.components.types.CoreAttributeId.fieldLayout)
		return projectCoreTypeField(evaluation, site, handle.entity, coreId, targetIndex, at, fieldName, outValue);
	return projectCoreLoweringField(evaluation, handle.entity, coreId, targetIndex, effective, fieldName, outValue);
}

private doir.core.host.HookResult projectCoreAstField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, doir.core.positions.Position at, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.location) return projectLocationField(evaluation, target, fieldName, outValue);
	if (coreId == Core.flags && fieldName == "bits") {
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.types.flagsAt(evaluation, target, at), doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.name && fieldName == "text") {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target);
		if (named is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], named.value.value, doir.core.components.semantics.ComptimeKind.bytes);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.symbolName && fieldName == "text") {
		const sym = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*store, staticMetadataTarget(*store, target));
		if (sym is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sym.value.value, doir.core.components.semantics.ComptimeKind.bytes);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.parent && fieldName == "block") {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
		if (parent is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([parent.parent], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.block && fieldName == "count") {
		if (!doir.core.evaluation.ensureBodyHydrated(evaluation, target)) return doir.core.host.HookResult.failed;
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, target);
		if (block is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(block.related), doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.typeOf && fieldName == "type_entity") {
		const typeOf = findTypeOfForTarget(*store, target, targetIndex);
		if (typeOf is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([doir.core.types.demandThrough(evaluation, typeOf.type)], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectLocationField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	if (const locVal = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, target))
		return projectStoredLocationField(*locVal, fieldName, outValue);
	if (const annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*evaluation.store, target))
		return projectAnnotatedLocationField(evaluation, *annotated, fieldName, outValue);
	const range = doir.core.locations.rootRange(*evaluation.store, target);
	if (range.isNull) return doir.core.host.HookResult.pending;
	const file = doir.core.evaluation.fileOf(evaluation, range.get.root);
	if (file is null) return doir.core.host.HookResult.pending;
	if (fieldName == "file") return projectInternedBytes(evaluation, fp.string.slice(file.path), outValue);
	if (fieldName == "byte_start" || fieldName == "start_byte") {
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], range.get.start, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (fieldName == "byte_end" || fieldName == "end_byte") {
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], range.get.end, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (fieldName == "start_line" || fieldName == "start_column") {
		const text = fp.string.slice(file.text);
		ulong line = 1;
		ulong col = 1;
		if (range.get.end <= text.length) {
			const resolved = diagnose.resolve(diagnose.Location(diagnose.ByteRange(fp.string.slice(file.path), range.get.start, range.get.end)), text);
			line = resolved.lineColumn.start.line;
			col = resolved.lineColumn.start.column;
		}
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fieldName == "start_line" ? line : col, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectStoredLocationField(ref const doir.core.components.types.SourceLocationValue locVal, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	if (fieldName == "file") {
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], locVal.file.value, doir.core.components.semantics.ComptimeKind.bytes);
		return doir.core.host.HookResult.done;
	}
	ulong number = 0;
	if (fieldName == "byte_start" || fieldName == "start_byte") number = locVal.startByte;
	else if (fieldName == "byte_end" || fieldName == "end_byte") number = locVal.endByte;
	else if (fieldName == "start_line") number = locVal.startLine;
	else if (fieldName == "start_column") number = locVal.startColumn;
	else return doir.core.host.HookResult.pending;
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], number, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectAnnotatedLocationField(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.source.SourceAnnotation annotated, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	const lc = annotated.location;
	if (fieldName == "file") return projectInternedBytes(evaluation, lc.file, outValue);
	ulong number = 0;
	if (fieldName == "start_line") number = lc.start.line;
	else if (fieldName == "start_column") number = lc.start.column;
	else if (fieldName != "byte_start" && fieldName != "start_byte" && fieldName != "byte_end" && fieldName != "end_byte")
		return doir.core.host.HookResult.pending;
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], number, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectInternedBytes(ref doir.core.evaluation.Evaluation evaluation, const(char)[] text, ref doir.core.components.semantics.Comptime outValue) {
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	immutable id = doir.core.strings.intern(*evaluation.strings, text);
	if (id == doir.core.strings.refused) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], id.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}

// Whether `typeEntity`'s size or alignment depends on the target's pointer width (`M-Portable`).
// bounded: `doir.core.limits.maxNesting`, maximum type nesting depth
private bool dependsOnPointerWidth(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, size_t depth) {
	if (depth > doir.core.limits.maxNesting || typeEntity == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	immutable target = doir.core.types.through(*store, typeEntity);
	if (const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, target)) {
		if (pointer.kind == doir.core.components.types.PointerKind.pointer || pointer.kind == doir.core.components.types.PointerKind.functionPointer) return true;
		return dependsOnPointerWidth(evaluation, pointer.pointee, depth + 1);
	}
	if (evaluation.strings !is null) {
		if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, target)) {
			const spelled = doir.core.strings.text(*evaluation.strings, named.value);
			if (spelled == "pointer_sized" || spelled == "pointer_difference" || spelled == "byte_pointer")
				return true;
		}
	}
	if (doir.core.types.shapeOf(*store, target) == doir.core.types.Shape.aggregate) {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
		scope(exit) fp.dynarray.free(fields);
		if (doir.core.types.fieldsOf(evaluation, target, fields))
			foreach (field; fp.dynarray.slice(fields))
				if (const fieldType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, field))
					if (dependsOnPointerWidth(evaluation, fieldType.type, depth + 1)) return true;
	}
	return false;
}

private doir.core.host.HookResult projectTypeDefinitionField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, doir.core.positions.Position at, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, target);
	const layout = doir.core.types.layoutOf(evaluation, target, at);
	if (def is null || layout.isNull) return doir.core.host.HookResult.pending;
	ulong word = 0;
	if (fieldName == "size_bits" || fieldName == "alignment_bits" || fieldName == "stride_bits") {
		if (dependsOnPointerWidth(evaluation, target, 0))
			doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		if (fieldName == "size_bits") word = layout.get.size;
		else if (fieldName == "alignment_bits") word = layout.get.alignment;
		else word = doir.core.types.stride(layout.get);
	} else if (fieldName == "unique_discriminator") {
		word = def.unique;
	} else {
		return doir.core.host.HookResult.pending;
	}
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], word, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectPointerInfoField(ref const ecrs.context.Context store, ecrs.registry.EntityId target, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	const info = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(store, target);
	if (info is null) return doir.core.host.HookResult.pending;
	if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) info.kind, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "pointee") outValue = doir.core.components.semantics.Comptime([info.pointee], 0, doir.core.components.semantics.ComptimeKind.entity);
	else if (fieldName == "element_count") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], info.elementCount, doir.core.components.semantics.ComptimeKind.integer);
	else return doir.core.host.HookResult.pending;
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectCoreTypeField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, doir.core.positions.Position at, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.typeDefinition) return projectTypeDefinitionField(evaluation, site, target, at, fieldName, outValue);
	if (coreId == Core.pointerInformation) return projectPointerInfoField(*store, target, fieldName, outValue);
	if (coreId == Core.callInformation) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, target);
		if (call is null) return doir.core.host.HookResult.pending;
		if (fieldName == "callee") outValue = doir.core.components.semantics.Comptime([doir.core.types.through(*store, call.callee)], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "argument_count") {
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, target);
			outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], inputs is null ? 0UL : fp.dynarray.size(inputs.related), doir.core.components.semantics.ComptimeKind.integer);
		} else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.functionSignature) {
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, target);
		if (inputs is null) return doir.core.host.HookResult.pending;
		if (fieldName == "parameter_count") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(inputs.related), doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "return_type") {
			const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, target);
			outValue = doir.core.components.semantics.Comptime([returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type)], 0, doir.core.components.semantics.ComptimeKind.entity);
		} else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.comptimeValue)
		return projectComptimeValueField(evaluation, target, targetIndex, fieldName, outValue);
	if (coreId == Core.fieldLayout && fieldName == "offset_bits") {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, target);
		if (parent !is null && dependsOnPointerWidth(evaluation, parent.parent, 0))
			doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		if (const layout = doir.core.components.lowering.findPerTarget!(doir.core.components.types.FieldLayout)(*store, target, targetIndex)) {
			outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], layout.offsetBits, doir.core.components.semantics.ComptimeKind.integer);
			return doir.core.host.HookResult.done;
		}
		const offset = parent is null ? typeof(doir.core.types.fieldOffsetOf(evaluation, target, target, at)).init : doir.core.types.fieldOffsetOf(evaluation, parent.parent, target, at);
		if (offset.isNull) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], offset.get, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectComptimeValueField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, uint targetIndex, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	doir.core.components.semantics.Comptime value;
	if (const folded = findComptimeForTarget(*store, target, targetIndex)) {
		value = *folded;
	} else if (const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, target)) {
		value = comptimeFromLiteral(evaluation, target, *literal);
	} else {
		return doir.core.host.HookResult.pending;
	}
	if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], comptimeKindCode(value.kind), doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "bits") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value.bits, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "entity_reference") outValue = doir.core.components.semantics.Comptime([value.entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	else if (fieldName == "bytes_value") {
		if (doir.core.components.semantics.isInternedBytesKind(value.kind))
			outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value.bits, doir.core.components.semantics.ComptimeKind.bytes);
		else
			return projectInternedBytes(evaluation, null, outValue);
	} else return doir.core.host.HookResult.pending;
	return doir.core.host.HookResult.done;
}

private doir.core.components.semantics.Comptime comptimeFromLiteral(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, doir.core.components.ast.ConstantVal literal) {
	alias Lit = doir.core.components.ast.ConstantVal.Kind;
	alias Kind = doir.core.components.semantics.ComptimeKind;
	ecrs.registry.EntityId targetType = ecrs.registry.invalidEntity;
	if (const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, target))
		targetType = doir.core.types.through(*evaluation.store, typeOf.type);
	final switch (literal.kind) {
		case Lit.integer, Lit.negativeInteger:
			const def = targetType == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, targetType);
			if (def !is null && def.size == 128 && evaluation.strings !is null) {
				immutable high = literal.kind == Lit.negativeInteger ? ulong.max : 0UL;
				immutable encoded = doir.core.wide_numbers.u128ToBytes(doir.core.wide_numbers.U128(literal.integerValue, high));
				ulong idBits;
				idBits = 0;
				if (doir.core.wide_numbers.internWideBytes(*evaluation.strings, encoded, idBits))
					return doir.core.components.semantics.Comptime([targetType], idBits, Kind.wideInteger);
			}
			return doir.core.components.semantics.Comptime([targetType], literal.integerValue, Kind.integer);
		case Lit.wideInteger, Lit.wideNegativeInteger:
			return doir.core.components.semantics.Comptime([targetType], literal.bytesValue.value, Kind.wideInteger);
		case Lit.float_:
			union FloatBits {
				double value;
				ulong raw;
			}
			FloatBits bits = FloatBits(literal.floatValue);
			if (targetType != ecrs.registry.invalidEntity && evaluation.strings !is null
				&& (doir.core.types.flagsAt(evaluation, targetType, doir.core.positions.end) & doir.core.components.ast.Flags.ExtendedFloat) != 0) {
				doir.core.wide_numbers.F80 extended;
				if (literal.rawText != doir.core.strings.unnamed)
					extended = doir.core.wide_numbers.parseF80(doir.core.strings.text(*evaluation.strings, literal.rawText));
				else
					extended = doir.core.wide_numbers.f64ToF80(bits.raw);
				immutable encoded = doir.core.wide_numbers.f80ToBytes(extended);
				ulong idBits;
				idBits = 0;
				if (doir.core.wide_numbers.internWideBytes(*evaluation.strings, encoded, idBits))
					return doir.core.components.semantics.Comptime([targetType], idBits, Kind.wideFloat);
			}
			return doir.core.components.semantics.Comptime([targetType], bits.raw, Kind.float_);
		case Lit.bytes:
			return doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], literal.bytesValue.value, Kind.bytes);
	}
}

private ulong effectKindCode(doir.core.components.lowering.EffectKind kind) {
	alias Kind = doir.core.components.lowering.EffectKind;
	final switch (kind) {
		case Kind.pure_, Kind.memoryRead, Kind.memoryWrite: return 0;
		case Kind.volatileIo: return 1;
		case Kind.atomic: return 2;
		case Kind.osEffect, Kind.call: return 3;
		case Kind.bridgeBarrier: return 4;
	}
}

private ulong comptimeKindCode(doir.core.components.semantics.ComptimeKind kind) {
	alias Kind = doir.core.components.semantics.ComptimeKind;
	final switch (kind) {
		case Kind.integer, Kind.wideInteger, Kind.none: return 0;
		case Kind.float_, Kind.wideFloat: return 1;
		case Kind.bytes, Kind.vector: return 2;
		case Kind.entity, Kind.staticPointer, Kind.pointer: return 3;
		case Kind.coreAttribute: return 4;
	}
}

private doir.core.host.HookResult projectCoreLoweringField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, bool effective, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.loweredFrom) {
		const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, target);
		if (prov is null) return doir.core.host.HookResult.pending;
		if (fieldName == "source") outValue = doir.core.components.semantics.Comptime([prov.source], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "role") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) prov.role, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.effectEdge) {
		const edge = ecrs.context.findComponent!(doir.core.components.lowering.EffectEdge)(*store, target);
		if (edge is null) return doir.core.host.HookResult.pending;
		if (fieldName == "previous") outValue = doir.core.components.semantics.Comptime([edge.previous], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], effectKindCode(edge.kind), doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.extraSuccessor && fieldName == "count") {
		const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, target);
		if (extra is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(extra.related), doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.physicalRegister) {
		const reg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, target, targetIndex);
		if (reg is null) return doir.core.host.HookResult.pending;
		if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) reg.kind, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "register_index") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], reg.kind == doir.core.components.lowering.PhysicalReg.Kind.register ? reg.value : 0UL, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "frame_offset") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], reg.kind == doir.core.components.lowering.PhysicalReg.Kind.spill ? cast(ulong) cast(long) cast(int) reg.value : 0UL, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.codeSpan) {
		const span = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.CodeSpan)(*store, target, targetIndex);
		if (span is null) return doir.core.host.HookResult.pending;
		if (fieldName == "section") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], span.section, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "start_offset") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], span.startOffset, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "end_offset") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], span.endOffset, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.frameLayout || coreId == Core.stackOffset)
		return projectRegallocCoreField(*store, target, coreId, targetIndex, fieldName, outValue);
	if (coreId >= Core.syntaxNode && coreId <= Core.syntaxDiagnostic)
		return projectSyntaxCoreField(evaluation, target, coreId, fieldName, outValue);
	if (coreId >= Core.aliasScope && coreId <= Core.unwindLsda)
		return projectSemanticCoreField(evaluation, target, coreId, targetIndex, fieldName, outValue);
	return projectCoreMetadataField(evaluation, target, coreId, effective, fieldName, outValue);
}

private doir.core.host.HookResult projectRegallocCoreField(ref const ecrs.context.Context store, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.frameLayout) {
		const layout = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(store, target, targetIndex);
		if (layout is null) return doir.core.host.HookResult.pending;
		if (fieldName == "frame_size") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], layout.frameSize, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "frame_alignment") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], layout.frameAlignment, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "callee_saved_count") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], layout.calleeSavedCount, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "callee_saved_mask") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], layout.calleeSavedMask, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	const stack = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.StackOffset)(store, target, targetIndex);
	if (stack is null || fieldName != "offset") return doir.core.host.HookResult.pending;
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) stack.offset, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectSyntaxCoreField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.syntaxNode) {
		const node = ecrs.context.findComponent!(doir.core.components.types.SyntaxNode)(*store, target);
		if (node is null) return doir.core.host.HookResult.pending;
		if (fieldName == "start_byte") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.startByte, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "byte_length") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.byteLength, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "first_token") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.firstToken, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "token_count") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.tokenCount, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "rule_id") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.ruleId, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "token_kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.tokenKind, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) node.kind, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "flags") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], node.flags, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.syntaxChildren && fieldName == "count") {
		const children = ecrs.context.findComponent!(doir.core.components.types.SyntaxChildren)(*store, target);
		if (children is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(children.related), doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.syntaxParent && fieldName == "parent") {
		const parent = ecrs.context.findComponent!(doir.core.components.types.SyntaxParent)(*store, target);
		if (parent is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([parent.parent], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.syntaxTokens && fieldName == "count") {
		const tokens = ecrs.context.findComponent!(doir.core.components.types.SyntaxTokens)(*store, target);
		if (tokens is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(tokens.tokens), doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.syntaxDiagnostic) return projectSyntaxDiagnosticField(evaluation, target, fieldName, outValue);
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectSyntaxDiagnosticField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	const diagnostic = ecrs.context.findComponent!(doir.core.components.types.SyntaxDiagnostic)(*evaluation.store, target);
	if (diagnostic is null) return doir.core.host.HookResult.pending;
	if (fieldName == "start_byte") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], diagnostic.startByte, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "end_byte") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], diagnostic.endByte, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "code") return projectStringIdField(evaluation, diagnostic.code, outValue);
	else if (fieldName == "message") return projectStringIdField(evaluation, diagnostic.message, outValue);
	else if (fieldName == "expected") return projectStringIdField(evaluation, diagnostic.expected, outValue);
	else if (fieldName == "failure_label") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], diagnostic.failureLabel, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "severity") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], diagnostic.severity, doir.core.components.semantics.ComptimeKind.integer);
	else if (fieldName == "target_node") outValue = doir.core.components.semantics.Comptime([diagnostic.targetNode], 0, doir.core.components.semantics.ComptimeKind.entity);
	else return doir.core.host.HookResult.pending;
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectSemanticCoreField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.aliasScope) {
		const item = ecrs.context.findComponent!(doir.core.components.types.AliasScope)(*store, target);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "domain") outValue = doir.core.components.semantics.Comptime([item.domain], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "scope_id") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.scopeId, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.noAlias && fieldName == "scope_entity") {
		const item = ecrs.context.findComponent!(doir.core.components.types.NoAlias)(*store, target);
		if (item is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([item.scopeEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.tbaaType) {
		const item = ecrs.context.findComponent!(doir.core.components.types.TbaaType)(*store, target);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "parent_type") outValue = doir.core.components.semantics.Comptime([item.parentType], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "tag") return projectStringIdField(evaluation, item.tag, outValue);
		else if (fieldName == "offset_bytes") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.offsetBytes, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "is_const") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.isConst, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.pointerProvenance) {
		const item = ecrs.context.findComponent!(doir.core.components.types.PointerProvenance)(*store, target);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "origin") outValue = doir.core.components.semantics.Comptime([item.origin], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) item.kind, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	return projectRuntimeCoreField(*store, target, coreId, targetIndex, fieldName, outValue);
}

private doir.core.host.HookResult projectRuntimeCoreField(ref const ecrs.context.Context store, ecrs.registry.EntityId target, ulong coreId, uint targetIndex, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.gcRoot) {
		const item = ecrs.context.findComponent!(doir.core.components.types.GcRoot)(store, target);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "metadata") outValue = doir.core.components.semantics.Comptime([item.metadata], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "kind") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) item.kind, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.gcSafepoint) {
		const item = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.GcSafepoint)(store, target, targetIndex);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "statepoint") outValue = doir.core.components.semantics.Comptime([item.statepoint], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "safepoint_id") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.safepointId, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "code_offset") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.codeOffset, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.unwindLsda) {
		const item = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.UnwindLsda)(store, target, targetIndex);
		if (item is null) return doir.core.host.HookResult.pending;
		if (fieldName == "landing_pad") outValue = doir.core.components.semantics.Comptime([item.landingPad], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "action_type") outValue = doir.core.components.semantics.Comptime([item.actionType], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "type_index") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.typeIndex, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "is_cleanup") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.isCleanup, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectStringIdField(ref doir.core.evaluation.Evaluation evaluation, doir.core.strings.StringId raw, ref doir.core.components.semantics.Comptime outValue) {
	doir.core.strings.StringId resolved = raw;
	if (resolved == doir.core.strings.unnamed) {
		if (evaluation.strings is null) return doir.core.host.HookResult.pending;
		resolved = doir.core.strings.intern(*evaluation.strings, "");
		if (resolved == doir.core.strings.refused) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	}
	outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], resolved.value, doir.core.components.semantics.ComptimeKind.bytes);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult projectCoreMetadataField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ulong coreId, bool effective, const(char)[] fieldName, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	alias Core = doir.core.components.types.CoreAttributeId;
	if (coreId == Core.blockPasses && fieldName == "pass_names") {
		const passes = ecrs.context.findComponent!(doir.core.components.types.BlockPasses)(*store, target);
		if (passes is null) return doir.core.host.HookResult.pending;
		return projectStringIdField(evaluation, passes.passNames, outValue);
	}
	if (coreId == Core.linkerMetadata) {
		doir.core.components.types.LinkerMetadata meta;
		if (effective) {
			immutable merged = effectiveLinkerMetadataOf(*store, target);
			if (merged.isNull) return doir.core.host.HookResult.pending;
			meta = merged.get;
		} else {
			const direct = ecrs.context.findComponent!(doir.core.components.types.LinkerMetadata)(*store, staticMetadataTarget(*store, target));
			if (direct is null) return doir.core.host.HookResult.pending;
			meta = *direct;
		}
		if (fieldName == "binding") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) meta.binding, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "visibility") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) meta.visibility, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "section_group") return projectStringIdField(evaluation, meta.sectionGroup, outValue);
		else if (fieldName == "symbol_version") return projectStringIdField(evaluation, meta.symbolVersion, outValue);
		else if (fieldName == "section_name") return projectStringIdField(evaluation, meta.sectionName, outValue);
		else if (fieldName == "alias_target") return projectStringIdField(evaluation, meta.aliasTarget, outValue);
		else if (fieldName == "initialization_priority") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) cast(long) meta.initializationPriority, doir.core.components.semantics.ComptimeKind.integer);
		else if (fieldName == "is_used") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) meta.isUsed, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.exceptionPersonality && fieldName == "personality_function") {
		const personality = ecrs.context.findComponent!(doir.core.components.types.ExceptionPersonality)(*store, target);
		if (personality is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([personality.personalityFunction], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.abi && fieldName == "abi_namespace") {
		const ov = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(*store, target);
		if (ov is null) return doir.core.host.HookResult.pending;
		outValue = doir.core.components.semantics.Comptime([ov.abiNamespace], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (coreId == Core.mangler) {
		const ov = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(*store, staticMetadataTarget(*store, target));
		if (ov is null) return doir.core.host.HookResult.pending;
		if (fieldName == "mangler_entity") outValue = doir.core.components.semantics.Comptime([ov.mangler], 0, doir.core.components.semantics.ComptimeKind.entity);
		else if (fieldName == "mode") outValue = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) ov.mode, doir.core.components.semantics.ComptimeKind.integer);
		else return doir.core.host.HookResult.pending;
		return doir.core.host.HookResult.done;
	}
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult projectAggregateEntityField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId valueEntity, ecrs.registry.EntityId field, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	const agg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, valueEntity);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, valueEntity);
	if (agg is null || declared is null) {
		if (ecrs.context.hasComponent!(doir.core.components.types.SourceLocationValue)(*store, valueEntity)) {
			const fieldNameComp = evaluation.strings is null ? null : ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, field);
			if (fieldNameComp is null) return doir.core.host.HookResult.pending;
			return projectLocationField(evaluation, valueEntity, doir.core.strings.text(*evaluation.strings, fieldNameComp.value), outValue);
		}
		return doir.core.host.HookResult.pending;
	}
	immutable aggType = doir.core.types.demandThrough(evaluation, declared.type);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, aggType, fields)) return doir.core.host.HookResult.failed;
	foreach (index, candidate; fp.dynarray.slice(fields)) {
		if (candidate != field) continue;
		if (index >= fp.dynarray.size(agg.items)) return doir.core.host.HookResult.pending;
		outValue = agg.items[index];
		return doir.core.host.HookResult.done;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "AT-Core: field does not belong to this comptime aggregate", "pass a field declared on the aggregate's type");
	return doir.core.host.HookResult.failed;
}

private doir.core.host.HookResult cloneAggregateWithItem(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceEntity, ulong itemIndex, doir.core.components.semantics.Comptime replacement, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	const sourceAgg = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, sourceEntity);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, sourceEntity);
	if (sourceAgg is null || declared is null) return doir.core.host.HookResult.pending;
	immutable itemCount = fp.dynarray.size(sourceAgg.items);
	if (itemIndex >= itemCount) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Construct: aggregate update index is out of bounds", "pass a valid field or element index for this aggregate");
		return doir.core.host.HookResult.failed;
	}
	immutable aggType = doir.core.types.demandThrough(evaluation, declared.type);
	doir.core.components.semantics.ComptimeAggregate updated;
	bool ownsUpdated = true;
	scope(exit) if (ownsUpdated) updated.finalize();
	foreach (i; 0 .. itemCount) {
		immutable nextItem = i == itemIndex ? replacement : sourceAgg.items[i];
		if (!fp.dynarray.pushBack(updated.items, nextItem)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	}
	immutable holder = doir.core.evaluation.createEntity(evaluation, site);
	if (holder == ecrs.registry.invalidEntity
		|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, holder, doir.core.components.ast.TypeOf([aggType]))
		|| !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, holder, doir.core.components.semantics.MadeFor([site]))
		|| !ecrs.context.setComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, holder, updated)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	ownsUpdated = false;
	if (!doir.core.evaluation.wrote!(doir.core.components.semantics.ComptimeAggregate)(evaluation, holder)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	outValue = doir.core.components.semantics.Comptime([holder], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult updateAggregateEntityField(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId valueEntity, ecrs.registry.EntityId fieldEntity, doir.core.components.semantics.Comptime replacement, ref doir.core.components.semantics.Comptime outValue) {
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, valueEntity);
	if (declared is null || !ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, valueEntity))
		return doir.core.host.HookResult.pending;
	immutable field = doir.core.types.demandThrough(evaluation, fieldEntity);
	immutable aggType = doir.core.types.demandThrough(evaluation, declared.type);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, aggType, fields)) return doir.core.host.HookResult.failed;
	foreach (index, candidate; fp.dynarray.slice(fields))
		if (candidate == field)
			return cloneAggregateWithItem(evaluation, site, valueEntity, index, replacement, outValue);
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Construct: field does not belong to this comptime aggregate", "pass a field declared on the aggregate's type");
	return doir.core.host.HookResult.failed;
}


// --- tests -------------------------------------------------------------------

@system unittest { // zero-allocation core attribute reads, field projection, and flat-slice queries (AT-Core, AT-Query)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable scopeBlock = ecrs.context.addEntity(store);
	immutable target = ecrs.context.addEntity(store);
	immutable pointee = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Block)(store, scopeBlock);
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, target).parent = scopeBlock;
	*ecrs.context.addComponent!(doir.core.components.types.PointerInformation)(store, target) = doir.core.components.types.PointerInformation([pointee], 4, doir.core.components.types.PointerKind.vector);
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(store, target, 0, doir.core.components.lowering.PhysicalReg(7, doir.core.components.lowering.PhysicalReg.Kind.register)), "sets target 0 register");
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(store, target, 1, doir.core.components.lowering.PhysicalReg(16, doir.core.components.lowering.PhysicalReg.Kind.spill)), "sets target 1 spill");

	immutable kindField = ecrs.context.addEntity(store);
	immutable countField = ecrs.context.addEntity(store);
	immutable pointeeField = ecrs.context.addEntity(store);
	immutable regIndexField = ecrs.context.addEntity(store);
	immutable frameOffsetField = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, kindField).value = doir.core.strings.intern(strings, "kind");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, countField).value = doir.core.strings.intern(strings, "element_count");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, pointeeField).value = doir.core.strings.intern(strings, "pointee");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, regIndexField).value = doir.core.strings.intern(strings, "register_index");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, frameOffsetField).value = doir.core.strings.intern(strings, "frame_offset");

	// Zero-allocation queries and field projection under a 0-allocation budget.
	auto previous = fp.testing.limitAllocations(0);
	scope(exit) fp.testing.restoreAllocator(previous);

	assert(queryCount(evaluation, ecrs.registry.invalidEntity, scopeBlock, doir.core.components.types.CoreAttributeId.pointerInformation) == 1, "queryCount finds vector in scope");
	assert(queryAt(evaluation, ecrs.registry.invalidEntity, scopeBlock, doir.core.components.types.CoreAttributeId.pointerInformation, 0) == target, "queryAt returns target");

	immutable doir.core.components.semantics.Comptime[2] getArgs = [
		doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.components.types.CoreAttributeId.pointerInformation, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime handle;
	assert(compilerAttributesGetHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, getArgs.ptr, 2, &handle) == doir.core.host.HookResult.done, "gets core attribute handle with zero allocations");
	assert(handle.kind == doir.core.components.semantics.ComptimeKind.coreAttribute, "handle uses coreAttribute virtual kind");

	doir.core.components.semantics.Comptime projected;
	assert(projectField(evaluation, ecrs.registry.invalidEntity, handle, kindField, projected) == doir.core.host.HookResult.done, "projects kind");
	assert(projected.bits == cast(ulong) doir.core.components.types.PointerKind.vector, "kind matches vector");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, handle, countField, projected) == doir.core.host.HookResult.done, "projects element_count");
	assert(projected.bits == 4, "element_count matches 4");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, handle, pointeeField, projected) == doir.core.host.HookResult.done, "projects pointee");
	assert(projected.entity == pointee, "pointee matches");

	// Target-keyed projection respects `activeTarget`.
	evaluation.activeTarget = 1;
	immutable doir.core.components.semantics.Comptime[2] regArgs = [
		doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.components.types.CoreAttributeId.physicalRegister, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime regHandle;
	assert(compilerAttributesGetHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, regArgs.ptr, 2, &regHandle) == doir.core.host.HookResult.done, "gets target 1 physical register handle");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, regHandle, frameOffsetField, projected) == doir.core.host.HookResult.done, "projects target 1 spill offset");
	assert(projected.bits == 16, "target 1 spill offset is 16");
}

@system unittest { // Level-0 schemas 22..35 support mark, set, has, get, query, and field projection across targets (AT-Core)
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable fnEntity = ecrs.context.addEntity(store);
	immutable nodeEntity = ecrs.context.addEntity(store);
	immutable ptrEntity = ecrs.context.addEntity(store);
	immutable domainEntity = ecrs.context.addEntity(store);
	immutable padEntity = ecrs.context.addEntity(store);

	// Target-keyed FrameLayout (22), StackOffset (23), GcSafepoint (34), UnwindLsda (35).
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.FrameLayout)(store, fnEntity, 0, doir.core.components.lowering.FrameLayout(48, 16, 0x18, 2)), "sets frame layout");
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.StackOffset)(store, ptrEntity, 0, doir.core.components.lowering.StackOffset(-16)), "sets stack offset");
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.GcSafepoint)(store, fnEntity, 0, doir.core.components.lowering.GcSafepoint([ptrEntity], 9, 32)), "sets safepoint");
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.UnwindLsda)(store, fnEntity, 0, doir.core.components.lowering.UnwindLsda([padEntity, domainEntity], 3, 1)), "sets unwind LSDA");
	*ecrs.context.addComponent!(doir.core.components.types.SyntaxNode)(store, nodeEntity) = doir.core.components.types.SyntaxNode(10, 4, 2, 1, 7, 5, doir.core.components.types.SyntaxNodeKind.token, 1);
	*ecrs.context.addComponent!(doir.core.components.types.AliasScope)(store, ptrEntity) = doir.core.components.types.AliasScope([domainEntity], 42);
	*ecrs.context.addComponent!(doir.core.components.types.TbaaType)(store, ptrEntity) = doir.core.components.types.TbaaType([domainEntity], doir.core.strings.intern(strings, "int"), 8, 1);

	// Mark NoAlias (30) via compiler.attributes.mark hook.
	immutable doir.core.components.semantics.Comptime[2] markArgs = [
		doir.core.components.semantics.Comptime([ptrEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.components.types.CoreAttributeId.noAlias, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime markOut;
	assert(compilerAttributesMarkHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, markArgs.ptr, 2, &markOut) == doir.core.host.HookResult.done, "marks NoAlias");
	assert(hasCoreAttribute(evaluation, ptrEntity, doir.core.components.types.CoreAttributeId.noAlias, doir.core.positions.end), "NoAlias is present after mark");
	assert(hasCoreAttribute(evaluation, fnEntity, doir.core.components.types.CoreAttributeId.frameLayout, doir.core.positions.end), "FrameLayout is present on target 0");
	assert(queryCount(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.components.types.CoreAttributeId.syntaxNode) == 1, "queries SyntaxNode");
	assert(queryAt(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.components.types.CoreAttributeId.aliasScope, 0) == ptrEntity, "queries AliasScope");

	immutable frameSizeField = ecrs.context.addEntity(store);
	immutable startByteField = ecrs.context.addEntity(store);
	immutable landingPadField = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, frameSizeField).value = doir.core.strings.intern(strings, "frame_size");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, startByteField).value = doir.core.strings.intern(strings, "start_byte");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, landingPadField).value = doir.core.strings.intern(strings, "landing_pad");

	doir.core.components.semantics.Comptime projected;
	immutable frameHandle = doir.core.components.semantics.Comptime([fnEntity], doir.core.components.types.CoreAttributeId.frameLayout, doir.core.components.semantics.ComptimeKind.coreAttribute);
	assert(projectField(evaluation, ecrs.registry.invalidEntity, frameHandle, frameSizeField, projected) == doir.core.host.HookResult.done, "projects frame_size");
	assert(projected.bits == 48, "frame_size matches 48");
	immutable syntaxHandle = doir.core.components.semantics.Comptime([nodeEntity], doir.core.components.types.CoreAttributeId.syntaxNode, doir.core.components.semantics.ComptimeKind.coreAttribute);
	assert(projectField(evaluation, ecrs.registry.invalidEntity, syntaxHandle, startByteField, projected) == doir.core.host.HookResult.done, "projects syntax start_byte");
	assert(projected.bits == 10, "syntax start_byte matches 10");
	immutable lsdaHandle = doir.core.components.semantics.Comptime([fnEntity], doir.core.components.types.CoreAttributeId.unwindLsda, doir.core.components.semantics.ComptimeKind.coreAttribute);
	assert(projectField(evaluation, ecrs.registry.invalidEntity, lsdaHandle, landingPadField, projected) == doir.core.host.HookResult.done, "projects unwind landing_pad");
	assert(projected.entity == padEntity, "unwind landing_pad matches padEntity");
}

@system unittest { // AT-Inherit, ABI-Override, SYM-Mangle: lexical Parent inheritance, field-merged LinkerMetadata, override sentinels, and opt-in user attributes
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable outerNs = ecrs.context.addEntity(store);
	immutable innerNs = ecrs.context.addEntity(store);
	immutable funcEntity = ecrs.context.addEntity(store);
	immutable winAbi = ecrs.context.addEntity(store);
	immutable manglerHook = ecrs.context.addEntity(store);
	immutable personalityFn = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Block)(store, outerNs);
	ecrs.context.addComponent!(doir.core.components.ast.Block)(store, innerNs);
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, innerNs).parent = outerNs;
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, funcEntity).parent = innerNs;

	// User attribute opt-in inheritance via compiler.attributes.set_inheritable (`AT-Inherit`).
	immutable userAttrType = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, userAttrType) = doir.core.components.ast.TypeDefinition(0, 8);
	ecrs.context.addComponent!(doir.core.components.ast.Block)(store, userAttrType);
	immutable doir.core.components.semantics.Comptime[1] idArgs = [
		doir.core.components.semantics.Comptime([userAttrType], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	doir.core.components.semantics.Comptime attrIdVal;
	assert(compilerAttributesIdOfTypeHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, idArgs.ptr, 1, &attrIdVal) == doir.core.host.HookResult.done, "assigns user attribute id");
	immutable doir.core.components.semantics.Comptime[2] markOuterArgs = [
		doir.core.components.semantics.Comptime([outerNs], 0, doir.core.components.semantics.ComptimeKind.entity),
		attrIdVal,
	];
	doir.core.components.semantics.Comptime hookOut;
	assert(compilerAttributesMarkHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, markOuterArgs.ptr, 2, &hookOut) == doir.core.host.HookResult.done, "marks outerNs with user attribute");

	immutable doir.core.components.semantics.Comptime[2] queryFuncUser = [
		doir.core.components.semantics.Comptime([funcEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
		attrIdVal,
	];
	assert(compilerAttributesHasEffectiveHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, queryFuncUser.ptr, 2, &hookOut) == doir.core.host.HookResult.done, "has_effective runs before set_inheritable");
	assert(hookOut.bits == 0, "user attribute does not inherit before set_inheritable");
	assert(compilerAttributesSetInheritableHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, idArgs.ptr, 1, &hookOut) == doir.core.host.HookResult.done, "marks user attribute inheritable");
	assert(compilerAttributesHasHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, queryFuncUser.ptr, 2, &hookOut) == doir.core.host.HookResult.done, "direct has still runs");
	assert(hookOut.bits == 0, "direct has stays strictly local");
	assert(compilerAttributesHasEffectiveHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, queryFuncUser.ptr, 2, &hookOut) == doir.core.host.HookResult.done, "has_effective runs after set_inheritable");
	assert(hookOut.bits == 1, "inheritable user attribute propagates to nested funcEntity");

	// Core AbiOverride (36), ManglerOverride (37), ExceptionPersonality (20), BlockPasses (18).
	*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, outerNs) = doir.core.components.types.AbiOverride([winAbi]);
	*ecrs.context.addComponent!(doir.core.components.types.ManglerOverride)(store, outerNs) = doir.core.components.types.ManglerOverride([manglerHook], doir.core.components.types.ManglerMode.hook);
	*ecrs.context.addComponent!(doir.core.components.types.ExceptionPersonality)(store, outerNs) = doir.core.components.types.ExceptionPersonality([personalityFn]);
	*ecrs.context.addComponent!(doir.core.components.types.BlockPasses)(store, outerNs) = doir.core.components.types.BlockPasses(doir.core.strings.intern(strings, "constant_fold"));
	assert(effectiveAbiOf(store, funcEntity) == winAbi, "funcEntity inherits outerNs ABI");
	assert(!effectiveManglerOf(store, funcEntity).isNull, "funcEntity inherits outerNs mangler");
	assert(effectiveManglerOf(store, funcEntity).get.mangler == manglerHook, "inherited mangler points to manglerHook");
	assert(effectiveExceptionPersonalityOf(store, funcEntity) == personalityFn, "funcEntity inherits personalityFn");
	assert(doir.core.strings.text(strings, effectiveBlockPassesOf(store, funcEntity).get.passNames) == "constant_fold", "funcEntity inherits block_passes");

	// Closer reset_abi (invalidEntity), set_unmangled (ManglerMode.unmangled), and empty block_passes block inheritance.
	*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, innerNs) = doir.core.components.types.AbiOverride([ecrs.registry.invalidEntity]);
	*ecrs.context.addComponent!(doir.core.components.types.ManglerOverride)(store, innerNs) = doir.core.components.types.ManglerOverride([ecrs.registry.invalidEntity], doir.core.components.types.ManglerMode.unmangled);
	*ecrs.context.addComponent!(doir.core.components.types.BlockPasses)(store, innerNs) = doir.core.components.types.BlockPasses(doir.core.strings.intern(strings, ""));
	assert(effectiveAbiOf(store, funcEntity) == ecrs.registry.invalidEntity, "inner reset_abi blocks outer ABI inheritance");
	assert(effectiveManglerOf(store, funcEntity).get.mode == doir.core.components.types.ManglerMode.unmangled, "inner set_unmangled blocks outer mangler inheritance");
	assert(doir.core.strings.text(strings, effectiveBlockPassesOf(store, funcEntity).get.passNames).length == 0, "inner empty block_passes clears outer schedule");

	// Field-merged LinkerMetadata (19) with strong/explicitDefault override sentinels and zero-allocation get_effective.
	doir.core.components.types.LinkerMetadata outerMeta;
	outerMeta.binding = doir.core.components.types.LinkerBinding.weak;
	outerMeta.visibility = doir.core.components.types.LinkerVisibility.hidden;
	outerMeta.sectionGroup = doir.core.strings.intern(strings, "grp_outer");
	outerMeta.symbolVersion = doir.core.strings.intern(strings, "VER_1");
	*ecrs.context.addComponent!(doir.core.components.types.LinkerMetadata)(store, outerNs) = outerMeta;

	doir.core.components.types.LinkerMetadata innerMeta;
	innerMeta.binding = doir.core.components.types.LinkerBinding.strong;
	innerMeta.visibility = doir.core.components.types.LinkerVisibility.explicitDefault;
	innerMeta.initializationPriority = 101;
	*ecrs.context.addComponent!(doir.core.components.types.LinkerMetadata)(store, innerNs) = innerMeta;

	immutable bindingField = ecrs.context.addEntity(store);
	immutable visibilityField = ecrs.context.addEntity(store);
	immutable groupField = ecrs.context.addEntity(store);
	immutable versionField = ecrs.context.addEntity(store);
	immutable prioField = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, bindingField).value = doir.core.strings.intern(strings, "binding");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, visibilityField).value = doir.core.strings.intern(strings, "visibility");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, groupField).value = doir.core.strings.intern(strings, "section_group");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, versionField).value = doir.core.strings.intern(strings, "symbol_version");
	ecrs.context.addComponent!(doir.core.components.ast.Name)(store, prioField).value = doir.core.strings.intern(strings, "initialization_priority");

	// Warm entity state table for already-evaluated declaration/field entities before testing zero-allocation reads.
	cast(void) doir.core.types.demandThrough(evaluation, innerNs);
	cast(void) doir.core.types.demandThrough(evaluation, funcEntity);
	cast(void) doir.core.types.demandThrough(evaluation, bindingField);
	cast(void) doir.core.types.demandThrough(evaluation, visibilityField);
	cast(void) doir.core.types.demandThrough(evaluation, groupField);
	cast(void) doir.core.types.demandThrough(evaluation, versionField);
	cast(void) doir.core.types.demandThrough(evaluation, prioField);
	assert(!evaluation.refused, "state warmup succeeds");

	// Verify zero-allocation get_effective + field projection under 0-allocation budget.
	auto previous = fp.testing.limitAllocations(0);
	scope(exit) fp.testing.restoreAllocator(previous);

	immutable doir.core.components.semantics.Comptime[2] localInnerArgs = [
		doir.core.components.semantics.Comptime([innerNs], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.components.types.CoreAttributeId.linkerMetadata, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime localHandle, effectiveHandle, projected;
	assert(compilerAttributesGetHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, localInnerArgs.ptr, 2, &localHandle) == doir.core.host.HookResult.done, "direct get on innerNs succeeds with zero allocations");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, localHandle, bindingField, projected) == doir.core.host.HookResult.done, "projects raw local binding");
	assert(projected.bits == cast(ulong) doir.core.components.types.LinkerBinding.strong, "direct get keeps raw strong sentinel");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, localHandle, visibilityField, projected) == doir.core.host.HookResult.done, "projects raw local visibility");
	assert(projected.bits == cast(ulong) doir.core.components.types.LinkerVisibility.explicitDefault, "direct get keeps raw explicitDefault sentinel");

	immutable doir.core.components.semantics.Comptime[2] effFuncArgs = [
		doir.core.components.semantics.Comptime([funcEntity], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], doir.core.components.types.CoreAttributeId.linkerMetadata, doir.core.components.semantics.ComptimeKind.integer),
	];
	assert(compilerAttributesGetEffectiveHook(&evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, effFuncArgs.ptr, 2, &effectiveHandle) == doir.core.host.HookResult.done, "get_effective succeeds with zero allocations");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, effectiveHandle, bindingField, projected) == doir.core.host.HookResult.done, "projects effective binding");
	assert(projected.bits == cast(ulong) doir.core.components.types.LinkerBinding.default_, "strong sentinel normalizes to default binding");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, effectiveHandle, visibilityField, projected) == doir.core.host.HookResult.done, "projects effective visibility");
	assert(projected.bits == cast(ulong) doir.core.components.types.LinkerVisibility.default_, "explicitDefault sentinel normalizes to default visibility");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, effectiveHandle, groupField, projected) == doir.core.host.HookResult.done, "projects inherited section_group");
	assert(doir.core.strings.text(strings, doir.core.strings.StringId(cast(uint) projected.bits)) == "grp_outer", "section_group merges from outerNs");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, effectiveHandle, versionField, projected) == doir.core.host.HookResult.done, "projects inherited symbol_version");
	assert(doir.core.strings.text(strings, doir.core.strings.StringId(cast(uint) projected.bits)) == "VER_1", "symbol_version merges from outerNs");
	assert(projectField(evaluation, ecrs.registry.invalidEntity, effectiveHandle, prioField, projected) == doir.core.host.HookResult.done, "projects inner initialization_priority");
	assert(projected.bits == 101, "initialization_priority merges from innerNs");
}
