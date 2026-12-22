/// Types (Part II §5): their layout in bits (`S-Field`), structural identity (`S-Struct`), the memo that makes a former called twice with the same arguments give one entity (`TF-Memo`), and fresh discriminators (`M-Distinct`).
///
/// A type's shape is what its components say: a function type has `FunctionInputs` (`TF-FnType`), a pointer or array a `Pointer`, an aggregate a `Block` of fields, and a base type only its `TypeDefinition`, which the bootstrap writes (`H-Boot`).
/// Layout is computed from the flags whenever it is read; a type whose layout needs its own is a `Q-Cycle`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable u8 = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u8) = doir.core.components.ast.TypeDefinition(8, 8);
/// assert(layoutOf(evaluation, u8).get.size == 8);
/// assert(equivalent(evaluation, u8, u8));
/// ---
module doir.core.types;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.logs;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.semantics;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import std.typecons;

version(unittest) static import fp.string;
version(unittest) static import fp.testing;

@nogc nothrow:


// --- shapes and flags --------------------------------------------------------

private bool isDetachedLoweredRoot(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	return ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)
		&& ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Parent)(store, entity);
}

private bool isDetachedLoweredEntity(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (ecrs.context.hasComponent!(doir.core.components.lowering.LoweredFrom)(store, entity)) return true;
	if (isDetachedLoweredRoot(store, entity)) return true;
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, entity))
		return isDetachedLoweredRoot(store, parent.parent);
	return false;
}

/// Evaluates `e` if nothing has asked what it is yet, so what a reader needs of it, such as a base type's folded layout or a field's resolved type, is there (`R-Order`).
/// One already being evaluated is read as it stands, so a reader inside its own evaluation asks nothing twice.
/// A failure is reported by the evaluation; it returns nothing.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// demand(evaluation, entity);
/// assert(doir.core.evaluation.stateOf(evaluation, entity, doir.core.evaluation.Question.value) != doir.core.evaluation.State.unasked);
/// ---
void demand(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return;
	if (isDetachedLoweredEntity(*evaluation.store, entity)) return;
	if (doir.core.evaluation.stateOf(evaluation, entity, doir.core.evaluation.Question.value) != doir.core.evaluation.State.unasked) return;
	// A caller that memoizes each declaration's answer evaluates it, so the writes and reads are that answer's.
	if (evaluation.demand.ensureEvaluated !is null && evaluation.demand.ensureEvaluated(evaluation.demand.context, entity)) return;
	if (evaluation.demand.ensureEvaluated is null) cast(void) doir.core.semantics.evaluate(evaluation, entity, null); // a failure is reported there
}

/// What `t` stands for once every `Alias` on the chain is followed, bounded by `IL-Chain`.
///
/// Params:
///   store = The ECRS entity store.
///   typeEntity = The type entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(through(store, entity) == entity);
/// ---
ecrs.registry.EntityId through(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, typeEntity);
		if (alias_ is null) return typeEntity;
		typeEntity = alias_.target;
	}
	return typeEntity;
}

/// Evaluates `t` on demand and follows every `Alias` on the chain, bounded by `IL-Chain`.
///
/// Params:
///   evaluation = The evaluation state.
///   typeEntity = The type entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(demandThrough(evaluation, entity) == entity);
/// ---
ecrs.registry.EntityId demandThrough(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	auto store = evaluation.store;
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		if (typeEntity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		demand(evaluation, typeEntity);
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, typeEntity);
		if (alias_ is null) return typeEntity;
		typeEntity = alias_.target;
	}
	return typeEntity;
}

/// The shapes `S-Struct` compares.
enum Shape : ubyte {
	none, /// Not a type: no `TypeDefinition`.
	base, /// A base type, its layout written by the bootstrap.
	pointer, /// A pointer or an array (`M-Ctor`).
	aggregate, /// A struct or union of fields (`S-Field`).
	function_, /// A function type (`TF-FnType`).
}

/// The shape of `t`, which must already stand for itself rather than an alias.
///
/// Params:
///   store = The ECRS entity store.
///   typeEntity = The type entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(shapeOf(store, ecrs.context.addEntity(store)) == Shape.none);
/// ---
Shape shapeOf(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, typeEntity)) return Shape.none;
	// A call's arguments are `FunctionInputs` too, and a folded bootstrap call is a type with arguments.
	if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, typeEntity) && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, typeEntity)) return Shape.function_;
	if (ecrs.context.hasComponent!(doir.core.components.types.PointerInformation)(store, typeEntity)) return Shape.pointer;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, typeEntity)) return Shape.aggregate;
	return Shape.base;
}

/// Reports whether `entity` is a valueless pointer-typed declaration at root or namespace scope (`I-Extern` external global data symbol).
///
/// Params:
///   store = The ECRS entity store.
///   entity = The declaration entity id.
///
/// Returns: True when `entity` declares an external global data pointer outside types, parameters, and executable blocks.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(!isExternDataDeclaration(store, ecrs.context.addEntity(store)));
/// ---
bool isExternDataDeclaration(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	const rawFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
	if (rawFlags is null || (rawFlags.flags & doir.core.components.ast.Flags.Valueless) == 0) return false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(store, entity)
		|| ecrs.context.hasComponent!(doir.core.components.types.SectionPointer)(store, entity))
		return false;
	if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, entity)) {
		immutable enclosing = parent.parent;
		immutable parentShape = shapeOf(store, enclosing);
		if (parentShape == Shape.aggregate || parentShape == Shape.function_) return false;
		if (ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, enclosing) !is null) {
			const parentFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, enclosing);
			if (parentFlags is null || (parentFlags.flags & doir.core.components.ast.Flags.Namespace) == 0)
				return false;
		}
	}
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, entity);
	if (declared is null) return false;
	immutable resolvedType = through(store, declared.type);
	if (shapeOf(store, resolvedType) != Shape.pointer) return false;
	const info = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(store, resolvedType);
	return info !is null && info.kind == doir.core.components.types.PointerKind.pointer;
}

/// Reports whether `entity` is a valueless bodyless function prototype (`I-Extern`).
///
/// Params:
///   store = The ECRS entity store.
///   entity = The declaration entity id.
///
/// Returns: True when `entity` has a function type and no body block.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(!isExternFunctionPrototype(store, ecrs.context.addEntity(store)));
/// ---
bool isExternFunctionPrototype(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, entity)) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, entity);
	if (declared is null) return false;
	return shapeOf(store, through(store, declared.type)) == Shape.function_;
}

/// Reports whether `functionType` is a function type whose final parameter has type `pack` (`F-Pack`).
///
/// Params:
///   evaluation = Core evaluation holding the entity store.
///   functionType = Candidate function type entity id.
///
/// Returns: True when `functionType` ends with a `pack` parameter.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!hasTrailingPack(evaluation, ecrs.context.addEntity(store)));
/// ---
bool hasTrailingPack(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId functionType) {
	auto store = evaluation.store;
	immutable resolved = demandThrough(evaluation, functionType);
	if (shapeOf(*store, resolved) != Shape.function_) return false;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, resolved);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return false;
	immutable lastParam = inputs.related[fp.dynarray.size(inputs.related) - 1];
	demand(evaluation, lastParam);
	const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, lastParam);
	if (written is null) return false;
	immutable paramType = demandThrough(evaluation, written.type);
	const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, paramType);
	return def !is null && def.unique == doir.core.components.ast.ReservedUnique.pack;
}

/// Reports whether `functionType` is marked `Flags.RuntimeVariadic` and ends with a `pack` parameter (`F-Pack`).
///
/// Params:
///   evaluation = Core evaluation holding the entity store.
///   functionType = Candidate function type entity id.
///
/// Returns: True when `functionType` is a runtime C-ABI variadic function type.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!isRuntimeVariadicFunctionType(evaluation, ecrs.context.addEntity(store)));
/// ---
bool isRuntimeVariadicFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId functionType) {
	immutable resolved = demandThrough(evaluation, functionType);
	if ((flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) == 0)
		return false;
	return hasTrailingPack(evaluation, resolved);
}

/// Counts runtime fixed parameters preceding the trailing `pack` on a variadic function type (`F-Pack`).
///
/// Params:
///   evaluation = Core evaluation holding the entity store.
///   functionType = Variadic function type entity id.
///
/// Returns: Number of non-comptime, non-deduced fixed parameters before the final `pack`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(runtimeVariadicFixedCount(evaluation, ecrs.context.addEntity(store)) == 0);
/// ---
size_t runtimeVariadicFixedCount(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId functionType) {
	auto store = evaluation.store;
	immutable resolved = demandThrough(evaluation, functionType);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, resolved);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return 0;
	const parameters = fp.dynarray.slice(inputs.related);
	immutable count = parameters.length;
	immutable limit = hasTrailingPack(evaluation, resolved) ? count - 1 : count;
	size_t fixedCount = 0;
	foreach (parameter; parameters[0 .. limit]) {
		demand(evaluation, parameter);
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written is null) continue;
		immutable paramType = demandThrough(evaluation, written.type);
		const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, paramType);
		if (def !is null && (def.unique == doir.core.components.ast.ReservedUnique.deducedType
			|| def.unique == doir.core.components.ast.ReservedUnique.type
			|| def.unique == doir.core.components.ast.ReservedUnique.block
			|| def.unique == doir.core.components.ast.ReservedUnique.pack))
			continue;
		if (isComptimeParameter(evaluation, parameter, paramType))
			continue;
		++fixedCount;
	}
	return fixedCount;
}

/// Reports whether function parameter `parameter` (or its resolved `paramType`) requires compile-time specialization via `Flags.AlwaysComptime` (`C-Specialize`, `F-ComptimeParam`).
///
/// Params:
///   evaluation = Core evaluation holding the entity store.
///   parameter = Parameter declaration entity id, or `ecrs.registry.invalidEntity`.
///   paramType = Resolved parameter type entity id, or `ecrs.registry.invalidEntity`.
///
/// Returns: True when `Flags.AlwaysComptime` is set on `parameter` or `paramType`.
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable parameter = ecrs.context.addEntity(store);
/// assert(!isComptimeParameter(evaluation, parameter, ecrs.registry.invalidEntity));
/// assert(doir.core.builders.addFlags(store, parameter, doir.core.components.ast.Flags.AlwaysComptime));
/// assert(isComptimeParameter(evaluation, parameter, ecrs.registry.invalidEntity));
/// ---
bool isComptimeParameter(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameter, ecrs.registry.EntityId paramType) {
	if (parameter != ecrs.registry.invalidEntity
		&& (flagsAt(evaluation, parameter, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
		return true;
	return paramType != ecrs.registry.invalidEntity
		&& (flagsAt(evaluation, paramType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
}

/// The flags of `e` a read at `at` sees: those the parser wrote and every modifier applied before `at` (`M-Flag`, `C-Order`); `doir.core.positions.end` sees every one.
/// It cannot fail.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   at = The lexical position or byte offset.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.positions;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(flagsAt(evaluation, ecrs.context.addEntity(store), doir.core.positions.end) == 0);
/// ---
ulong flagsAt(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, doir.core.positions.Position at) {
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(*evaluation.store, entity))
		return frozen.flags;
	const parsed = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*evaluation.store, entity);
	ulong flags = parsed is null ? 0 : parsed.flags;
	if (evaluation.positions !is null) {
		doir.core.logs.fold!(doir.core.components.effects.FlagsLog, ulong)(*evaluation.store, *evaluation.positions, entity, at, (ref const ulong added) { flags |= added; });
		return flags;
	}
	// With no order keys only a read at `end`, which sees every effect, can be answered.
	if (at == doir.core.positions.end)
		if (auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(*evaluation.store, entity))
			foreach (ref entry; fp.dynarray.slice(log.entries)) flags |= entry.effect;
	return flags;
}

/// The explicit minimum alignment in bits applied to `entity` via `std.types.set_alignment_bits` as read at `at`, or `0` if none (`S-Field`, `M-Lexical`).
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target type entity id.
///   at = The lexical position of the read.
///
/// Returns: Explicit minimum alignment in bits, or `0`.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.positions;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(explicitAlignmentAt(evaluation, ecrs.context.addEntity(store), doir.core.positions.end) == 0);
/// ---
ulong explicitAlignmentAt(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, doir.core.positions.Position at) {
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenAlignment)(*evaluation.store, entity))
		return frozen.alignmentBits;
	ulong alignment = 0;
	if (evaluation.positions !is null) {
		doir.core.logs.fold!(doir.core.components.effects.AlignmentLog, ulong)(*evaluation.store, *evaluation.positions, entity, at, (ref const ulong bits) {
			if (bits > alignment) alignment = bits;
		});
		return alignment;
	}
	if (at == doir.core.positions.end)
		if (auto log = ecrs.context.findComponent!(doir.core.components.effects.AlignmentLog)(*evaluation.store, entity))
			foreach (ref entry; fp.dynarray.slice(log.entries))
				if (entry.effect > alignment) alignment = entry.effect;
	return alignment;
}

/// The fields of aggregate `t`: its valueless entries, in order, other than prototypes, whose type is a function type (`TF-FnType`).
/// Appends them to `fields`; false on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   typeEntity = The type entity id.
///   fields = Output array receiving field entities.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
/// scope(exit) fp.dynarray.free(fields);
/// assert(fieldsOf(evaluation, ecrs.context.addEntity(store), fields));
/// assert(fields.isNull);
/// ---
bool fieldsOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields) {
	auto store = evaluation.store;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, typeEntity);
	if (block is null) return true;
	foreach (entity; fp.dynarray.slice(block.related)) {
		if ((flagsAt(evaluation, entity, doir.core.positions.end) & doir.core.components.ast.Flags.Valueless) == 0) continue;
		demand(evaluation, entity);
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
		if (type !is null && shapeOf(*store, through(*store, type.type)) == Shape.function_) continue;
		if (!fp.dynarray.pushBack(fields, entity)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}


// --- layout ------------------------------------------------------------------

/// A type's size and alignment in bits (`S-Field`).
struct Layout {
	ulong size; /// Its size, before rounding to bytes.
	ulong alignment; /// Its alignment.
}

/// Whether layout queries include `std.types.set_alignment_bits` overrides (`S-Field`).
enum AlignmentMode : ubyte {
	effective, /// Include explicit minimum alignment overrides.
	natural, /// Ignore explicit alignment overrides on the queried type itself.
}

/// The bits `storage` rounds a size up to, and the least alignment of a stored value: memory is addressed in bytes (`S-Field`).
enum ulong byteBits = 8;

// wrapper: names S-Field's storage(T), which the spec defines
/// The bits a value of a type of `layout` occupies stored on its own: its size rounded up to whole bytes (`S-Field`).
///
/// Params:
///   layout = The bit layout.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(storage(Layout(1, 1)) == 8);
/// assert(storage(Layout(64, 64)) == 64);
/// ---
ulong storage(Layout layout) { return fp.algorithms.alignUp(layout.size, byteBits); }

/// The alignment of a stored value of a type of `layout`: at least a byte (`S-Field`).
///
/// Params:
///   layout = The bit layout.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(storedAlignment(Layout(1, 1)) == 8);
/// assert(storedAlignment(Layout(64, 64)) == 64);
/// ---
ulong storedAlignment(Layout layout) { return layout.alignment > byteBits ? layout.alignment : byteBits; }

/// The distance between consecutive elements of an array of a type of `layout` (`S-Field`, `M-Ctor`).
///
/// Params:
///   layout = The bit layout.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(stride(Layout(1, 1)) == 8);
/// assert(stride(Layout(24, 8)) == 24);
/// ---
ulong stride(Layout layout) { return fp.algorithms.alignUp(storage(layout), storedAlignment(layout)); }

/// The layout of a type at `at`, and each field's offset, as `layoutOf` and `offsetsOf` find them.
private struct Laid {
	Layout layout;
	bool known;
}

// Aligns `value` up to a multiple of `alignment`, returning null if the result would overflow `ulong`.
private std.typecons.Nullable!ulong checkedAlignUp(ulong value, ulong alignment) {
	assert(alignment > 0, "alignment must be positive");
	assert((alignment & (alignment - 1)) == 0, "alignment must be a power of two");

	immutable remainder = alignment - 1;
	if (value > ulong.max - remainder) return typeof(return).init;
	return typeof(return)((value + remainder) & ~remainder);
}

// The field types' layouts are what makes an aggregate's; each is asked under `Question.layout`, so one that needs itself is a Q-Cycle.
// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
private Laid aggregateLayout(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, doir.core.positions.Position at, ulong[] offsets, AlignmentMode alignmentMode = AlignmentMode.effective) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!fieldsOf(evaluation, typeEntity, fields)) return Laid.init;
	auto fieldSlice = fp.dynarray.slice(fields);
	assert(offsets.ptr is null || offsets.length >= fieldSlice.length, "offsets buffer smaller than field count");
	immutable flags = flagsAt(evaluation, typeEntity, at);
	immutable packed = (flags & doir.core.components.ast.Flags.Packed) != 0, union_ = (flags & doir.core.components.ast.Flags.Union) != 0;
	ulong offset = 0, end = 0, alignment = byteBits;
	foreach (i, fieldEntity; fieldSlice) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
		auto field = type is null ? std.typecons.Nullable!Layout.init : layoutOf(evaluation, type.type, at);
		if (field.isNull) return Laid.init;
		immutable alignedWidth = packed ? std.typecons.Nullable!ulong(field.get.size) : checkedAlignUp(field.get.size, byteBits);
		if (alignedWidth.isNull) return Laid.init;
		immutable width = alignedWidth.get;
		immutable fieldAlignment = packed ? 1 : storedAlignment(field.get);
		if (!union_) {
			immutable alignedOffset = checkedAlignUp(offset, fieldAlignment);
			if (alignedOffset.isNull) return Laid.init;
			offset = alignedOffset.get;
		}
		if (offsets.ptr !is null) offsets[i] = union_ ? 0 : offset;
		if (union_) end = width > end ? width : end;
		else {
			if (offset > ulong.max - width) return Laid.init;
			offset += width;
			end = offset;
		}
		alignment = fieldAlignment > alignment ? fieldAlignment : alignment;
	}
	if (alignmentMode == AlignmentMode.effective) {
		immutable explicitAlign = explicitAlignmentAt(evaluation, typeEntity, at);
		if (explicitAlign > alignment) alignment = explicitAlign;
	}
	immutable alignedTotal = packed ? std.typecons.Nullable!ulong(end) : checkedAlignUp(end, alignment);
	if (alignedTotal.isNull) return Laid.init;
	return Laid(Layout(alignedTotal.get, alignment), true);
}

private Layout withExplicitAlignment(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, doir.core.positions.Position at, Layout natural, AlignmentMode alignmentMode) {
	if (alignmentMode != AlignmentMode.effective) return natural;
	immutable explicitAlign = explicitAlignmentAt(evaluation, typeEntity, at);
	return explicitAlign > natural.alignment ? Layout(natural.size, explicitAlign) : natural;
}

// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
/// The size and alignment in bits of `t`, read at `at` (`S-Field`): a base type's or a pointer's as written, a function type's ⟨0, 0⟩ (`TF-FnType`), an aggregate's from its fields' and its `Packed`, `Union`, and explicit alignment overrides at `at`.
/// An aggregate that contains itself by value is reported as a `Q-Cycle`.
/// Returns null for that, for what is no type, and on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   typeEntity = The type entity id.
///   at = The lexical position or byte offset.
///   alignmentMode = Whether to include explicit alignment overrides on `typeEntity`.
///
/// Returns: The computed value, or an empty `Nullable` if unavailable.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(layoutOf(evaluation, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!Layout layoutOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, doir.core.positions.Position at = doir.core.positions.end, AlignmentMode alignmentMode = AlignmentMode.effective) {
	auto store = evaluation.store;
	demand(evaluation, typeEntity);
	if (auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, typeEntity)) return layoutOf(evaluation, alias_.target, at, alignmentMode);
	final switch (shapeOf(*store, typeEntity)) {
		case Shape.none: return typeof(return).init;
		case Shape.function_: return typeof(return)(Layout(0, 0));
		case Shape.base:
			auto definition = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, typeEntity);
			return typeof(return)(withExplicitAlignment(evaluation, typeEntity, at, Layout(definition.size, definition.alignment), alignmentMode));
		case Shape.pointer:
			auto pointer = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(*store, typeEntity);
			if (pointer.kind == doir.core.components.types.PointerKind.pointer || pointer.kind == doir.core.components.types.PointerKind.functionPointer) {
				immutable bits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
				return typeof(return)(withExplicitAlignment(evaluation, typeEntity, at, Layout(bits, bits), alignmentMode));
			}
			auto pointee = layoutOf(evaluation, pointer.pointee, at);
			if (!pointee.isNull) {
				if (pointer.kind == doir.core.components.types.PointerKind.vector) {
					if (pointer.elementCount == 0 || pointee.get.size <= ulong.max / pointer.elementCount)
						return typeof(return)(withExplicitAlignment(evaluation, typeEntity, at, vectorLayout(pointee.get, pointer.elementCount), alignmentMode));
				} else {
					immutable elemStride = stride(pointee.get);
					immutable elemAlign = storedAlignment(pointee.get);
					if (pointer.elementCount == 0 || elemStride <= ulong.max / pointer.elementCount)
						return typeof(return)(withExplicitAlignment(evaluation, typeEntity, at, Layout(elemStride * pointer.elementCount, elemAlign), alignmentMode));
				}
			}
			auto definition = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, typeEntity);
			return typeof(return)(withExplicitAlignment(evaluation, typeEntity, at, Layout(definition.size, definition.alignment), alignmentMode));
		case Shape.aggregate: break;
	}
	if (alignmentMode == AlignmentMode.effective && at == doir.core.positions.end && typeEntity < fp.dynarray.size(evaluation.layouts) && evaluation.layouts[typeEntity].valid) {
		immutable cached = evaluation.layouts[typeEntity];
		return typeof(return)(Layout(cached.size, cached.alignment));
	}
	immutable begun = doir.core.evaluation.begin(evaluation, typeEntity, doir.core.evaluation.Question.layout);
	if (begun == doir.core.evaluation.Begun.failed) return typeof(return).init;
	// An answered layout was found acyclic, so reading it again at another position cannot loop.
	immutable laid = aggregateLayout(evaluation, typeEntity, at, null, alignmentMode);
	if (begun == doir.core.evaluation.Begun.started) doir.core.evaluation.end(evaluation, typeEntity, doir.core.evaluation.Question.layout, laid.known ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	if (alignmentMode == AlignmentMode.effective && laid.known && at == doir.core.positions.end) {
		immutable had = fp.dynarray.size(evaluation.layouts);
		if (typeEntity >= had && fp.dynarray.growToSize(evaluation.layouts, cast(size_t) typeEntity + 1))
			fp.dynarray.slice(evaluation.layouts)[had .. $] = doir.core.evaluation.CachedLayout.init;
		if (typeEntity < fp.dynarray.size(evaluation.layouts))
			evaluation.layouts[typeEntity] = doir.core.evaluation.CachedLayout(laid.layout.size, laid.layout.alignment, true);
	}
	return laid.known ? typeof(return)(laid.layout) : typeof(return).init;
}

/// Computes the bit offset of one field `field` inside aggregate `t` read at `at` (`S-Field`), without allocating an offsets array.
/// Returns an empty `Nullable` if `t` is not an aggregate, `field` is not one of its fields, or layout fails.
///
/// Params:
///   evaluation = active evaluation
///   typeEntity = aggregate type entity
///   field = field entity whose offset is requested
///   at = lexical position for reading `Packed`/`Union` flags
/// Returns: the field's bit offset, or an empty `Nullable`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fieldOffsetOf(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!ulong fieldOffsetOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ecrs.registry.EntityId field, doir.core.positions.Position at = doir.core.positions.end) {
	typeEntity = demandThrough(evaluation, typeEntity);
	if (shapeOf(*evaluation.store, typeEntity) != Shape.aggregate) return typeof(return).init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!fieldsOf(evaluation, typeEntity, fields)) return typeof(return).init;
	auto fieldSlice = fp.dynarray.slice(fields);
	immutable index = fp.algorithms.find(fieldSlice, field);
	if (index == fp.pointer.notFound) return typeof(return).init;
	immutable begun = doir.core.evaluation.begin(evaluation, typeEntity, doir.core.evaluation.Question.layout);
	if (begun == doir.core.evaluation.Begun.failed) return typeof(return).init;
	immutable flags = flagsAt(evaluation, typeEntity, at);
	immutable packed = (flags & doir.core.components.ast.Flags.Packed) != 0, union_ = (flags & doir.core.components.ast.Flags.Union) != 0;
	ulong offset = 0;
	bool ok = true;
	foreach (i; 0 .. index + 1) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldSlice[i]);
		auto laid = type is null ? std.typecons.Nullable!Layout.init : layoutOf(evaluation, type.type, at);
		if (laid.isNull) { ok = false; break; }
		immutable alignedWidth = packed ? std.typecons.Nullable!ulong(laid.get.size) : checkedAlignUp(laid.get.size, byteBits);
		if (alignedWidth.isNull) { ok = false; break; }
		immutable width = alignedWidth.get;
		immutable fieldAlignment = packed ? 1 : storedAlignment(laid.get);
		if (!union_) {
			immutable alignedOffset = checkedAlignUp(offset, fieldAlignment);
			if (alignedOffset.isNull) { ok = false; break; }
			offset = alignedOffset.get;
		}
		if (i == index) break;
		if (!union_) {
			if (offset > ulong.max - width) { ok = false; break; }
			offset += width;
		}
	}
	if (begun == doir.core.evaluation.Begun.started) doir.core.evaluation.end(evaluation, typeEntity, doir.core.evaluation.Question.layout, ok ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	return ok ? typeof(return)(union_ ? 0 : offset) : typeof(return).init;
}

/// The bit offset of each field of aggregate `t` read at `at`, in `fieldsOf`'s order, written to `offsets`, which must have room for them (`S-Field`).
/// Returns false if its layout cannot be found, as `layoutOf` reports.
///
/// Params:
///   evaluation = The evaluation state.
///   typeEntity = The type entity id.
///   offsets = Destination slice receiving field bit offsets.
///   at = The lexical position or byte offset.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!offsetsOf(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool offsetsOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ulong[] offsets, doir.core.positions.Position at = doir.core.positions.end) {
	typeEntity = demandThrough(evaluation, typeEntity);
	if (shapeOf(*evaluation.store, typeEntity) != Shape.aggregate) return false;
	immutable begun = doir.core.evaluation.begin(evaluation, typeEntity, doir.core.evaluation.Question.layout);
	if (begun == doir.core.evaluation.Begun.failed) return false;
	immutable laid = aggregateLayout(evaluation, typeEntity, at, offsets);
	if (begun == doir.core.evaluation.Begun.started) doir.core.evaluation.end(evaluation, typeEntity, doir.core.evaluation.Question.layout, laid.known ? doir.core.evaluation.Answer.answered : doir.core.evaluation.Answer.failed);
	return laid.known;
}


// --- identity ----------------------------------------------------------------

private struct Assumed {
	ecrs.registry.EntityId firstType, secondType;
}

// The types of the entries `a` and `b` list, compared in order.
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool sameTypes(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] firstType, const(ecrs.registry.EntityId)[] secondType, ref fp.dynarray.DynamicArray!Assumed assumed) {
	if (firstType.length != secondType.length) return false;
	auto store = evaluation.store;
	foreach (i; 0 .. firstType.length) {
		auto firstLayout = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, firstType[i]), y = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, secondType[i]);
		if (firstLayout is null || y is null || !compare(evaluation, firstLayout.type, y.type, assumed)) return false;
	}
	return true;
}

// The parameter types of two function types, compared in order with alpha-equivalence for parameters referencing earlier parameters of the same function (`S-Struct`).
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool sameFunctionInputs(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] firstParams, const(ecrs.registry.EntityId)[] secondParams, ref fp.dynarray.DynamicArray!Assumed assumed) {
	if (firstParams.length != secondParams.length) return false;
	auto store = evaluation.store;
	foreach (i; 0 .. firstParams.length) {
		if (isComptimeParameter(evaluation, firstParams[i], ecrs.registry.invalidEntity)
			!= isComptimeParameter(evaluation, secondParams[i], ecrs.registry.invalidEntity))
			return false;
		auto firstLayout = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, firstParams[i]);
		auto secondLayout = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, secondParams[i]);
		if (firstLayout is null || secondLayout is null) return false;
		immutable firstRef = fp.algorithms.find(firstParams, firstLayout.type);
		immutable secondRef = fp.algorithms.find(secondParams, secondLayout.type);
		if (firstRef != fp.pointer.notFound || secondRef != fp.pointer.notFound) {
			if (firstRef != secondRef) return false;
			continue;
		}
		if (!compare(evaluation, firstLayout.type, secondLayout.type, assumed)) return false;
	}
	return true;
}

// The return types of function types `a` and `b`: the parameter of the same index in each (alpha-equivalence), or else equivalent types.
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool sameReturns(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId firstType, ecrs.registry.EntityId secondType, ref fp.dynarray.DynamicArray!Assumed assumed) {
	auto store = evaluation.store;
	auto firstLayout = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, firstType), y = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, secondType);
	if (firstLayout is null || y is null) return (firstLayout is null) == (y is null);
	immutable i = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, firstType).related), firstLayout.type);
	immutable j = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, secondType).related), y.type);
	if (i != fp.pointer.notFound || j != fp.pointer.notFound) return i == j;
	return compare(evaluation, firstLayout.type, y.type, assumed);
}

private ecrs.registry.EntityId directAbiOf(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	if (const ov = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(store, typeEntity))
		return ov.abiNamespace == ecrs.registry.invalidEntity ? ecrs.registry.invalidEntity : through(store, ov.abiNamespace);
	return ecrs.registry.invalidEntity;
}

// S-Struct, read coinductively: a pair already under comparison is assumed equal (TF-Self).
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool compare(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId firstType, ecrs.registry.EntityId secondType, ref fp.dynarray.DynamicArray!Assumed assumed, bool ignoreOuterAbi = false) {
	auto store = evaluation.store;
	// Each is evaluated before it is read: an unfolded base type has no shape yet, and a fold may make it an alias (A-Bind).
	demand(evaluation, firstType);
	demand(evaluation, secondType);
	firstType = through(*store, firstType);
	secondType = through(*store, secondType);
	if (firstType == secondType) return true;
	if (isErrorType(*store, firstType) || isErrorType(*store, secondType)) {
		evaluation.poisoned = true;
		return true;
	}
	foreach (pair; fp.dynarray.slice(assumed))
		if ((pair.firstType == firstType && pair.secondType == secondType) || (pair.firstType == secondType && pair.secondType == firstType)) return true;
	immutable shape = shapeOf(*store, firstType);
	if (shape == Shape.none || shape != shapeOf(*store, secondType)) return false;
	immutable unique = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, firstType).unique == ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, secondType).unique;
	if (!unique) return false;
	const firstLayout = layoutOf(evaluation, firstType), y = layoutOf(evaluation, secondType);
	if (firstLayout.isNull || y.isNull || firstLayout.get != y.get) return false;
	if (shape == Shape.base) return true;
	if (fp.dynarray.size(assumed) >= doir.core.limits.maxChain) return false;
	if (!fp.dynarray.pushBack(assumed, Assumed(firstType, secondType))) {
		evaluation.refused = true;
		return false;
	}
	scope(exit) fp.dynarray.removeLast(assumed);
	final switch (shape) {
		case Shape.none, Shape.base: assert(false, "compared a shape already decided");
		case Shape.pointer:
			auto firstInfo = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(*store, firstType);
			auto secondInfo = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(*store, secondType);
			return firstInfo.kind == secondInfo.kind && firstInfo.elementCount == secondInfo.elementCount && compare(evaluation, firstInfo.pointee, secondInfo.pointee, assumed);
		case Shape.aggregate:
			enum layoutFlags = doir.core.components.ast.Flags.Packed | doir.core.components.ast.Flags.Union;
			if ((flagsAt(evaluation, firstType, doir.core.positions.end) & layoutFlags) != (flagsAt(evaluation, secondType, doir.core.positions.end) & layoutFlags)) return false;
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fieldEntity, formerEntity;
			scope(exit) {
				fp.dynarray.free(fieldEntity);
				fp.dynarray.free(formerEntity);
			}
			return fieldsOf(evaluation, firstType, fieldEntity) && fieldsOf(evaluation, secondType, formerEntity) && sameTypes(evaluation, fp.dynarray.slice(fieldEntity), fp.dynarray.slice(formerEntity), assumed);
		case Shape.function_:
			if (!ignoreOuterAbi && directAbiOf(*store, firstType) != directAbiOf(*store, secondType)) return false;
			immutable firstVariadic = (flagsAt(evaluation, firstType, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) != 0;
			immutable secondVariadic = (flagsAt(evaluation, secondType, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) != 0;
			if (firstVariadic != secondVariadic) return false;
			return sameFunctionInputs(evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, firstType).related), fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, secondType).related), assumed)
				&& sameReturns(evaluation, firstType, secondType, assumed);
	}
}

/// Whether `a` and `b` are interchangeable types (`S-Struct`): the same layout and discriminator, and the same shape all the way down, through aliases; a recursive type compares equal to itself (`TF-Self`).
/// False, too, if either is no type, or on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   firstType = The first type entity id.
///   secondType = The second type entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable firstType = ecrs.context.addEntity(store), secondType = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, firstType) = doir.core.components.ast.TypeDefinition(8, 8);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, secondType) = doir.core.components.ast.TypeDefinition(8, 8, doir.core.components.ast.ReservedUnique.signed);
/// assert(!equivalent(evaluation, firstType, secondType), "the signed discriminator keeps them apart (S-Numeric)");
/// ---
bool equivalent(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId firstType, ecrs.registry.EntityId secondType) {
	fp.dynarray.DynamicArray!Assumed assumed;
	scope(exit) fp.dynarray.free(assumed);
	return compare(evaluation, firstType, secondType, assumed);
}

/// Like `equivalent`, but ignores any top-level `AbiOverride` directly attached to `firstType` or `secondType` while still checking ABI equivalence on nested parameter and return types (`ABI-Ptr`).
///
/// Params:
///   evaluation = The evaluation state.
///   firstType = The first type entity id.
///   secondType = The second type entity id.
///
/// Returns: True when `firstType` and `secondType` are structurally equivalent ignoring any outermost `AbiOverride`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.components.types;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable abiNs = ecrs.context.addEntity(store);
/// immutable firstType = ecrs.context.addEntity(store), secondType = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, firstType);
/// ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(store, firstType);
/// ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, secondType);
/// ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(store, secondType);
/// *ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, firstType) = doir.core.components.types.AbiOverride([abiNs]);
/// assert(!equivalent(evaluation, firstType, secondType));
/// assert(equivalentIgnoringAbi(evaluation, firstType, secondType));
/// ---
bool equivalentIgnoringAbi(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId firstType, ecrs.registry.EntityId secondType) {
	fp.dynarray.DynamicArray!Assumed assumed;
	scope(exit) fp.dynarray.free(assumed);
	return compare(evaluation, firstType, secondType, assumed, true);
}

/// Reports whether `typeEntity` (following aliases) is the Level-0 poison sentinel `compiler.error_type` (`S-Error`).
///
/// Params:
///   store = Entity store.
///   typeEntity = Type entity id to test.
///
/// Returns: True when `typeEntity` resolves to `compiler.error_type`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable errType = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, errType) = doir.core.components.ast.TypeDefinition(0, 0, doir.core.components.ast.ReservedUnique.error);
/// assert(isErrorType(store, errType));
/// ---
bool isErrorType(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(store, through(store, typeEntity));
	return def !is null && def.unique == doir.core.components.ast.ReservedUnique.error;
}

/// Resolves and demands the builtin Level-0 poison type `compiler.error_type`, or `invalidEntity` if the builtin block omits it (`S-Error`).
///
/// Params:
///   evaluation = Active evaluation.
///
/// Returns: Entity id of `compiler.error_type`, or `invalidEntity`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(errorTypeOf(evaluation) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId errorTypeOf(ref doir.core.evaluation.Evaluation evaluation) {
	immutable found = doir.core.resolution.compilerNamed(evaluation, "error_type");
	if (found != ecrs.registry.invalidEntity && !isErrorType(*evaluation.store, found))
		demand(evaluation, found);
	return found;
}


// --- formers -----------------------------------------------------------------

/// What one call of a former gave: its result, then its arguments, in order (`TF-Memo`).
struct FormerResult {
	mixin ecrs.relation.Relates;
}

/// The results a former has given, on the former's entity (`TF-Memo`).
struct FormerResults {
	mixin ecrs.relation.RelatesEach!(FormerResult, "entries");
}

/// The result former `g` gave for `arguments` before, or invalid if it has not been called with them (`TF-Memo`).
///
/// Params:
///   store = The ECRS entity store.
///   formerEntity = The type-former entity id.
///   arguments = The call argument entities or names.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable formerEntity = ecrs.context.addEntity(store);
/// immutable ecrs.registry.EntityId[1] arguments = [7];
/// assert(formerResult(store, formerEntity, arguments[]) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId formerResult(ref const ecrs.context.Context store, ecrs.registry.EntityId formerEntity, const(ecrs.registry.EntityId)[] arguments) {
	auto results = ecrs.context.findComponent!FormerResults(store, formerEntity);
	if (results is null) return ecrs.registry.invalidEntity;
	foreach (ref entry; fp.dynarray.slice(results.entries)) {
		auto held = fp.dynarray.slice(entry.related);
		if (held.length == arguments.length + 1 && held[1 .. $] == arguments) return held[0];
	}
	return ecrs.registry.invalidEntity;
}

/// Remembers that former `g` gave `result` for `arguments`, so a later call with the same ones gives it again (`TF-Memo`).
/// Returns false on a refused allocation, remembering nothing.
///
/// Params:
///   store = The ECRS entity store.
///   formerEntity = The type-former entity id.
///   arguments = The call argument entities or names.
///   result = Output parameter receiving the result.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable formerEntity = ecrs.context.addEntity(store), result = ecrs.context.addEntity(store);
/// immutable ecrs.registry.EntityId[1] arguments = [7];
/// assert(rememberFormerResult(store, formerEntity, arguments[], result));
/// assert(formerResult(store, formerEntity, arguments[]) == result);
/// ---
bool rememberFormerResult(ref ecrs.context.Context store, ecrs.registry.EntityId formerEntity, const(ecrs.registry.EntityId)[] arguments, ecrs.registry.EntityId result) {
	assert(formerResult(store, formerEntity, arguments) == ecrs.registry.invalidEntity, "a former remembered twice for one set of arguments (TF-Memo)");
	FormerResult entry;
	if (!fp.dynarray.pushBack(entry.related, result)) return false;
	foreach (firstType; arguments)
		if (!fp.dynarray.pushBack(entry.related, firstType)) {
			entry.finalize();
			return false;
		}
	auto results = ecrs.context.ensureComponent!FormerResults(store, formerEntity);
	if (results is null) {
		entry.finalize();
		return false;
	}
	return fp.dynarray.pushBack(results.entries, entry);
}

/// Computes the bit layout of a fixed-width SIMD vector of `laneCount` elements with element layout `element` (`SIMD-Vector`): `size = laneCount * element.size`, `alignment = max(element.alignment, min(nextPow2(size), 128))`.
///
/// Params:
///   element = Scalar element bit layout.
///   laneCount = Number of lanes.
///
/// Returns: Vector bit layout (`vec3<f32>` yields size 96, alignment 128, stride 128).
///
/// Examples:
/// ---
/// immutable layout = vectorLayout(Layout(32, 32), 3);
/// assert(layout.size == 96);
/// assert(layout.alignment == 128);
/// assert(stride(layout) == 128);
/// ---
Layout vectorLayout(Layout element, ulong laneCount) {
	immutable totalBits = element.size * laneCount;
	ulong power = 8;
	while (power < totalBits && power < 128) power <<= 1;
	immutable alignment = power > element.alignment ? power : element.alignment;
	return Layout(totalBits, alignment);
}

/// The type `former` builds from `pointee` (`M-Ctor`, `SIMD-Vector`): a pointer, array, function pointer, or SIMD vector with discriminator `unique` and layout `layout`, made once per `(pointee, kind, length)` (`TF-Memo`) and belonging to `site`'s level (`MadeFor`).
/// Returns invalid on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   former = The type-former entity id.
///   site = The call site entity id.
///   pointee = The pointee or element type entity id.
///   length = The element or lane count, or 0 for a pointer or function pointer.
///   unique = The type discriminator.
///   layout = The bit layout.
///   kind = Container or indirection kind (`PointerKind`).
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable former = ecrs.context.addEntity(store), u8 = ecrs.context.addEntity(store), site = ecrs.context.addEntity(store);
/// immutable pointeeType = constructed(evaluation, former, site, u8, 0, doir.core.components.ast.ReservedUnique.structural, Layout(64, 64));
/// assert(pointeeType != ecrs.registry.invalidEntity);
/// assert(constructed(evaluation, former, site, u8, 0, doir.core.components.ast.ReservedUnique.structural, Layout(64, 64)) == pointeeType);
/// ---
ecrs.registry.EntityId constructed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId former, ecrs.registry.EntityId site, ecrs.registry.EntityId pointee, ulong length, size_t unique, Layout layout, doir.core.components.types.PointerKind kind = doir.core.components.types.PointerKind.pointer) {
	auto store = evaluation.store;
	if (kind == doir.core.components.types.PointerKind.pointer) {
		if (unique == doir.core.components.ast.ReservedUnique.functionPointer) kind = doir.core.components.types.PointerKind.functionPointer;
		else if (length > 0) kind = doir.core.components.types.PointerKind.array;
	}
	// Keyed by the pointee alone, since kind and count are not entity ids a renumbering may rewrite.
	if (auto results = ecrs.context.findComponent!FormerResults(*store, former))
		foreach (ref entry; fp.dynarray.slice(results.entries)) {
			auto held = fp.dynarray.slice(entry.related);
			if (held.length != 2 || held[1] != pointee) continue;
			const info = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(*store, held[0]);
			if (info.kind == kind && info.elementCount == length) return held[0];
		}
	assert(layout.size <= size_t.max, "a constructed type beyond the host's words");
	assert(layout.alignment <= size_t.max, "a constructed type beyond the host's words");

	immutable made = doir.core.evaluation.createEntity(evaluation, site);
	FormerResult entry;
	bool built = made != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, made, doir.core.components.ast.TypeDefinition(cast(size_t) layout.size, cast(size_t) layout.alignment, unique))
		&& ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(*store, made, doir.core.components.types.PointerInformation([pointee], length, kind))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, made, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeDefinition)(evaluation, made)
		&& doir.core.evaluation.wrote!(doir.core.components.types.PointerInformation)(evaluation, made)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, made)
		&& fp.dynarray.pushBack(entry.related, made) && fp.dynarray.pushBack(entry.related, pointee);
	if (built && kind == doir.core.components.types.PointerKind.vector) {
		built = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, made, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Vector))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, made);
	}
	auto results = built ? ecrs.context.ensureComponent!FormerResults(*store, former) : null;
	if (results is null) {
		entry.finalize();
	} else if (fp.dynarray.pushBack(results.entries, entry)) {
		if (doir.core.evaluation.wrote!FormerResults(evaluation, former)) return made;
		cast(void) fp.dynarray.removeLast(results.entries, 1);
	}
	if (made != ecrs.registry.invalidEntity && evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, made);
	evaluation.refused = true;
	return ecrs.registry.invalidEntity;
}

/// A discriminator no type has had, from `ReservedUnique.firstFresh` up (`M-Distinct`).
///
/// Params:
///   evaluation = The evaluation state.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(freshUnique(evaluation) == doir.core.components.ast.ReservedUnique.firstFresh);
/// assert(freshUnique(evaluation) != doir.core.components.ast.ReservedUnique.firstFresh);
/// ---
size_t freshUnique(ref doir.core.evaluation.Evaluation evaluation) {
	immutable unique = doir.core.components.ast.ReservedUnique.firstFresh + evaluation.freshUniques++;
	assert(unique >= doir.core.components.ast.ReservedUnique.firstFresh, "fresh discriminators ran out");
	return unique;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.builders;
	static import doir.core.parse;
	static import doir.core.strings;

	// The builtin block's part the tests need: `type`, and the bootstrap builtins in `compiler`.
	private enum builtinText = "type : type = {}\nnamespace : type = {}\ncompiler : namespace = {\n\tbase_type : type\n\tcomptime_base_type : type\n\tsigned_base_type : type\n\tfloat_base_type : type\n\tpointer : type\n}\n";

	// A program over a builtin block, each in a store of its own, evaluated declaration by declaration on demand.
	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId root;
	}

	private void setUp(ref Fixture fieldEntity, const(char)[] text) {
		fieldEntity.store = ecrs.context.create();
		fieldEntity.evaluation = doir.core.evaluation.Evaluation(&fieldEntity.store, &fieldEntity.strings, &fieldEntity.positions);
		fieldEntity.root = doir.core.parse.parse(fieldEntity.store, fieldEntity.strings, fieldEntity.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(fieldEntity.evaluation, fieldEntity.root), "doir.core.evaluation.addLevel(f.evaluation, f.root)");

		assert(doir.core.evaluation.addLevel(fieldEntity.evaluation, doir.core.parse.parse(fieldEntity.store, fieldEntity.strings, fieldEntity.positions, builtinText).get.root), "doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.p...");

	}

	private void tearDown(ref Fixture fieldEntity) {
		doir.core.evaluation.free(fieldEntity.evaluation);
		doir.core.positions.free(fieldEntity.positions);
		doir.core.strings.free(fieldEntity.strings);
		ecrs.context.free(fieldEntity.store);
	}

	// The pointer type the second field of aggregate `t` is declared as.
	private ecrs.registry.EntityId secondEntry(ref Fixture fieldEntity, ecrs.registry.EntityId typeEntity) {
		return through(fieldEntity.store, ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, typeEntity).related[1]);
	}

	// The program's root entry `i`, evaluated, and what it stands for.
	private ecrs.registry.EntityId entry(ref Fixture fieldEntity, size_t i) {
		immutable entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, fieldEntity.root).related[i];
		demand(fieldEntity.evaluation, entity);
		return through(fieldEntity.store, entity);
	}
}

@system unittest { // the bootstrap: base types of each kind, one pointer per pointee, fresh discriminators
	Fixture fieldEntity;
	setUp(fieldEntity, "%8 : type = 8\nu8 : type = compiler.base_type(%8, %8)\ni8 : type = compiler.signed_base_type(%8, %8)\nf8 : type = compiler.float_base_type(%8, %8)\np : type = compiler.pointer(u8)\nq : type = compiler.pointer(u8)\nc : type = compiler.comptime_base_type(%8, %8)\nd : type = compiler.comptime_base_type(%8, %8)\n");
	scope(exit) tearDown(fieldEntity);
	immutable u8 = entry(fieldEntity, 1), i8 = entry(fieldEntity, 2), f8 = entry(fieldEntity, 3), pointeeType = entry(fieldEntity, 4), q = entry(fieldEntity, 5), c = entry(fieldEntity, 6), declaration = entry(fieldEntity, 7);
	assert(layoutOf(fieldEntity.evaluation, u8).get == Layout(8, 8), "layoutOf(f.evaluation, u8).get == Layout(8, 8)");
	assert(shapeOf(fieldEntity.store, u8) == Shape.base, "shapeOf(f.store, u8) == Shape.base");

	assert((flagsAt(fieldEntity.evaluation, i8, doir.core.positions.end) & doir.core.components.ast.Flags.Signed) != 0, "(flagsAt(f.evaluation, i8, doir.core.positions.end) & doir.co...");
	assert((flagsAt(fieldEntity.evaluation, f8, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0, "(flagsAt(f.evaluation, f8, doir.core.positions.end) & doir.co...");

	assert(!equivalent(fieldEntity.evaluation, u8, i8), "signedness and floats are part of a type's identity (S-Numeric)");
	assert(!equivalent(fieldEntity.evaluation, i8, f8), "signedness and floats are part of a type's identity (S-Numeric)");

	assert(pointeeType == q, "one pointer per pointee (TF-Memo)");
	assert(shapeOf(fieldEntity.store, pointeeType) == Shape.pointer, "one pointer per pointee (TF-Memo)");

	assert(layoutOf(fieldEntity.evaluation, pointeeType).get.size == size_t.sizeof * 8, "layoutOf(f.evaluation, p).get.size == size_t.sizeof * 8");

	assert(!equivalent(fieldEntity.evaluation, c, declaration), "each comptime base type is fresh (M-Distinct)");
	assert((flagsAt(fieldEntity.evaluation, c, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0, "each comptime base type is fresh (M-Distinct)");

	assert(fp.dynarray.size(fieldEntity.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

}

@system unittest { // identity: aggregates field by field, recursive types coinductively, function types up to their parameters' names
	Fixture fieldEntity;
	setUp(fieldEntity, "%8 : type = 8\nu8 : type = compiler.base_type(%8, %8)\na : type = {\n\tx : u8\n\ty : u8\n}\nb : type = {\n\tp : u8\n\tq : u8\n}\nc : type = {\n\tx : u8\n}\n"
		~ "list : type = {\n\tnext : list_pointer\n\tlist_pointer : type = compiler.pointer(std_self)\n}\nchain : type = {\n\tnext : chain_pointer\n\tchain_pointer : type = compiler.pointer(std_self)\n}\nstd_self : type = {}\n"
		~ "f : type = (T: type) -> T\ng : type = (U: type) -> U\nh : type = (U: type, V: type) -> V\n");
	scope(exit) tearDown(fieldEntity);
	immutable firstType = entry(fieldEntity, 2), secondType = entry(fieldEntity, 3), c = entry(fieldEntity, 4), identity = entry(fieldEntity, 8), formerEntity = entry(fieldEntity, 9), h = entry(fieldEntity, 10);
	assert(equivalent(fieldEntity.evaluation, firstType, secondType), "field names do not count (S-Struct)");
	assert(!equivalent(fieldEntity.evaluation, firstType, c), "!equivalent(f.evaluation, a, c)");

	assert(equivalent(fieldEntity.evaluation, identity, formerEntity), "a return naming a parameter compares by its index");
	assert(!equivalent(fieldEntity.evaluation, identity, h), "a return naming a parameter compares by its index");

	// Two lists whose fields point at themselves compare equal without looping (TF-Self).
	immutable list = entry(fieldEntity, 5), chain = entry(fieldEntity, 6);
	demand(fieldEntity.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, list).related[1]);
	demand(fieldEntity.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, chain).related[1]);
	assert(shapeOf(fieldEntity.store, secondEntry(fieldEntity, list)) == Shape.pointer, "shapeOf(f.store, secondEntry(f, list)) == Shape.pointer");

	ecrs.context.getForWriting!(doir.core.components.types.PointerInformation)(fieldEntity.store, secondEntry(fieldEntity, list)).pointee = list;
	ecrs.context.getForWriting!(doir.core.components.types.PointerInformation)(fieldEntity.store, secondEntry(fieldEntity, chain)).pointee = chain;
	assert(equivalent(fieldEntity.evaluation, list, chain), "equivalent(f.evaluation, list, chain)");

}

@system unittest { // a type containing itself by value is a Q-Cycle of layouts, reported once with its chain
	static import doir.core.semantics;
	Fixture fieldEntity;
	setUp(fieldEntity, "node : type = {\n\tnext : node\n}\n");
	scope(exit) tearDown(fieldEntity);
	immutable node = ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, fieldEntity.root).related[0];
	assert(!doir.core.semantics.evaluate(fieldEntity.evaluation, node, null), "!doir.core.semantics.evaluate(f.evaluation, node, null)");

	assert(fp.dynarray.size(fieldEntity.evaluation.diagnostics) == 1, "fp.dynarray.size(f.evaluation.diagnostics) == 1");

	auto declaration = fieldEntity.evaluation.diagnostics[0];
	assert(fp.string.slice(declaration.message) == "Q-Cycle: the layout of `node` needs the layout of `node`", "fp.string.slice(d.message) == \"Q-Cycle: the layout of `node`...");
	assert(fp.string.slice(declaration.hint) == doir.core.evaluation.cycleHint, "fp.string.slice(d.hint) == doir.core.evaluation.cycleHint");
	assert(declaration.subject == node, "d.subject == node");

	assert(layoutOf(fieldEntity.evaluation, node).isNull, "a failed layout is not asked again");
	assert(fp.dynarray.size(fieldEntity.evaluation.diagnostics) == 1, "a failed layout is not asked again");

}

@system unittest { // seeded: aggregate layouts, struct, packed and union, agree with a model of S-Field
	static import fp.algorithms;
	enum fieldLimit = 6;
	auto random = fp.algorithms.createRandom(0x5F1E);
	foreach (round; 0 .. 120) {
		Fixture fieldEntity;
		// Four base types of random layouts, then an aggregate of random fields of them.
		ulong[4] sizes, alignments;
		fp.string.String text;
		scope(exit) fp.string.free(text);
		foreach (size_t i; 0 .. 4) {
			sizes[i] = 1 + fp.algorithms.randomBelow(random, 64);
			alignments[i] = 1UL << fp.algorithms.randomBelow(random, 7);
			auto line = fp.string.format("%%s%zu : type = %llu\n%%a%zu : type = %llu\nb%zu : type = compiler.base_type(%%s%zu, %%a%zu)\n", i, sizes[i], i, alignments[i], i, i, i);
			assert(fp.string.concatenate(text, fp.string.slice(line.get)), "fp.string.concatenate(text, fp.string.slice(line.get))");

			fp.string.free(line.get);
		}
		immutable count = fp.algorithms.randomBelow(random, fieldLimit + 1);
		size_t[fieldLimit] kinds;
		assert(fp.string.concatenate(text, "aggregate : type = {\n"), "fp.string.concatenate(text, \"aggregate : type = {\\n\")");

		foreach (size_t i; 0 .. count) {
			kinds[i] = fp.algorithms.randomBelow(random, 4);
			auto line = fp.string.format("\tf%zu : b%zu\n", i, kinds[i]);
			assert(fp.string.concatenate(text, fp.string.slice(line.get)), "fp.string.concatenate(text, fp.string.slice(line.get))");

			fp.string.free(line.get);
		}
		assert(fp.string.concatenate(text, "}\n"), "fp.string.concatenate(text, \"}\\n\")");

		setUp(fieldEntity, fp.string.slice(text));
		scope(exit) tearDown(fieldEntity);
		immutable aggregate = ecrs.context.getComponent!(doir.core.components.ast.Block)(fieldEntity.store, fieldEntity.root).related[12];
		immutable packed = fp.algorithms.randomBelow(random, 3) == 0, union_ = !packed && fp.algorithms.randomBelow(random, 3) == 0;
		if (packed || union_) assert(doir.core.builders.addFlags(fieldEntity.store, aggregate, packed ? doir.core.components.ast.Flags.Packed : doir.core.components.ast.Flags.Union), "add aggregate flag");
		// The model, written from S-Field's formulas.
		ulong offset = 0, end = 0, alignment = byteBits;
		ulong[fieldLimit] expected;
		foreach (i; 0 .. count) {
			immutable storedType = sizes[kinds[i]], firstType = alignments[kinds[i]];
			immutable width = packed ? storedType : (storedType + 7) / 8 * 8, fieldAlignment = packed ? 1 : (firstType > 8 ? firstType : 8);
			if (!union_) offset = (offset + fieldAlignment - 1) / fieldAlignment * fieldAlignment;
			expected[i] = union_ ? 0 : offset;
			if (union_) end = width > end ? width : end;
			else end = offset = offset + width;
			if (fieldAlignment > alignment) alignment = fieldAlignment;
		}
		immutable size = packed ? end : (end + alignment - 1) / alignment * alignment;
		const got = layoutOf(fieldEntity.evaluation, aggregate);
		assert(!got.isNull, "!got.isNull");
		assert(got.get == Layout(size, alignment), "got.get == Layout(size, alignment)");

		ulong[fieldLimit] offsets;
		assert(offsetsOf(fieldEntity.evaluation, aggregate, offsets[0 .. count]), "offsetsOf(f.evaluation, aggregate, offsets[0 .. count])");

		assert(offsets[0 .. count] == expected[0 .. count], "offsets[0 .. count] == expected[0 .. count]");

		assert(fp.dynarray.size(fieldEntity.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

	}
}

@system unittest { // PointerInformation distinguishes pointer, zero-length array, function_pointer, and vector (SIMD-Vector)
	Fixture fixture;
	setUp(fixture, "f32 : type = compiler.float_base_type(%32, %32)\n%32 : u = 32\n");
	scope(exit) tearDown(fixture);
	immutable scalar = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related[0];
	immutable former = ecrs.context.addEntity(fixture.store);
	immutable ptr = constructed(fixture.evaluation, former, fixture.root, scalar, 0, doir.core.components.ast.ReservedUnique.structural, Layout(64, 64), doir.core.components.types.PointerKind.pointer);
	immutable zeroArr = constructed(fixture.evaluation, former, fixture.root, scalar, 0, doir.core.components.ast.ReservedUnique.structural, Layout(0, 32), doir.core.components.types.PointerKind.array);
	immutable arr4 = constructed(fixture.evaluation, former, fixture.root, scalar, 4, doir.core.components.ast.ReservedUnique.structural, Layout(128, 32), doir.core.components.types.PointerKind.array);
	immutable vec3 = constructed(fixture.evaluation, former, fixture.root, scalar, 3, doir.core.components.ast.ReservedUnique.structural, vectorLayout(Layout(32, 32), 3), doir.core.components.types.PointerKind.vector);
	immutable vec4 = constructed(fixture.evaluation, former, fixture.root, scalar, 4, doir.core.components.ast.ReservedUnique.structural, vectorLayout(Layout(32, 32), 4), doir.core.components.types.PointerKind.vector);
	assert(ptr != zeroArr, "pointer and zero-length array are distinct");
	assert(!equivalent(fixture.evaluation, ptr, zeroArr), "pointer is not equivalent to array(T, 0)");
	assert(!equivalent(fixture.evaluation, arr4, vec4), "array(f32, 4) is not equivalent to vector(f32, 4)");
	assert((flagsAt(fixture.evaluation, vec3, doir.core.positions.end) & doir.core.components.ast.Flags.Vector) != 0, "vector carries Flags.Vector");
	const v3Layout = layoutOf(fixture.evaluation, vec3);
	assert(!v3Layout.isNull, "vec3<f32> layout succeeds");
	assert(v3Layout.get == Layout(96, 128), "vec3<f32> has size 96 bits and align 128 bits");
	assert(stride(v3Layout.get) == 128, "vec3<f32> has stride 128 bits");
}

@system unittest { // demand skips detached lowered IR entities so attribute inspection never comptime-folds lowered runtime statements
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);
	immutable root = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Block)(store, root);
	ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(store, root);
	immutable stmt = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, stmt) = doir.core.components.ast.Parent([root]);
	immutable provenanceStmt = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.lowering.LoweredFrom)(store, provenanceStmt) = doir.core.components.lowering.LoweredFrom([root], doir.core.components.lowering.RegionRole.statement);
	demand(evaluation, root);
	demand(evaluation, stmt);
	demand(evaluation, provenanceStmt);
	assert(doir.core.evaluation.stateOf(evaluation, root, doir.core.evaluation.Question.value) == doir.core.evaluation.State.unasked, "detached lowered root is not semantically evaluated");
	assert(doir.core.evaluation.stateOf(evaluation, stmt, doir.core.evaluation.Question.value) == doir.core.evaluation.State.unasked, "detached lowered child statement is not semantically evaluated");
	assert(doir.core.evaluation.stateOf(evaluation, provenanceStmt, doir.core.evaluation.Question.value) == doir.core.evaluation.State.unasked, "entity with LoweredFrom is not semantically evaluated");
}

@system unittest { // ABI-Ptr: function types and function_pointers carry direct AbiOverride in structural identity, while equivalentIgnoringAbi ignores only the outermost function ABI
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable i64Type = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, i64Type) = doir.core.components.ast.TypeDefinition(64, 64);

	static ecrs.registry.EntityId makeUnaryFnType(ref ecrs.context.Context context, ecrs.registry.EntityId paramType, ecrs.registry.EntityId retType) {
		immutable fnType = ecrs.context.addEntity(context);
		immutable paramEntity = ecrs.context.addEntity(context);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(context, fnType) = doir.core.components.ast.TypeDefinition(0, 8);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeOf)(context, paramEntity) = doir.core.components.ast.TypeOf([paramType]);
		auto inputs = ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(context, fnType);
		assert(fp.dynarray.pushBack(inputs.related, paramEntity), "adds function param");
		*ecrs.context.addComponent!(doir.core.components.ast.FunctionReturn)(context, fnType) = doir.core.components.ast.FunctionReturn([retType]);
		return fnType;
	}
	static ecrs.registry.EntityId makeFnPtrType(ref ecrs.context.Context context, ecrs.registry.EntityId pointeeFn) {
		immutable ptrType = ecrs.context.addEntity(context);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(context, ptrType) = doir.core.components.ast.TypeDefinition(64, 64);
		*ecrs.context.addComponent!(doir.core.components.types.PointerInformation)(context, ptrType) = doir.core.components.types.PointerInformation([pointeeFn], 0, doir.core.components.types.PointerKind.functionPointer);
		return ptrType;
	}

	immutable altAbi = ecrs.context.addEntity(store);
	immutable sysvAbi = ecrs.context.addEntity(store);
	immutable fnDefault = makeUnaryFnType(store, i64Type, i64Type);
	immutable fnAlt = makeUnaryFnType(store, i64Type, i64Type);
	immutable fnAltSecond = makeUnaryFnType(store, i64Type, i64Type);
	immutable ptrDefault = makeFnPtrType(store, fnDefault);
	immutable ptrAlt = makeFnPtrType(store, fnAlt);
	immutable ptrAltSecond = makeFnPtrType(store, fnAltSecond);

	assert(equivalent(evaluation, fnDefault, fnAlt), "matching default function types are equivalent");
	assert(equivalent(evaluation, ptrDefault, ptrAlt), "matching default function pointers are equivalent");

	*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, fnAlt) = doir.core.components.types.AbiOverride([altAbi]);
	*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, fnAltSecond) = doir.core.components.types.AbiOverride([altAbi]);
	assert(!equivalent(evaluation, fnDefault, fnAlt), "default vs alternate ABI function types are distinct");
	assert(!equivalent(evaluation, ptrDefault, ptrAlt), "default vs alternate ABI function_pointers are distinct");
	assert(equivalent(evaluation, fnAlt, fnAltSecond), "identical alternate ABI function types are equivalent");
	assert(equivalent(evaluation, ptrAlt, ptrAltSecond), "identical alternate ABI function_pointers are equivalent");
	assert(equivalentIgnoringAbi(evaluation, fnDefault, fnAlt), "equivalentIgnoringAbi accepts outermost ABI difference");

	// Nested callback pointer ABI differences are never ignored by equivalentIgnoringAbi.
	immutable outerDefaultCb = makeUnaryFnType(store, ptrDefault, i64Type);
	immutable outerAltCb = makeUnaryFnType(store, ptrAlt, i64Type);
	*ecrs.context.addComponent!(doir.core.components.types.AbiOverride)(store, outerAltCb) = doir.core.components.types.AbiOverride([sysvAbi]);
	assert(!equivalent(evaluation, outerDefaultCb, outerAltCb), "nested callback ABI difference rejects equivalent");
	assert(!equivalentIgnoringAbi(evaluation, outerDefaultCb, outerAltCb), "equivalentIgnoringAbi rejects nested callback ABI mismatch");
}
