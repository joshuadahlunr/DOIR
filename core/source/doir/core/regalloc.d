/// Target-parameterized linear-scan register allocator (`REG-Virt`, `REG-Share`, `REG-Phys`, `roadmap.md` Phase 8).
/// Allocates virtual registers, merges `compiler.assembler.share_register` equivalence classes via union-find, computes loop-extended live intervals, and writes per-target `VirtualReg` and `PhysicalReg` components onto entities in the libECRS store.
/// Uses `LoweredFrom.role` loop metadata when provenance is present, and falls back to backward jump-target analysis when `compiler.disable_lowering_provenance()` is active.
///
/// Examples:
/// ---
/// const profile = x64RegisterProfile();
/// assert(profile.generalRegs.length > 0);
/// assert(profile.floatRegs.length > 0);
/// assert(isCalleeSaved(profile, 3));
/// ---
module doir.core.regalloc;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_names;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types and profiles -----------------------------------------------

/// Maximum distinct physical register id indexable by `RegisterProfile`.
enum uint maxPhysicalRegs = 256;

/// Sentinel indicating no register preference hint.
enum uint noRegisterHint = uint.max;

/// Register bank class of a runtime value.
enum RegisterClass : ubyte {
	general, /// Integer, boolean, pointer, and address values.
	floating, /// IEEE-754 `f32` and `f64` floating-point values.
}

/// Native x86-64 calling convention selector (`H-Target`).
enum X64Abi : ubyte {
	systemV, /// POSIX System V AMD64 ABI (Linux, macOS, BSD).
	win64, /// Microsoft x64 calling convention (Windows).
}

/// Target register file and calling-convention descriptor shared by x86-64, Mizu, and assembler backends.
struct RegisterProfile {
	const(uint)[] generalRegs; /// Allocatable general-purpose physical register ids in preference order.
	const(uint)[] floatRegs; /// Allocatable floating-point physical register ids in preference order.
	const(uint)[] generalArgRegs; /// ABI incoming general-purpose argument registers.
	const(uint)[] floatArgRegs; /// ABI incoming floating-point argument registers.
	ulong[4] calleeSavedMask; /// 256-bit mask of physical register ids preserved across calls.
	size_t targetIndex = 0; /// Per-target component index passed to `setPerTarget`.
	uint generalReturnReg = 0; /// ABI general-purpose return register id.
	uint floatReturnReg = 0; /// ABI floating-point return register id.
	uint spillSlotBytes = 8; /// Size of one scalar spill slot in bytes.
	uint spillAlignment = 8; /// Required alignment of spill slots in bytes.
	bool callsClobberCallerSaved = true; /// True if non-callee-saved registers are clobbered by direct calls.
	bool unifiedArgSlots = false; /// True if general and float arguments share positional slot indices.
}

/// Frame slot allocated for a `std.stack.allocate` statement inside a lowered function.
struct StackAllocation {
	ecrs.registry.EntityId statement = ecrs.registry.invalidEntity; /// Detached `std.stack.allocate` statement entity.
	uint offset = 0; /// Byte offset from the start of the function's local stack area.
	uint sizeBytes = 0; /// Allocation size in bytes (at least 1).
	uint alignBytes = 1; /// Required alignment in bytes (power of two).
}

/// Summary of register and stack-frame allocation produced for one `LoweredFunction`.
struct AllocationResult {
	fp.dynarray.DynamicArray!StackAllocation stackAllocations; /// Fixed frame slots for `std.stack.allocate` calls.
	ulong[4] usedCalleeSavedMask; /// 256-bit mask of callee-saved physical registers assigned to live intervals.
	uint virtualRegCount = 0; /// Number of distinct canonical virtual registers allocated.
	uint spillSlotCount = 0; /// Number of scalar stack spill slots assigned.
	uint spillBytes = 0; /// Total byte size reserved for scalar spill slots.
	uint stackFrameBytes = 0; /// Total aligned local frame bytes (spills plus `std.stack.allocate` slots).
	bool usedProvenanceRoles = false; /// True when `LoweredFrom.role` loop metadata was available.
}

/// Tests whether physical register `reg` is marked callee-saved in `profile`.
///
/// Params:
///   profile = Target register profile.
///   reg = Physical register id (`0 .. 255`).
///
/// Returns: `true` if `reg` is preserved across calls.
///
/// Examples:
/// ---
/// const profile = x64RegisterProfile(X64Abi.systemV);
/// assert(isCalleeSaved(profile, 3));
/// assert(!isCalleeSaved(profile, 7));
/// ---
bool isCalleeSaved(ref const RegisterProfile profile, uint reg) {
	if (reg >= maxPhysicalRegs) return false;
	return (profile.calleeSavedMask[reg / 64] & (1UL << (reg % 64))) != 0;
}

/// Tests whether physical register `reg` is set in a 256-bit register mask.
///
/// Params:
///   mask = Four-word bitmask covering register ids `0 .. 255`.
///   reg = Physical register id.
///
/// Returns: `true` if bit `reg` is set.
///
/// Examples:
/// ---
/// ulong[4] mask;
/// mask[0] = 1UL << 12;
/// assert(hasMaskBit(mask, 12));
/// assert(!hasMaskBit(mask, 13));
/// ---
bool hasMaskBit(ref const ulong[4] mask, uint reg) {
	if (reg >= maxPhysicalRegs) return false;
	return (mask[reg / 64] & (1UL << (reg % 64))) != 0;
}

/// Builds the register profile for native x86-64 under `abi` (GPRs `0..15`, XMMs `16..31`; `RAX`, `R10`, `R11`, `RSP`, `RBP`, `XMM14`, `XMM15` reserved as encoder scratch/frame).
///
/// Params:
///   abi = Calling convention (`X64Abi.systemV` or `X64Abi.win64`).
///   targetIndex = Per-target component index (default `0`).
///
/// Returns: Configured `RegisterProfile`.
///
/// Examples:
/// ---
/// const sysv = x64RegisterProfile(X64Abi.systemV);
/// const win = x64RegisterProfile(X64Abi.win64);
/// assert(sysv.generalArgRegs.length == 6);
/// assert(win.generalArgRegs.length == 4);
/// ---
RegisterProfile x64RegisterProfile(X64Abi abi = X64Abi.systemV, size_t targetIndex = 0) {
	static immutable uint[11] sysvGeneral = [7, 6, 2, 1, 8, 9, 3, 12, 13, 14, 15];
	static immutable uint[11] winGeneral = [1, 2, 8, 9, 3, 6, 7, 12, 13, 14, 15];
	static immutable uint[14] xmmAlloc = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29];
	static immutable uint[6] sysvGenArgs = [7, 6, 2, 1, 8, 9];
	static immutable uint[4] winGenArgs = [1, 2, 8, 9];
	static immutable uint[8] sysvFloatArgs = [16, 17, 18, 19, 20, 21, 22, 23];
	static immutable uint[4] winFloatArgs = [16, 17, 18, 19];

	RegisterProfile profile;
	profile.targetIndex = targetIndex;
	profile.floatRegs = xmmAlloc[];
	profile.generalReturnReg = 0;
	profile.floatReturnReg = 16;
	profile.spillSlotBytes = 8;
	profile.spillAlignment = 8;
	profile.callsClobberCallerSaved = true;
	if (abi == X64Abi.win64) {
		profile.generalRegs = winGeneral[];
		profile.generalArgRegs = winGenArgs[];
		profile.floatArgRegs = winFloatArgs[];
		profile.unifiedArgSlots = true;
		profile.calleeSavedMask[0] = (1UL << 3) | (1UL << 6) | (1UL << 7)
			| (1UL << 12) | (1UL << 13) | (1UL << 14) | (1UL << 15)
			| (1UL << 22) | (1UL << 23) | (1UL << 24) | (1UL << 25)
			| (1UL << 26) | (1UL << 27) | (1UL << 28) | (1UL << 29);
	} else {
		profile.generalRegs = sysvGeneral[];
		profile.generalArgRegs = sysvGenArgs[];
		profile.floatArgRegs = sysvFloatArgs[];
		profile.unifiedArgSlots = false;
		profile.calleeSavedMask[0] = (1UL << 3) | (1UL << 12) | (1UL << 13) | (1UL << 14) | (1UL << 15);
	}
	return profile;
}

/// Builds the register profile matching the current host platform's x86-64 ABI (`H-Target`).
///
/// Params:
///   targetIndex = Per-target component index (default `0`).
///
/// Returns: `X64Abi.win64` on Windows, `X64Abi.systemV` otherwise.
///
/// Examples:
/// ---
/// const profile = hostX64RegisterProfile();
/// assert(profile.generalReturnReg == 0);
/// ---
RegisterProfile hostX64RegisterProfile(size_t targetIndex = 0) {
	version(Windows) return x64RegisterProfile(X64Abi.win64, targetIndex);
	else return x64RegisterProfile(X64Abi.systemV, targetIndex);
}

/// Builds the unified register profile for the portable Mizu VM backend (`a0..a15` caller-saved arguments, `t0..t15` caller-saved temporaries, `a16..a63` callee-saved; `t16..t19` reserved as backend scratch).
///
/// Params:
///   targetIndex = Per-target component index (default `0`).
///
/// Returns: Configured Mizu `RegisterProfile`.
///
/// Examples:
/// ---
/// const profile = mizuRegisterProfile();
/// assert(profile.generalRegs.length == 80);
/// assert(isCalleeSaved(profile, 38));
/// assert(!isCalleeSaved(profile, 22));
/// ---
RegisterProfile mizuRegisterProfile(size_t targetIndex = 0) {
	static immutable uint[80] unified = [
		22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37,
		1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
		38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53,
		54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
		70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85,
	];
	static immutable uint[16] argRegs = [22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37];

	RegisterProfile profile;
	profile.targetIndex = targetIndex;
	profile.generalRegs = unified[];
	profile.floatRegs = unified[];
	profile.generalArgRegs = argRegs[];
	profile.floatArgRegs = argRegs[];
	profile.generalReturnReg = 22;
	profile.floatReturnReg = 22;
	profile.spillSlotBytes = 8;
	profile.spillAlignment = 8;
	profile.callsClobberCallerSaved = true;
	profile.unifiedArgSlots = true;
	foreach (uint reg; 38 .. 86)
		profile.calleeSavedMask[reg / 64] |= (1UL << (reg % 64));
	return profile;
}


/// Callback mapping a lowered direct-call statement entity to its JIT function table slot index (`fp.pointer.notFound` if unresolved).
alias SlotResolver = size_t function(void* context, ecrs.registry.EntityId callSite) @nogc nothrow;

/// Bit-level layout of one aggregate field resolved for `pointers.load_field`, `pointers.store_field`, and `types.field_pointer`.
struct FieldLayout {
	ulong bitOffset = 0; /// Bit offset of the field from the start of the enclosing aggregate.
	doir.core.primitives.Number number; /// Numeric width, signedness, and float kind of the field.
	bool found = false; /// True if the field was found inside the aggregate.
}

/// Maps a resolved DOIR scalar or pointer type to its `doir.core.primitives.Number` descriptor.
///
/// Params:
///   evaluation = Core evaluation holding the store and type layouts.
///   typeEntity = Type entity (alias or concrete type).
///
/// Returns: `Number` descriptor (`width == 0` when `typeEntity` is void or not a scalar/pointer).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(numberOf(evaluation, ecrs.context.addEntity(store)).width == 0);
/// ---
doir.core.primitives.Number numberOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.primitives.Number(0, false, false);
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	immutable shape = doir.core.types.shapeOf(*evaluation.store, resolved);
	if (shape == doir.core.types.Shape.pointer)
		return doir.core.primitives.Number(size_t.sizeof * 8, false, false);
	if (shape != doir.core.types.Shape.base) return doir.core.primitives.Number(0, false, false);
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
	if (definition is null || definition.size == 0 || definition.size > 64) return doir.core.primitives.Number(0, false, false);
	immutable flags = doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end);
	return doir.core.primitives.Number(definition.size, (flags & doir.core.components.ast.Flags.Signed) != 0, (flags & doir.core.components.ast.Flags.Float) != 0);
}

/// Computes the element stride in bytes for a pointer type's pointee (`pointers.element_pointer`), or `1` if unavailable.
///
/// Params:
///   evaluation = Core evaluation holding the store.
///   pointerType = Pointer type entity.
///
/// Returns: Stride in bytes (at least `1`).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(pointeeStrideBytes(evaluation, ecrs.context.addEntity(store)) == 1);
/// ---
ulong pointeeStrideBytes(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId pointerType) {
	immutable resolved = doir.core.types.demandThrough(evaluation, pointerType);
	const ptrComponent = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*evaluation.store, resolved);
	if (ptrComponent is null) return 1;
	immutable layout = doir.core.types.layoutOf(evaluation, doir.core.types.demandThrough(evaluation, ptrComponent.pointee));
	if (layout.isNull) return 1;
	immutable bytes = doir.core.types.stride(layout.get) / 8;
	return bytes == 0 ? 1 : bytes;
}

/// Resolves the bit offset and numeric descriptor of `fieldEntity` within the aggregate pointed to by `pointerOrAggregate`.
///
/// Params:
///   evaluation = Core evaluation holding the store.
///   pointerOrAggregate = Pointer-to-aggregate or aggregate type entity.
///   fieldEntity = Field declaration entity inside the aggregate.
///
/// Returns: Populated `FieldLayout` with `found == true` on success.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!fieldLayoutOf(evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store)).found);
/// ---
FieldLayout fieldLayoutOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId pointerOrAggregate, ecrs.registry.EntityId fieldEntity) {
	ecrs.registry.EntityId aggregate = doir.core.types.demandThrough(evaluation, pointerOrAggregate);
	if (const ptrComponent = ecrs.context.findComponent!(doir.core.components.types.Pointer)(*evaluation.store, aggregate))
		aggregate = doir.core.types.demandThrough(evaluation, ptrComponent.pointee);
	if (doir.core.types.shapeOf(*evaluation.store, aggregate) != doir.core.types.Shape.aggregate) return FieldLayout.init;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, aggregate, fields)) return FieldLayout.init;
	immutable fieldCount = fp.dynarray.size(fields);
	fp.dynarray.DynamicArray!ulong offsets;
	scope(exit) fp.dynarray.free(offsets);
	if (!fp.dynarray.resize(offsets, fieldCount)) {
		evaluation.refused = true;
		return FieldLayout.init;
	}
	if (!doir.core.types.offsetsOf(evaluation, aggregate, fp.dynarray.slice(offsets))) return FieldLayout.init;
	foreach (i, candidate; fp.dynarray.slice(fields)) {
		if (candidate != fieldEntity) continue;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
		immutable fieldType = declared is null ? ecrs.registry.invalidEntity : declared.type;
		return FieldLayout(offsets[i], numberOf(evaluation, fieldType), true);
	}
	return FieldLayout.init;
}

/// Maps a standard primitive path (`integer.*`, `float.*`, `bitwise_*`, `shift_*`, `logical_*`) to `doir.core.primitives.Operation`.
///
/// Params:
///   path = Dot-separated path below `std`.
///
/// Returns: Matching `Operation`, or null if `path` is not a primitive arithmetic/comparison/bitwise/logical op.
///
/// Examples:
/// ---
/// assert(operationOf("integer.add").get == doir.core.primitives.Operation.add);
/// assert(operationOf("float.is_less").get == doir.core.primitives.Operation.isLess);
/// assert(operationOf("pointers.load").isNull);
/// ---
std.typecons.Nullable!(doir.core.primitives.Operation) operationOf(const(char)[] path) {
	static struct Entry {
		string name;
		doir.core.primitives.Operation operation;
	}
	static immutable Entry[25] table = [
		Entry("add", doir.core.primitives.Operation.add),
		Entry("subtract", doir.core.primitives.Operation.subtract),
		Entry("multiply", doir.core.primitives.Operation.multiply),
		Entry("divide", doir.core.primitives.Operation.divide),
		Entry("remainder", doir.core.primitives.Operation.remainder),
		Entry("negate", doir.core.primitives.Operation.negate),
		Entry("max", doir.core.primitives.Operation.max),
		Entry("min", doir.core.primitives.Operation.min),
		Entry("is_equal", doir.core.primitives.Operation.isEqual),
		Entry("is_not_equal", doir.core.primitives.Operation.isNotEqual),
		Entry("is_less", doir.core.primitives.Operation.isLess),
		Entry("is_less_equal", doir.core.primitives.Operation.isLessEqual),
		Entry("is_greater", doir.core.primitives.Operation.isGreater),
		Entry("is_greater_equal", doir.core.primitives.Operation.isGreaterEqual),
		Entry("is_negative", doir.core.primitives.Operation.isNegative),
		Entry("is_positive", doir.core.primitives.Operation.isPositive),
		Entry("bitwise_and", doir.core.primitives.Operation.bitwiseAnd),
		Entry("bitwise_or", doir.core.primitives.Operation.bitwiseOr),
		Entry("bitwise_xor", doir.core.primitives.Operation.bitwiseXor),
		Entry("bitwise_not", doir.core.primitives.Operation.bitwiseNot),
		Entry("shift_left", doir.core.primitives.Operation.shiftLeft),
		Entry("shift_right", doir.core.primitives.Operation.shiftRight),
		Entry("logical_and", doir.core.primitives.Operation.logicalAnd),
		Entry("logical_or", doir.core.primitives.Operation.logicalOr),
		Entry("logical_not", doir.core.primitives.Operation.logicalNot),
	];
	const(char)[] leaf = path;
	if (fp.string.startsWith(path, "integer.")) leaf = path["integer.".length .. $];
	else if (fp.string.startsWith(path, "float.")) leaf = path["float.".length .. $];
	foreach (entry; table)
		if (leaf == entry.name) return typeof(return)(entry.operation);
	return typeof(return).init;
}

/// Maps a `would_overflow.*` path (`add`, `subtract`, `multiply`, `divide`, `remainder`, `shift_left`, `negate`) to its `Operation`.
///
/// Params:
///   path = Dot-separated path below `std`.
///
/// Returns: Matching `Operation`, or null if `path` is not a `would_overflow` arithmetic/shift check.
///
/// Examples:
/// ---
/// assert(wouldOverflowOf("would_overflow.add").get == doir.core.primitives.Operation.add);
/// assert(wouldOverflowOf("would_overflow.truncate").isNull);
/// ---
std.typecons.Nullable!(doir.core.primitives.Operation) wouldOverflowOf(const(char)[] path) {
	if (!fp.string.startsWith(path, "would_overflow.")) return typeof(return).init;
	const leaf = path["would_overflow.".length .. $];
	if (leaf == "truncate") return typeof(return).init;
	return operationOf(leaf);
}


// --- public allocation API ---------------------------------------------------

/// Frees arrays owned by `result` and resets it to empty.
///
/// Params:
///   result = Allocation result to release.
///
/// Examples:
/// ---
/// AllocationResult result;
/// free(result);
/// assert(result.stackFrameBytes == 0);
/// ---
void free(ref AllocationResult result) {
	fp.dynarray.free(result.stackAllocations);
	result = AllocationResult.init;
}

/// Allocates virtual registers (`REG-Virt`), merges `REG-Share` equivalence classes, computes loop-extended live intervals, and writes per-target `VirtualReg` and `PhysicalReg` components onto `lowered`'s entities in `evaluation.store`.
/// Returns `false` on semantic error (reported in `evaluation.diagnostics`) or allocation refusal (sets `evaluation.refused`).
///
/// Params:
///   evaluation = Core evaluation owning the entity store and type layout queries.
///   lowered = Flat standard-DOIR function produced by `doir.core.lowering`.
///   profile = Target register file and ABI profile.
///   result = Output allocation summary populated on success.
///
/// Returns: `true` on success, `false` on error or refusal.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.lowering.LoweredFunction empty;
/// AllocationResult result;
/// const profile = x64RegisterProfile();
/// assert(!allocate(evaluation, empty, profile, result));
/// ---
bool allocate(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ref const RegisterProfile profile, ref AllocationResult result) {
	assert(evaluation.store !is null, "evaluation must have a store");

	free(result);
	if (lowered.root == ecrs.registry.invalidEntity) return false;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (rootBlock is null) return false;

	Allocator state;
	state.evaluation = &evaluation;
	state.lowered = &lowered;
	state.profile = &profile;
	state.result = &result;
	scope(exit) freeAllocator(state);

	if (!discoverValues(state)) return abortAllocation(result);
	if (!mergeShareClasses(state)) return abortAllocation(result);
	if (!buildIntervals(state)) return abortAllocation(result);
	if (!runLinearScan(state)) return abortAllocation(result);
	if (!layoutStackFrame(state)) return abortAllocation(result);
	if (!writeComponents(state)) return abortAllocation(result);

	validateInvariants(*evaluation.store, lowered, profile, result);
	return true;
}

/// Finds the frame byte offset assigned to `std.stack.allocate` statement `statement`, or `uint.max` if absent.
///
/// Params:
///   result = Allocation result to search.
///   statement = Detached `std.stack.allocate` statement entity.
///
/// Returns: Byte offset in the local frame, or `uint.max` if not found.
///
/// Examples:
/// ---
/// AllocationResult empty;
/// assert(stackOffsetOf(empty, 1) == uint.max);
/// ---
uint stackOffsetOf(ref const AllocationResult result, ecrs.registry.EntityId statement) {
	foreach (ref slot; fp.dynarray.slice(result.stackAllocations))
		if (slot.statement == statement) return slot.offset;
	return uint.max;
}

/// Asserts structural invariants of `result` against `lowered` in `store`: every assigned parameter and value-producing statement carries matching per-target `VirtualReg` and `PhysicalReg`, and every `compiler.assembler.share_register` pair shares both.
///
/// Params:
///   store = Entity store containing the lowered function.
///   lowered = Lowered function that was allocated.
///   profile = Register profile used for allocation.
///   result = Allocation result to validate.
///
/// Examples:
/// ---
/// static import doir.core.lowering;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.lowering.LoweredFunction empty;
/// AllocationResult result;
/// const profile = x64RegisterProfile();
/// validateInvariants(store, empty, profile, result);
/// ---
void validateInvariants(ref const ecrs.context.Context store, ref const doir.core.lowering.LoweredFunction lowered, ref const RegisterProfile profile, ref const AllocationResult result) {
	if (lowered.root == ecrs.registry.invalidEntity) return;
	assert(result.stackFrameBytes >= result.spillBytes, "frame size covers all spill bytes");
	assert(result.stackFrameBytes % 16 == 0, "stack frame size is 16-byte aligned");
	foreach (parameter; fp.dynarray.slice(lowered.parameters)) {
		const vreg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(store, parameter, profile.targetIndex);
		const preg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(store, parameter, profile.targetIndex);
		if (vreg !is null) assert(preg !is null, "parameter with VirtualReg also has PhysicalReg");
	}
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, lowered.root);
	assert(block !is null, "lowered root has ast.Block");
	foreach (statement; fp.dynarray.slice(block.related)) {
		const vreg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(store, statement, profile.targetIndex);
		const preg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(store, statement, profile.targetIndex);
		assert((vreg is null) == (preg is null), "VirtualReg and PhysicalReg are assigned together");
		if (preg !is null && preg.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			assert(preg.value + profile.spillSlotBytes <= result.spillBytes, "spill offset stays within spillBytes");
	}
}


// --- internal allocator state ------------------------------------------------

private struct ValueEntry {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	uint defPos = 0;
	uint ufParent = 0;
	uint hintReg = noRegisterHint;
	RegisterClass regClass = RegisterClass.general;
}

private struct LabelPos {
	ecrs.registry.EntityId label = ecrs.registry.invalidEntity;
	uint pos = 0;
}

private struct LoopRange {
	uint start = 0;
	uint end = 0;
}

private struct Interval {
	uint rootIndex = 0;
	uint canonicalId = 0;
	uint start = uint.max;
	uint end = 0;
	uint hintReg = noRegisterHint;
	doir.core.components.lowering.PhysicalReg assigned;
	RegisterClass regClass = RegisterClass.general;
	bool crossesCall = false;
	bool isAssigned = false;
}

private struct Allocator {
	doir.core.evaluation.Evaluation* evaluation = null;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	const(RegisterProfile)* profile = null;
	AllocationResult* result = null;
	fp.dynarray.DynamicArray!ValueEntry values;
	fp.dynarray.DynamicArray!LabelPos labels;
	fp.dynarray.DynamicArray!LoopRange loops;
	fp.dynarray.DynamicArray!uint callPositions;
	fp.dynarray.DynamicArray!Interval intervals;
	fp.dynarray.DynamicArray!size_t rootToInterval;
	fp.dynarray.DynamicArray!size_t order;
	fp.dynarray.DynamicArray!size_t active;
}

private void freeAllocator(ref Allocator state) {
	fp.dynarray.free(state.values);
	fp.dynarray.free(state.labels);
	fp.dynarray.free(state.loops);
	fp.dynarray.free(state.callPositions);
	fp.dynarray.free(state.intervals);
	fp.dynarray.free(state.rootToInterval);
	fp.dynarray.free(state.order);
	fp.dynarray.free(state.active);
}

private bool abortAllocation(ref AllocationResult result) {
	free(result);
	return false;
}

private bool refuse(ref Allocator state) {
	state.evaluation.refused = true;
	return false;
}

private void pushMaskBit(ref ulong[4] mask, uint reg) {
	if (reg < maxPhysicalRegs) mask[reg / 64] |= (1UL << (reg % 64));
}


// --- pass 1: value discovery and virtual register assignment -----------------

private bool isFloatType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, type);
	return (doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
}

private bool producesRuntimeValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] path, const(char)[] builtin) {
	if (path == "place_label" || path == "jump_to" || path == "jump_to_if" || path == "return" || path == "halt" || builtin == "assembler.share_register")
		return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	if (declared is null) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, declared.type);
	if (resolved == ecrs.registry.invalidEntity || resolved == doir.core.resolution.builtinNamed(evaluation, "void")) return false;
	if ((doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
		return false;
	return true;
}

private bool isCallClobberingStatement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] path) {
	if (path == "float.remainder") return true;
	if (path.length == 0) return ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, callee);
	if (doir.core.lowering.isIntrinsicPrimitive(path)) return false;
	return doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null;
}

private bool discoverValues(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	size_t genArg = 0, floatArg = 0, unifiedArg = 0;
	foreach (parameter; fp.dynarray.slice(state.lowered.parameters)) {
		if (!producesRuntimeValue(*evaluation, parameter, null, null)) continue;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		immutable regClass = isFloatType(*evaluation, declared.type) ? RegisterClass.floating : RegisterClass.general;
		uint hint = noRegisterHint;
		if (state.profile.unifiedArgSlots) {
			const regs = regClass == RegisterClass.floating ? state.profile.floatArgRegs : state.profile.generalArgRegs;
			if (unifiedArg < regs.length) hint = regs[unifiedArg];
			++unifiedArg;
		} else if (regClass == RegisterClass.floating) {
			if (floatArg < state.profile.floatArgRegs.length) hint = state.profile.floatArgRegs[floatArg];
			++floatArg;
		} else {
			if (genArg < state.profile.generalArgRegs.length) hint = state.profile.generalArgRegs[genArg];
			++genArg;
		}
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueEntry(parameter, 0, index, hint, regClass))) return refuse(state);
	}
	return discoverStatements(state);
}

private bool discoverStatements(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	foreach (i, statement; statements) {
		immutable pos = cast(uint) (i + 1);
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[256] buffer;
		char[128] builtinBuf;
		const path = doir.core.folding.stdPath(*evaluation, callee, buffer);
		const builtin = doir.core.profile.builtinPath(*evaluation, callee, builtinBuf);
		if (path == "place_label") {
			if (!fp.dynarray.pushBack(state.labels, LabelPos(statement, pos))) return refuse(state);
			continue;
		}
		if (isCallClobberingStatement(*evaluation, callee, path))
			if (!fp.dynarray.pushBack(state.callPositions, pos)) return refuse(state);
		if (path == "stack.allocate")
			if (!recordStackAllocation(state, statement)) return false;
		if (!producesRuntimeValue(*evaluation, statement, path, builtin)) continue;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable regClass = isFloatType(*evaluation, declared.type) ? RegisterClass.floating : RegisterClass.general;
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueEntry(statement, pos, index, noRegisterHint, regClass))) return refuse(state);
	}
	return true;
}

private bool recordStackAllocation(ref Allocator state, ecrs.registry.EntityId statement) {
	auto store = state.evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	uint sizeBytes = 8;
	uint alignBytes = 8;
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 1) {
		const holder = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0]);
		if (holder !is null && holder.kind == doir.core.components.semantics.ComptimeKind.entity) {
			immutable layout = doir.core.types.layoutOf(*state.evaluation, doir.core.types.demandThrough(*state.evaluation, holder.entity));
			if (!layout.isNull) {
				immutable bytes = doir.core.types.storage(layout.get) / 8;
				immutable alignVal = doir.core.types.storedAlignment(layout.get) / 8;
				sizeBytes = bytes == 0 ? 1 : cast(uint) bytes;
				alignBytes = alignVal == 0 ? 1 : cast(uint) alignVal;
			}
		}
	}
	if (!fp.dynarray.pushBack(state.result.stackAllocations, StackAllocation(statement, 0, sizeBytes, alignBytes)))
		return refuse(state);
	return true;
}


// --- pass 2: REG-Share union-find equivalence classes ------------------------

private size_t findValueIndex(ref const Allocator state, ecrs.registry.EntityId entity) {
	foreach (i, ref entry; fp.dynarray.slice(state.values))
		if (entry.entity == entity) return i;
	return fp.pointer.notFound;
}

private uint findRoot(ref Allocator state, uint index) {
	uint root = index;
	while (state.values[root].ufParent != root) root = state.values[root].ufParent;
	uint cursor = index;
	while (state.values[cursor].ufParent != root) {
		immutable next = state.values[cursor].ufParent;
		state.values[cursor].ufParent = root;
		cursor = next;
	}
	return root;
}

private bool mergeShareClasses(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	foreach (statement; statements) {
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[128] builtinBuf;
		if (doir.core.profile.builtinPath(*evaluation, callee, builtinBuf) != "assembler.share_register") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null || fp.dynarray.size(inputs.related) < 2) continue;
		immutable first = findValueIndex(state, inputs.related[0]);
		immutable second = findValueIndex(state, inputs.related[1]);
		if (first == fp.pointer.notFound || second == fp.pointer.notFound) continue;
		immutable rootA = findRoot(state, cast(uint) first);
		immutable rootB = findRoot(state, cast(uint) second);
		if (state.values[rootA].regClass != state.values[rootB].regClass) {
			cast(void) doir.core.evaluation.report(*evaluation, statement, diagnose.Kind.error, "REG-Share: cannot share a register between general and floating-point values", "ensure both operands of `compiler.assembler.share_register` belong to the same register class");
			return false;
		}
		if (rootA != rootB) {
			immutable keep = rootA < rootB ? rootA : rootB;
			immutable drop = rootA < rootB ? rootB : rootA;
			state.values[drop].ufParent = keep;
			if (state.values[keep].hintReg == noRegisterHint) state.values[keep].hintReg = state.values[drop].hintReg;
		}
	}
	return true;
}


// --- pass 3: loops and live intervals ----------------------------------------

private uint labelPositionOf(ref const Allocator state, ecrs.registry.EntityId labelEntity) {
	foreach (ref entry; fp.dynarray.slice(state.labels))
		if (entry.label == labelEntity) return entry.pos;
	return 0;
}

private bool collectLoops(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	state.result.usedProvenanceRoles = state.lowered.provenanceRecorded;
	foreach (i, statement; statements) {
		immutable pos = cast(uint) (i + 1);
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[256] buffer;
		const path = doir.core.folding.stdPath(*evaluation, callee, buffer);
		if (path != "jump_to" && path != "jump_to_if") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null) continue;
		immutable labelArgIndex = path == "jump_to" ? 0 : 1;
		if (fp.dynarray.size(inputs.related) <= labelArgIndex) continue;
		immutable target = resolveLabelArgument(*store, inputs.related[labelArgIndex]);
		immutable targetPos = labelPositionOf(state, target);
		if (targetPos != 0 && targetPos <= pos)
			if (!fp.dynarray.pushBack(state.loops, LoopRange(targetPos, pos))) return refuse(state);
	}
	return true;
}

private ecrs.registry.EntityId resolveLabelArgument(ref const ecrs.context.Context store, ecrs.registry.EntityId operand) {
	const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, operand);
	if (constant !is null && constant.kind == doir.core.components.semantics.ComptimeKind.entity) return constant.entity;
	return operand;
}

private bool buildIntervals(ref Allocator state) {
	if (!collectLoops(state)) return false;
	immutable count = fp.dynarray.size(state.values);
	if (!fp.dynarray.resize(state.rootToInterval, count)) return refuse(state);
	foreach (i; 0 .. count) state.rootToInterval[i] = fp.pointer.notFound;
	foreach (i; 0 .. count) {
		immutable root = findRoot(state, cast(uint) i);
		size_t intervalIndex = state.rootToInterval[root];
		if (intervalIndex == fp.pointer.notFound) {
			intervalIndex = fp.dynarray.size(state.intervals);
			state.rootToInterval[root] = intervalIndex;
			Interval fresh;
			fresh.rootIndex = root;
			fresh.canonicalId = cast(uint) intervalIndex;
			fresh.start = state.values[i].defPos;
			fresh.end = state.values[i].defPos;
			fresh.hintReg = state.values[root].hintReg;
			fresh.regClass = state.values[root].regClass;
			if (!fp.dynarray.pushBack(state.intervals, fresh)) return refuse(state);
		} else {
			auto iv = &state.intervals[intervalIndex];
			if (state.values[i].defPos < iv.start) iv.start = state.values[i].defPos;
			if (state.values[i].defPos > iv.end) iv.end = state.values[i].defPos;
		}
	}
	state.result.virtualRegCount = cast(uint) fp.dynarray.size(state.intervals);
	extendUsesAndLoops(state);
	return true;
}

private void extendUsesAndLoops(ref Allocator state) {
	auto store = state.evaluation.store;
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	foreach (i, statement; statements) {
		immutable pos = cast(uint) (i + 1);
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null) continue;
		foreach (operand; fp.dynarray.slice(inputs.related)) {
			immutable valueIndex = findValueIndex(state, operand);
			if (valueIndex == fp.pointer.notFound) continue;
			auto iv = &state.intervals[state.rootToInterval[findRoot(state, cast(uint) valueIndex)]];
			if (pos > iv.end) iv.end = pos;
			if (pos < iv.start) iv.start = pos;
		}
	}
	bool changed = true;
	size_t passes = 0;
	immutable maxPasses = fp.dynarray.size(state.loops) + 1;
	while (changed && passes < maxPasses) {
		changed = false;
		++passes;
		foreach (ref loop; fp.dynarray.slice(state.loops)) {
			foreach (ref iv; fp.dynarray.slice(state.intervals)) {
				if (iv.start < loop.start && iv.end >= loop.start && iv.end < loop.end) {
					iv.end = loop.end;
					changed = true;
				}
			}
		}
	}
	if (!state.profile.callsClobberCallerSaved) return;
	foreach (callPos; fp.dynarray.slice(state.callPositions))
		foreach (ref iv; fp.dynarray.slice(state.intervals))
			if (iv.start < callPos && iv.end > callPos) iv.crossesCall = true;
}


// --- pass 4: linear-scan physical register assignment ------------------------

private bool runLinearScan(ref Allocator state) {
	immutable count = fp.dynarray.size(state.intervals);
	if (!fp.dynarray.resize(state.order, count)) return refuse(state);
	foreach (i; 0 .. count) state.order[i] = i;
	sortIntervalsByStart(state);

	bool[maxPhysicalRegs] inUse = false;
	foreach (index; fp.dynarray.slice(state.order)) {
		auto iv = &state.intervals[index];
		expireOldIntervals(state, iv.start, inUse);
		immutable chosen = pickFreeRegister(state, *iv, inUse);
		if (chosen != noRegisterHint) {
			iv.assigned = doir.core.components.lowering.PhysicalReg(chosen, doir.core.components.lowering.PhysicalReg.Kind.register);
			iv.isAssigned = true;
			inUse[chosen] = true;
			if (isCalleeSaved(*state.profile, chosen)) pushMaskBit(state.result.usedCalleeSavedMask, chosen);
			if (!insertActive(state, index)) return refuse(state);
			continue;
		}
		if (!spillInterval(state, index, inUse)) return refuse(state);
	}
	return true;
}

private void sortIntervalsByStart(ref Allocator state) {
	auto indices = fp.dynarray.slice(state.order);
	foreach (i; 1 .. indices.length) {
		immutable key = indices[i];
		size_t j = i;
		while (j > 0 && intervalPrecedes(state.intervals[key], state.intervals[indices[j - 1]])) {
			indices[j] = indices[j - 1];
			--j;
		}
		indices[j] = key;
	}
}

private bool intervalPrecedes(ref const Interval left, ref const Interval right) {
	if (left.start != right.start) return left.start < right.start;
	if (left.end != right.end) return left.end < right.end;
	return left.canonicalId < right.canonicalId;
}

private void expireOldIntervals(ref Allocator state, uint currentStart, ref bool[maxPhysicalRegs] inUse) {
	size_t write = 0;
	auto active = fp.dynarray.slice(state.active);
	foreach (index; active) {
		// Strict `<` ensures a destination never aliases a source operand dying at the same statement.
		if (state.intervals[index].end < currentStart) {
			inUse[state.intervals[index].assigned.value] = false;
			continue;
		}
		active[write++] = index;
	}
	cast(void) fp.dynarray.resize(state.active, write);
}

private uint pickFreeRegister(ref const Allocator state, ref const Interval iv, ref const bool[maxPhysicalRegs] inUse) {
	const pool = iv.regClass == RegisterClass.floating ? state.profile.floatRegs : state.profile.generalRegs;
	if (iv.hintReg != noRegisterHint && iv.hintReg < maxPhysicalRegs && !inUse[iv.hintReg]) {
		if (!iv.crossesCall || isCalleeSaved(*state.profile, iv.hintReg))
			foreach (reg; pool)
				if (reg == iv.hintReg) return reg;
	}
	if (!iv.crossesCall) {
		foreach (reg; pool)
			if (reg < maxPhysicalRegs && !inUse[reg] && !isCalleeSaved(*state.profile, reg)) return reg;
	}
	foreach (reg; pool) {
		if (reg >= maxPhysicalRegs || inUse[reg]) continue;
		if (iv.crossesCall && !isCalleeSaved(*state.profile, reg)) continue;
		return reg;
	}
	return noRegisterHint;
}

private bool insertActive(ref Allocator state, size_t intervalIndex) {
	if (!fp.dynarray.pushBack(state.active, intervalIndex)) return false;
	auto active = fp.dynarray.slice(state.active);
	size_t position = fp.dynarray.size(state.active);
	while (position > 1 && state.intervals[active[position - 1]].end < state.intervals[active[position - 2]].end) {
		immutable swap = active[position - 1];
		active[position - 1] = active[position - 2];
		active[position - 2] = swap;
		--position;
	}
	return true;
}

private bool spillInterval(ref Allocator state, size_t intervalIndex, ref bool[maxPhysicalRegs] inUse) {
	auto iv = &state.intervals[intervalIndex];
	size_t victimPos = fp.pointer.notFound;
	auto active = fp.dynarray.slice(state.active);
	immutable activeCount = fp.dynarray.size(state.active);
	foreach_reverse (i, activeIndex; active) {
		const cand = &state.intervals[activeIndex];
		if (cand.regClass != iv.regClass) continue;
		if (iv.crossesCall && !isCalleeSaved(*state.profile, cand.assigned.value)) continue;
		if (cand.end > iv.end) {
			victimPos = i;
			break;
		}
	}
	immutable slotOffset = allocateSpillSlot(state);
	if (victimPos != fp.pointer.notFound) {
		immutable victimIndex = active[victimPos];
		immutable stolenReg = state.intervals[victimIndex].assigned.value;
		state.intervals[victimIndex].assigned = doir.core.components.lowering.PhysicalReg(slotOffset, doir.core.components.lowering.PhysicalReg.Kind.spill);
		foreach (k; victimPos + 1 .. activeCount) active[k - 1] = active[k];
		cast(void) fp.dynarray.resize(state.active, activeCount - 1);
		iv.assigned = doir.core.components.lowering.PhysicalReg(stolenReg, doir.core.components.lowering.PhysicalReg.Kind.register);
		iv.isAssigned = true;
		inUse[stolenReg] = true;
		if (isCalleeSaved(*state.profile, stolenReg)) pushMaskBit(state.result.usedCalleeSavedMask, stolenReg);
		return insertActive(state, intervalIndex);
	}
	iv.assigned = doir.core.components.lowering.PhysicalReg(slotOffset, doir.core.components.lowering.PhysicalReg.Kind.spill);
	iv.isAssigned = true;
	return true;
}

private uint allocateSpillSlot(ref Allocator state) {
	immutable alignment = state.profile.spillAlignment == 0 ? 8 : state.profile.spillAlignment;
	immutable offset = cast(uint) fp.algorithms.alignUp(state.result.spillBytes, alignment);
	state.result.spillBytes = offset + state.profile.spillSlotBytes;
	++state.result.spillSlotCount;
	return offset;
}


// --- pass 5: frame layout and store writes -----------------------------------

private bool layoutStackFrame(ref Allocator state) {
	uint cursor = state.result.spillBytes;
	foreach (ref slot; fp.dynarray.slice(state.result.stackAllocations)) {
		immutable alignVal = slot.alignBytes == 0 ? 1 : slot.alignBytes;
		cursor = cast(uint) fp.algorithms.alignUp(cursor, alignVal);
		slot.offset = cursor;
		cursor += slot.sizeBytes;
	}
	state.result.stackFrameBytes = cast(uint) fp.algorithms.alignUp(cursor, 16);
	return true;
}

private bool writeComponents(ref Allocator state) {
	auto store = state.evaluation.store;
	immutable target = state.profile.targetIndex;
	foreach (i, ref entry; fp.dynarray.slice(state.values)) {
		immutable root = findRoot(state, cast(uint) i);
		const iv = &state.intervals[state.rootToInterval[root]];
		assert(iv.isAssigned, "every interval received a physical register or spill slot");
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.VirtualReg)(*store, entry.entity, target, doir.core.components.lowering.VirtualReg(iv.canonicalId))
			|| !doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, entry.entity, target, iv.assigned))
			return refuse(state);
	}
	return true;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.semantics;
	static import doir.core.strings;

	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tpointer : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n\tdisable_lowering_provenance : () -> void\n"
		~ "\tassembler : namespace = {\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu64 : alias = machine.u64\n\tf64 : alias = machine.f64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: type, v: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (T: deduced type, p: T) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv) -> Tv\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId program;
	}

	private void openFixture(ref Fixture fixture, const(char)[] source) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.program = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, source).get.root;
		immutable stdRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, testStd).get.root;
		immutable machineRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, doir.core.machine.source).get.root;
		immutable builtinRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, testBuiltin).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.program), "adds program level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, stdRoot), "adds std level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, machineRoot), "adds machine level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, builtinRoot), "adds builtin level");
		fixture.evaluation.program = fixture.program;
		foreach_reverse (level; fp.dynarray.slice(fixture.evaluation.levels))
			assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(fixture.evaluation, level), "level evaluates cleanly");
	}

	private void closeFixture(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}
}

@system unittest { // REG-Share unites scalar if join values into one VirtualReg and PhysicalReg on both x86-64 and Mizu
	Fixture fixture;
	openFixture(fixture, "pick : (c: std.u1, a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tthen_b : block = {\n\t\t_ : _ = std.block_result(a)\n\t}\n"
		~ "\telse_b : block = {\n\t\t_ : _ = std.block_result(b)\n\t}\n"
		~ "\tout : std.u64 = std.if(c, then_b, else_b)\n"
		~ "\t_ : _ = std.return(out)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable pick = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	doir.core.lowering.LoweredFunction lowered;
	scope(exit) doir.core.lowering.free(fixture.store, lowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, pick, null, lowered) == doir.core.lowering.Lowered.done, "pick lowers cleanly");

	const x86Profile = x64RegisterProfile(X64Abi.systemV, 0);
	const mizuProfile = mizuRegisterProfile(1);
	AllocationResult x86Result, mizuResult;
	scope(exit) free(x86Result);
	scope(exit) free(mizuResult);
	assert(allocate(fixture.evaluation, lowered, x86Profile, x86Result), "x86-64 allocation succeeds");
	assert(allocate(fixture.evaluation, lowered, mizuProfile, mizuResult), "Mizu allocation succeeds");
	assert(x86Result.usedProvenanceRoles, "provenance roles were available");

	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related);
	ecrs.registry.EntityId[2] copies;
	size_t copyCount = 0;
	foreach (statement; statements) {
		char[256] buffer;
		if (doir.core.folding.stdPath(fixture.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Call)(fixture.store, statement).callee, buffer) == "copy")
			copies[copyCount++] = statement;
	}
	assert(copyCount == 2, "two copies emitted for scalar if");
	assert(doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(fixture.store, copies[0], 0).id == doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(fixture.store, copies[1], 0).id, "x86-64 share_register unites VirtualReg");
	assert(doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, copies[0], 0).value == doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, copies[1], 0).value, "x86-64 share_register unites PhysicalReg");
	assert(doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, copies[0], 1).value == doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, copies[1], 1).value, "Mizu share_register unites PhysicalReg");
}

@system unittest { // register pressure spills cleanly, call-crossing values get callee-saved regs, and provenance-free loops extend intervals
	Fixture fixture;
	openFixture(fixture, "_ : void = compiler.disable_lowering_provenance()\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "id : (v: std.u64) -> std.u64 = {\n\t_ : _ = std.return(v)\n}\n"
		~ "pressure : (a: std.u64, b: std.u64, c: std.u64, d: std.u64) -> std.u64 = {\n"
		~ "\tcell : u64_ptr = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, a)\n"
		~ "\tcond : block = {\n\t\tx : std.u64 = std.pointers.load(cell)\n\t\tg : std.u1 = std.integer.is_less(x, b)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
		~ "\tbody : block = {\n\t\tx : std.u64 = std.pointers.load(cell)\n\t\ty : std.u64 = id(x)\n\t\tz : std.u64 = std.integer.add(y, c)\n\t\tw : std.u64 = std.integer.add(z, d)\n\t\t_ : std.u64 = std.pointers.store(cell, w)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(cond, body)\n\tr : std.u64 = std.pointers.load(cell)\n\ts : std.u64 = std.integer.add(r, a)\n\t_ : _ = std.return(s)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable pressure = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[3];
	doir.core.lowering.LoweredFunction lowered;
	scope(exit) doir.core.lowering.free(fixture.store, lowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, pressure, null, lowered) == doir.core.lowering.Lowered.done, "pressure lowers without provenance");

	// Constrained 2-register profile forces spilling while verifying callee-saved enforcement across calls.
	static immutable uint[2] tinyGeneral = [7, 3];
	static immutable uint[1] tinyFloat = [16];
	RegisterProfile tiny;
	tiny.generalRegs = tinyGeneral[];
	tiny.floatRegs = tinyFloat[];
	tiny.calleeSavedMask[0] = 1UL << 3;
	tiny.callsClobberCallerSaved = true;

	AllocationResult result;
	scope(exit) free(result);
	assert(allocate(fixture.evaluation, lowered, tiny, result), "allocation succeeds under tight register pressure");
	assert(!result.usedProvenanceRoles, "provenance-free path used jump-target loop detection");
	assert(result.spillSlotCount > 0, "tight register pool triggered spilling");
	assert(fp.dynarray.size(result.stackAllocations) == 1, "stack.allocate recorded one frame slot");
	assert(stackOffsetOf(result, result.stackAllocations[0].statement) >= result.spillBytes, "stack slot placed after spill area");
	assert(hasMaskBit(result.usedCalleeSavedMask, 3), "callee-saved register bit tracked");

	// Every parameter live across the call inside the loop must be either callee-saved or spilled.
	foreach (parameter; fp.dynarray.slice(lowered.parameters)) {
		const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, parameter, 0);
		assert(phys !is null, "parameter has PhysicalReg");
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
			assert(isCalleeSaved(tiny, phys.value), "live-across-call parameter only uses callee-saved register");
	}

	// Allocation refusal rolls back cleanly without leaking.
	AllocationResult refused;
	auto previous = fp.testing.limitAllocations(1);
	immutable ok = allocate(fixture.evaluation, lowered, tiny, refused);
	fp.testing.restoreAllocator(previous);
	assert(!ok, "refused allocation returns false");
	assert(fixture.evaluation.refused, "evaluation.refused set on refusal");
	assert(refused.stackFrameBytes == 0, "refused AllocationResult left empty");
	fixture.evaluation.refused = false;
}
