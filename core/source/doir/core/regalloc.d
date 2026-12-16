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
static import doir.core.diagnostics;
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
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types and profiles -----------------------------------------------

/// Maximum distinct physical register id indexable by `RegisterProfile` (covers Mizu scalar `0..255` and vector `256..287`).
enum uint maxPhysicalRegs = 320;

/// Number of 64-bit words in a `maxPhysicalRegs` register bitmask.
enum size_t maskWordCount = maxPhysicalRegs / 64;

/// Sentinel indicating no register preference hint.
enum uint noRegisterHint = uint.max;

/// Register bank class of a runtime value.
enum RegisterClass : ubyte {
	general, /// Integer, boolean, pointer, half-float storage, and address values.
	floating, /// IEEE-754 `f32` and `f64` scalar floating-point values.
	vector, /// Fixed-width SIMD vector values (`std.types.vector`).
}

/// Native x86-64 calling convention selector (`H-Target`).
enum X64Abi : ubyte {
	systemV, /// POSIX System V AMD64 ABI (Linux, macOS, BSD).
	win64, /// Microsoft x64 calling convention (Windows).
}

/// Register bank range kind declared by a machine backend via `compiler.assembler.*_registers` (`REG-Phys`).
enum RegisterRangeKind : ubyte {
	callerSaved, /// General caller-saved allocatable registers.
	calleeSaved, /// General callee-saved allocatable registers preserved across calls.
	argument, /// General ABI incoming argument registers.
	scratch, /// General reserved scratch registers excluded from allocation.
	floatCallerSaved, /// Floating-point caller-saved allocatable registers.
	floatCalleeSaved, /// Floating-point callee-saved allocatable registers preserved across calls.
	floatArgument, /// Floating-point ABI incoming argument registers.
	floatScratch, /// Floating-point reserved scratch registers excluded from allocation.
	vectorCallerSaved, /// SIMD vector caller-saved allocatable registers.
	vectorCalleeSaved, /// SIMD vector callee-saved allocatable registers preserved across calls.
	vectorArgument, /// SIMD vector ABI incoming argument registers.
	vectorScratch, /// SIMD vector reserved scratch registers excluded from allocation.
}

/// Whether direct function calls clobber caller-saved registers under a target's ABI.
enum CallClobber : ubyte {
	callerSaved, /// Calls clobber registers not marked callee-saved.
	none, /// Calls preserve all allocatable registers.
}

/// Inclusive range `[first .. last]` of physical registers declared by a backend (`REG-Phys`).
struct RegisterRange {
	RegisterRangeKind kind = RegisterRangeKind.callerSaved; /// Which register class this range belongs to.
	uint first = 0; /// First physical register id in the range (inclusive).
	uint last = 0; /// Last physical register id in the range (inclusive).
}

/// Target register file and calling-convention descriptor shared by x86-64, Mizu, and assembler backends.
struct RegisterProfile {
	const(uint)[] generalRegs; /// Allocatable general-purpose physical register ids in preference order.
	const(uint)[] floatRegs; /// Allocatable floating-point physical register ids in preference order.
	const(uint)[] vectorRegs; /// Allocatable SIMD vector physical register ids in preference order.
	const(uint)[] generalArgRegs; /// ABI incoming general-purpose argument registers.
	const(uint)[] floatArgRegs; /// ABI incoming floating-point argument registers.
	const(uint)[] vectorArgRegs; /// ABI incoming SIMD vector argument registers.
	const(uint)[] generalScratchRegs; /// Reserved general-purpose scratch registers for spill materialization.
	const(uint)[] floatScratchRegs; /// Reserved floating-point scratch registers for spill materialization.
	const(uint)[] vectorScratchRegs; /// Reserved SIMD vector scratch registers for spill materialization.
	ulong[maskWordCount] calleeSavedMask; /// 320-bit mask of physical register ids preserved across calls.
	size_t targetIndex = 0; /// Per-target component index passed to `setPerTarget`.
	uint generalReturnReg = 0; /// ABI general-purpose return register id.
	uint floatReturnReg = 0; /// ABI floating-point return register id.
	uint vectorReturnReg = 0; /// ABI SIMD vector return register id.
	uint spillSlotBytes = 8; /// Size of one scalar spill slot in bytes.
	uint spillAlignment = 8; /// Required alignment of scalar spill slots in bytes.
	uint vectorSpillSlotBytes = 16; /// Size of one SIMD vector spill slot in bytes.
	uint vectorSpillAlignment = 16; /// Required alignment of SIMD vector spill slots in bytes.
	bool callsClobberCallerSaved = true; /// True if non-callee-saved registers are clobbered by direct calls.
	bool unifiedArgSlots = false; /// True if general and float arguments share positional slot indices.
	bool vectorSharesFloatBank = true; /// True when vector registers share the floating-point argument bank (e.g. x86-64 XMM).
}

/// Owned backing storage for a `RegisterProfile` built dynamically from backend `RegisterRange` declarations.
struct OwnedRegisterProfile {
	fp.dynarray.DynamicArray!uint generalRegs; /// Owned allocatable general-purpose registers.
	fp.dynarray.DynamicArray!uint floatRegs; /// Owned allocatable floating-point registers.
	fp.dynarray.DynamicArray!uint vectorRegs; /// Owned allocatable SIMD vector registers.
	fp.dynarray.DynamicArray!uint generalArgRegs; /// Owned general ABI argument registers.
	fp.dynarray.DynamicArray!uint floatArgRegs; /// Owned float ABI argument registers.
	fp.dynarray.DynamicArray!uint vectorArgRegs; /// Owned SIMD vector ABI argument registers.
	fp.dynarray.DynamicArray!uint generalScratchRegs; /// Owned reserved general scratch registers.
	fp.dynarray.DynamicArray!uint floatScratchRegs; /// Owned reserved float scratch registers.
	fp.dynarray.DynamicArray!uint vectorScratchRegs; /// Owned reserved SIMD vector scratch registers.
	ulong[maskWordCount] calleeSavedMask; /// 320-bit mask of callee-saved physical registers.
	size_t targetIndex = 0; /// Per-target component index.
	uint generalReturnReg = 0; /// ABI general-purpose return register id.
	uint floatReturnReg = 0; /// ABI floating-point return register id.
	uint vectorReturnReg = 0; /// ABI SIMD vector return register id.
	uint spillSlotBytes = 8; /// Size of one scalar spill slot in bytes.
	uint spillAlignment = 8; /// Required alignment of scalar spill slots in bytes.
	uint vectorSpillSlotBytes = 16; /// Size of one SIMD vector spill slot in bytes.
	uint vectorSpillAlignment = 16; /// Required alignment of SIMD vector spill slots in bytes.
	bool callsClobberCallerSaved = true; /// True if non-callee-saved registers are clobbered by calls.
	bool unifiedArgSlots = false; /// True when no separate float bank was declared.
	bool vectorSharesFloatBank = true; /// True when vector registers share the floating-point argument bank.
}

/// Frame slot allocated for a `std.stack.allocate` statement inside a lowered function.
struct StackAllocation {
	mixin ecrs.relation.Relates!"statement";
	uint offset = 0; /// Byte offset from the start of the function's local stack area.
	uint sizeBytes = 0; /// Allocation size in bytes (at least 1).
	uint alignBytes = 1; /// Required alignment in bytes (power of two).
}

/// Controls whether `allocate` writes `VirtualReg` and `PhysicalReg` directly into the store or only collects them in `AllocationResult.assignments`.
enum ComponentWrite : ubyte {
	writeStore, /// Write per-target `VirtualReg` and `PhysicalReg` directly to the store.
	collectOnly, /// Populate `AllocationResult.assignments` so a query engine owns the writes via `producePerTarget`.
}

/// One entity's virtual and physical register assignment produced by `allocate`.
struct RegAssignment {
	mixin ecrs.relation.Relates!"entity";
	uint virtualReg = 0; /// Canonical virtual register id.
	doir.core.components.lowering.PhysicalReg physicalReg; /// Assigned physical register or spill slot.
}

/// Summary of register and stack-frame allocation produced for one `LoweredFunction`.
struct AllocationResult {
	fp.dynarray.DynamicArray!StackAllocation stackAllocations; /// Fixed frame slots for `std.stack.allocate` calls.
	fp.dynarray.DynamicArray!RegAssignment assignments; /// Every allocated entity's virtual and physical register assignment.
	ulong[maskWordCount] usedCalleeSavedMask; /// 320-bit mask of callee-saved physical registers assigned to live intervals.
	uint virtualRegCount = 0; /// Number of distinct canonical virtual registers allocated.
	uint spillSlotCount = 0; /// Number of scalar stack spill slots assigned.
	uint spillBytes = 0; /// Total byte size reserved for scalar spill slots.
	uint stackFrameBytes = 0; /// Total aligned local frame bytes (spills plus `std.stack.allocate` slots).
	uint stackFrameAlignment = 8; /// Maximum byte alignment required by any local spill, aggregate, or stack slot.
	uint sretSlotOffset = uint.max; /// Frame byte offset storing the incoming hidden `sret` pointer (`uint.max` when unused).
	uint vaRegSaveOffset = uint.max; /// Frame byte offset of the variadic register/state save area (`uint.max` when unused).
	uint vaInitGpOffset = 0; /// Initial System V AMD64 `va_list.gp_offset` (`0..48`).
	uint vaInitFpOffset = 48; /// Initial System V AMD64 `va_list.fp_offset` (`48..176`).
	uint vaInitOverflowBytes = 0; /// Byte offset past `[rbp + 16]` where variadic stack arguments begin.
	uint vaCallBufOffset = uint.max; /// Frame byte offset staging Mizu variadic call arguments (`uint.max` when unused).
	uint vaCallBufBytes = 0; /// Maximum byte size needed for staged Mizu variadic call arguments.
	bool hasSret = false; /// True when the function returns a System V `MEMORY`-class aggregate through hidden `rdi`.
	bool hasVaRegSave = false; /// True when the function reserves a variadic save area (`Flags.RuntimeVariadic`).
	bool usedProvenanceRoles = false; /// True when `LoweredFrom.role` loop metadata was available.

	/// Remaps every entity id held inside `stackAllocations` and `assignments` (`E-Remap`).
	///
	/// Params:
	///   self = Allocation result to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// AllocationResult allocated;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// AllocationResult.remapEntities(allocated, remap[]);
	/// assert(allocated.virtualRegCount == 0);
	/// ---
	static void remapEntities(ref AllocationResult self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		foreach (ref slot; fp.dynarray.slice(self.stackAllocations)) StackAllocation.remapEntities(slot, remap);
		foreach (ref assignment; fp.dynarray.slice(self.assignments)) RegAssignment.remapEntities(assignment, remap);
	}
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

/// Tests whether physical register `reg` is set in a `maxPhysicalRegs`-bit register mask.
///
/// Params:
///   mask = Five-word bitmask covering register ids `0 .. 319`.
///   reg = Physical register id.
///
/// Returns: `true` if bit `reg` is set.
///
/// Examples:
/// ---
/// ulong[maskWordCount] mask;
/// mask[0] = 1UL << 12;
/// assert(hasMaskBit(mask, 12));
/// assert(!hasMaskBit(mask, 13));
/// ---
bool hasMaskBit(ref const ulong[maskWordCount] mask, uint reg) {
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
	static immutable uint[3] x64GenScratch = [10, 11, 0];
	static immutable uint[2] x64FloatScratch = [30, 31];

	RegisterProfile profile;
	profile.targetIndex = targetIndex;
	profile.floatRegs = xmmAlloc[];
	profile.vectorRegs = xmmAlloc[];
	profile.generalScratchRegs = x64GenScratch[];
	profile.floatScratchRegs = x64FloatScratch[];
	profile.vectorScratchRegs = x64FloatScratch[];
	profile.generalReturnReg = 0;
	profile.floatReturnReg = 16;
	profile.vectorReturnReg = 16;
	profile.spillSlotBytes = 8;
	profile.spillAlignment = 8;
	profile.vectorSpillSlotBytes = 16;
	profile.vectorSpillAlignment = 16;
	profile.callsClobberCallerSaved = true;
	profile.vectorSharesFloatBank = true;
	if (abi == X64Abi.win64) {
		profile.generalRegs = winGeneral[];
		profile.generalArgRegs = winGenArgs[];
		profile.floatArgRegs = winFloatArgs[];
		profile.vectorArgRegs = winFloatArgs[];
		profile.unifiedArgSlots = true;
		profile.calleeSavedMask[0] = (1UL << 3) | (1UL << 6) | (1UL << 7)
			| (1UL << 12) | (1UL << 13) | (1UL << 14) | (1UL << 15)
			| (1UL << 22) | (1UL << 23) | (1UL << 24) | (1UL << 25)
			| (1UL << 26) | (1UL << 27) | (1UL << 28) | (1UL << 29);
	} else {
		profile.generalRegs = sysvGeneral[];
		profile.generalArgRegs = sysvGenArgs[];
		profile.floatArgRegs = sysvFloatArgs[];
		profile.vectorArgRegs = sysvFloatArgs[];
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
	static immutable uint[4] scratchRegs = [17, 18, 19, 20];
	static immutable uint[28] vectorPool = [
		256, 257, 258, 259, 260, 261, 262, 263,
		264, 265, 266, 267, 268, 269, 270, 271,
		272, 273, 274, 275, 276, 277, 278, 279,
		280, 281, 282, 283,
	];
	static immutable uint[8] vectorArgs = [256, 257, 258, 259, 260, 261, 262, 263];
	static immutable uint[4] vectorScratch = [284, 285, 286, 287];

	RegisterProfile profile;
	profile.targetIndex = targetIndex;
	profile.generalRegs = unified[];
	profile.floatRegs = unified[];
	profile.vectorRegs = vectorPool[];
	profile.generalArgRegs = argRegs[];
	profile.floatArgRegs = argRegs[];
	profile.vectorArgRegs = vectorArgs[];
	profile.generalScratchRegs = scratchRegs[];
	profile.floatScratchRegs = scratchRegs[];
	profile.vectorScratchRegs = vectorScratch[];
	profile.generalReturnReg = 22;
	profile.floatReturnReg = 22;
	profile.vectorReturnReg = 256;
	profile.spillSlotBytes = 8;
	profile.spillAlignment = 8;
	profile.vectorSpillSlotBytes = 16;
	profile.vectorSpillAlignment = 16;
	profile.callsClobberCallerSaved = true;
	profile.unifiedArgSlots = true;
	profile.vectorSharesFloatBank = false;
	foreach (uint reg; 38 .. 86)
		profile.calleeSavedMask[reg / 64] |= (1UL << (reg % 64));
	foreach (uint reg; 272 .. 284)
		profile.calleeSavedMask[reg / 64] |= (1UL << (reg % 64));
	return profile;
}

/// Frees all register arrays owned by `owned` and resets it to empty.
///
/// Params:
///   owned = Owned register profile to release.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// OwnedRegisterProfile owned;
/// free(owned);
/// assert(fp.dynarray.size(owned.generalRegs) == 0);
/// ---
void free(ref OwnedRegisterProfile owned) {
	fp.dynarray.free(owned.generalRegs);
	fp.dynarray.free(owned.floatRegs);
	fp.dynarray.free(owned.vectorRegs);
	fp.dynarray.free(owned.generalArgRegs);
	fp.dynarray.free(owned.floatArgRegs);
	fp.dynarray.free(owned.vectorArgRegs);
	fp.dynarray.free(owned.generalScratchRegs);
	fp.dynarray.free(owned.floatScratchRegs);
	fp.dynarray.free(owned.vectorScratchRegs);
	owned = OwnedRegisterProfile.init;
}

/// Returns a borrowed `RegisterProfile` view backed by `owned` (valid while `owned` stays pinned and unmutated).
///
/// Params:
///   owned = Backing `OwnedRegisterProfile`.
///
/// Returns: Borrowed `RegisterProfile` view.
///
/// Examples:
/// ---
/// OwnedRegisterProfile owned;
/// scope(exit) free(owned);
/// immutable RegisterRange[1] ranges = [RegisterRange(RegisterRangeKind.callerSaved, 1, 3)];
/// assert(buildRegisterProfile(ranges[], owned));
/// const view = profileOf(owned);
/// assert(view.generalRegs.length == 3);
/// ---
RegisterProfile profileOf(ref const OwnedRegisterProfile owned) {
	RegisterProfile profile;
	profile.generalRegs = fp.dynarray.slice(owned.generalRegs);
	profile.floatRegs = fp.dynarray.slice(owned.floatRegs);
	profile.vectorRegs = fp.dynarray.slice(owned.vectorRegs);
	profile.generalArgRegs = fp.dynarray.slice(owned.generalArgRegs);
	profile.floatArgRegs = fp.dynarray.slice(owned.floatArgRegs);
	profile.vectorArgRegs = fp.dynarray.slice(owned.vectorArgRegs);
	profile.generalScratchRegs = fp.dynarray.slice(owned.generalScratchRegs);
	profile.floatScratchRegs = fp.dynarray.slice(owned.floatScratchRegs);
	profile.vectorScratchRegs = fp.dynarray.slice(owned.vectorScratchRegs);
	profile.calleeSavedMask = owned.calleeSavedMask;
	profile.targetIndex = owned.targetIndex;
	profile.generalReturnReg = owned.generalReturnReg;
	profile.floatReturnReg = owned.floatReturnReg;
	profile.vectorReturnReg = owned.vectorReturnReg;
	profile.spillSlotBytes = owned.spillSlotBytes;
	profile.spillAlignment = owned.spillAlignment;
	profile.vectorSpillSlotBytes = owned.vectorSpillSlotBytes;
	profile.vectorSpillAlignment = owned.vectorSpillAlignment;
	profile.callsClobberCallerSaved = owned.callsClobberCallerSaved;
	profile.unifiedArgSlots = owned.unifiedArgSlots;
	profile.vectorSharesFloatBank = owned.vectorSharesFloatBank;
	return profile;
}

/// Builds an `OwnedRegisterProfile` from ordered backend `RegisterRange` declarations, preserving declaration order, excluding scratch registers from allocatable pools, and sharing the general bank for floats when no float ranges are declared.
///
/// Params:
///   ranges = Ordered `compiler.assembler.*_registers` ranges declared by the target.
///   owned = Output `OwnedRegisterProfile` populated on success (freed on failure).
///   targetIndex = Per-target component index (default `0`).
///   spillSlotBytes = Size of one scalar spill slot in bytes (default `8`).
///   spillAlignment = Alignment of scalar spill slots in bytes (default `8`).
///   clobber = Whether calls clobber caller-saved registers (default `CallClobber.callerSaved`).
///
/// Returns: `true` on success, `false` if a range is out of bounds or allocation is refused.
///
/// Examples:
/// ---
/// OwnedRegisterProfile owned;
/// scope(exit) free(owned);
/// immutable RegisterRange[3] ranges = [
/// 	RegisterRange(RegisterRangeKind.callerSaved, 7, 7),
/// 	RegisterRange(RegisterRangeKind.calleeSaved, 3, 3),
/// 	RegisterRange(RegisterRangeKind.scratch, 10, 11),
/// ];
/// assert(buildRegisterProfile(ranges[], owned));
/// const view = profileOf(owned);
/// assert(view.generalRegs == [7, 3]);
/// assert(view.generalScratchRegs == [10, 11]);
/// assert(view.unifiedArgSlots);
/// ---
bool buildRegisterProfile(
	const(RegisterRange)[] ranges,
	ref OwnedRegisterProfile owned,
	size_t targetIndex = 0,
	uint spillSlotBytes = 8,
	uint spillAlignment = 8,
	CallClobber clobber = CallClobber.callerSaved,
) {
	free(owned);
	bool hasFloatBank = false;
	bool hasVectorBank = false;
	foreach (ref range; ranges) {
		if (range.first > range.last || range.last >= maxPhysicalRegs) return false;
		if (isFloatRangeKind(range.kind)) hasFloatBank = true;
		if (isVectorRangeKind(range.kind)) hasVectorBank = true;
	}
	owned.targetIndex = targetIndex;
	owned.spillSlotBytes = spillSlotBytes;
	owned.spillAlignment = spillAlignment;
	owned.vectorSpillSlotBytes = 16;
	owned.vectorSpillAlignment = 16;
	owned.callsClobberCallerSaved = clobber == CallClobber.callerSaved;
	if (!populateGeneralBank(ranges, owned)
		|| !populateFloatBank(ranges, hasFloatBank ? BankPresence.present : BankPresence.absent, owned)
		|| !populateVectorBank(ranges, hasFloatBank ? BankPresence.present : BankPresence.absent, hasVectorBank ? BankPresence.present : BankPresence.absent, owned)) {
		free(owned);
		return false;
	}
	foreach (ref range; ranges)
		if (range.kind == RegisterRangeKind.calleeSaved || range.kind == RegisterRangeKind.floatCalleeSaved || range.kind == RegisterRangeKind.vectorCalleeSaved)
			foreach (uint reg; range.first .. range.last + 1) pushMaskBit(owned.calleeSavedMask, reg);
	return true;
}

/// System V AMD64 psABI §3.2.3 eightbyte parameter and return classification.
enum SysVClass : ubyte {
	noClass = 0, /// Unpopulated padding or empty eightbyte.
	sse = 1, /// Floating-point or vector eightbyte passed in XMM registers.
	integer = 2, /// Integer, pointer, or mixed eightbyte passed in GPRs.
	memory = 3, /// Passed on the stack and returned through hidden `sret` in `rdi`.
	x87 = 4, /// Low 8 bytes of an 80-bit x87 extended float (`long double`).
	x87Up = 5, /// High 8 bytes (exponent + padding) of an 80-bit x87 extended float.
}

/// System V AMD64 psABI §3.2.3 return register convention for aggregate and wide scalar types.
enum SysVReturnKind : ubyte {
	normal = 0, /// Returned in `rax`/`rdx`/`xmm0`/`xmm1` per `eightbytes`.
	sret = 1, /// Returned through caller-provided hidden `sret` pointer in `rdi`.
	x87 = 2, /// Returned on top of the x87 stack (`st(0)`).
	complexX87 = 3, /// Returned on the x87 stack: real in `st(0)`, imaginary in `st(1)`.
}

/// System V AMD64 psABI §3.2.3 aggregate and wide-scalar passing and return plan.
struct SysVAggregatePlan {
	SysVClass[2] eightbytes = [SysVClass.noClass, SysVClass.noClass]; /// Classification of up to two 8-byte chunks.
	uint byteSize = 0; /// Storage size in bytes (`storage(T) / 8`).
	uint alignBytes = 1; /// Alignment in bytes (`storedAlignment(T) / 8`).
	ubyte eightbyteCount = 0; /// Number of register eightbytes (`0`, `1`, or `2`).
	SysVReturnKind returnKind = SysVReturnKind.normal; /// Return passing convention.
	bool isAggregate = false; /// True when the type is a struct, union, or fixed-size array.
	bool isWideScalar = false; /// True when the type is a `> 64`-bit scalar base type (`u128`, `i128`, `f80`).
	bool isMemory = false; /// True when passed on the stack (not in GPR/XMM argument registers).

	/// Whether values of this type occupy frame-backed slots rather than single scalar registers.
	///
	/// Returns: `true` for aggregates and wide (`> 64`-bit) scalars.
	@property bool isFrameBacked() const @nogc nothrow { return isAggregate || isWideScalar; }

	/// Whether System V returns values of this type through a hidden `sret` pointer in `rdi`.
	///
	/// Returns: `true` when returned through a caller-supplied hidden `sret` pointer.
	@property bool usesSret() const @nogc nothrow { return (isAggregate || isWideScalar) && returnKind == SysVReturnKind.sret; }
}

/// Whether `profile` describes the 64-bit System V AMD64 calling convention (`rdi..r9`, `xmm0..xmm7`, separate banks).
///
/// Params:
///   profile = Target register profile.
///
/// Returns: `true` for System V AMD64 profiles.
/// Examples:
/// ---
/// const sysv = x64RegisterProfile(X64Abi.systemV);
/// const win = x64RegisterProfile(X64Abi.win64);
/// assert(isSysV64Profile(sysv));
/// assert(!isSysV64Profile(win));
/// ---
bool isSysV64Profile(ref const RegisterProfile profile) {
	return !profile.unifiedArgSlots && profile.generalArgRegs.length == 6 && profile.spillSlotBytes == 8;
}

/// Whether `typeEntity` is a memory-backed aggregate value type (struct, union, or fixed-size array).
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   typeEntity = Type entity to inspect.
///
/// Returns: `true` when values of `typeEntity` live in frame-backed aggregate slots.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!isAggregateValueType(evaluation, ecrs.registry.invalidEntity));
/// ---
bool isAggregateValueType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (resolved == ecrs.registry.invalidEntity) return false;
	const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, resolved);
	if (attrId !is null && attrId.value >= doir.core.components.types.CoreAttributeId.location
		&& attrId.value <= doir.core.components.types.CoreAttributeId.unwindLsda)
		return false;
	if (doir.core.types.isErrorType(*evaluation.store, resolved)) return false;
	if (resolved == doir.core.resolution.builtinNamed(evaluation, "void")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "type")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "block")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "namespace")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "pack")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "deduced_type")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "alias"))
		return false;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, resolved);
	bool isAgg = shape == doir.core.types.Shape.aggregate;
	if (!isAgg && shape == doir.core.types.Shape.pointer) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved);
		isAgg = pointer !is null && pointer.kind == doir.core.components.types.PointerKind.array;
	}
	if (!isAgg) return false;
	immutable layout = doir.core.types.layoutOf(evaluation, resolved, doir.core.positions.end);
	return !layout.isNull && layout.get.size > 0;
}

/// Whether `typeEntity` is a wide scalar base type exceeding 64 bits (`u128`, `i128`, `f80`, `T-Optional`).
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   typeEntity = Type entity to inspect.
///
/// Returns: `true` when `typeEntity` is a base type wider than 64 bits.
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
/// assert(!isWideScalarType(evaluation, ecrs.registry.invalidEntity));
/// ---
bool isWideScalarType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (resolved == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.base) return false;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
	return definition !is null && definition.size > 64;
}

/// Whether `typeEntity` lives in a frame-backed stack slot (an aggregate or a wide `> 64`-bit scalar).
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   typeEntity = Type entity to inspect.
///
/// Returns: `true` for structs, unions, fixed arrays, and `u128`/`i128`/`f80`.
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
/// assert(!isFrameBackedValueType(evaluation, ecrs.registry.invalidEntity));
/// ---
bool isFrameBackedValueType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	return isAggregateValueType(evaluation, typeEntity) || isWideScalarType(evaluation, typeEntity);
}

/// Returns the resolved return type entity of function `routine`, or `invalidEntity` if none.
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   routine = Function declaration entity.
///
/// Returns: Resolved return type entity, or `invalidEntity`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(functionReturnTypeOf(evaluation, ecrs.registry.invalidEntity) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId functionReturnTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine) {
	if (routine == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, routine);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType);
	return returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type);
}

private SysVClass mergeSysVClass(SysVClass first, SysVClass second) {
	if (first == second) return first;
	if (first == SysVClass.noClass) return second;
	if (second == SysVClass.noClass) return first;
	if (first == SysVClass.memory || second == SysVClass.memory) return SysVClass.memory;
	if (first == SysVClass.integer || second == SysVClass.integer) return SysVClass.integer;
	if (first == SysVClass.x87 || first == SysVClass.x87Up || second == SysVClass.x87 || second == SysVClass.x87Up)
		return SysVClass.memory;
	return SysVClass.sse;
}

private void mergeSysVExtendedFloat(ulong baseBitOffset, doir.core.types.Layout layout, ref SysVAggregatePlan plan) {
	immutable alignBits = layout.alignment;
	if ((baseBitOffset % 8) != 0 || (alignBits >= 8 && (baseBitOffset % alignBits) != 0)) {
		plan.isMemory = true;
		return;
	}
	immutable startChunk = (baseBitOffset / 8) / 8;
	if (startChunk != 0) {
		plan.isMemory = true;
		return;
	}
	plan.eightbytes[0] = mergeSysVClass(plan.eightbytes[0], SysVClass.x87);
	plan.eightbytes[1] = mergeSysVClass(plan.eightbytes[1], SysVClass.x87Up);
}

private bool isComplexExtendedFloatAggregate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId resolved) {
	if ((doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.Complex) == 0)
		return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, resolved, fields) || fp.dynarray.size(fields) != 2)
		return false;
	const firstDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fields[0]);
	if (firstDecl is null) return false;
	immutable elemType = doir.core.types.demandThrough(evaluation, firstDecl.type);
	return (doir.core.types.flagsAt(evaluation, elemType, doir.core.positions.end) & doir.core.components.ast.Flags.ExtendedFloat) != 0;
}

private void mergeSysVSpan(ulong baseBitOffset, doir.core.types.Layout layout, SysVClass leafClass, ref SysVAggregatePlan plan) {
	immutable alignBits = layout.alignment;
	if ((baseBitOffset % 8) != 0 || (alignBits >= 8 && (baseBitOffset % alignBits) != 0)) {
		plan.isMemory = true;
		return;
	}
	immutable byteStart = baseBitOffset / 8;
	immutable byteSpan = doir.core.types.storage(layout) / 8;
	immutable byteEnd = byteSpan == 0 ? byteStart : byteStart + byteSpan - 1;
	foreach (chunk; byteStart / 8 .. byteEnd / 8 + 1)
		if (chunk < 2) plan.eightbytes[cast(size_t) chunk] = mergeSysVClass(plan.eightbytes[cast(size_t) chunk], leafClass);
}

// bounded: max aggregate nesting depth 32
private void classifySysVFields(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ulong baseBitOffset, ref SysVAggregatePlan plan, size_t depth) {
	if (plan.isMemory || depth >= 32) {
		plan.isMemory = true;
		return;
	}
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	immutable layout = doir.core.types.layoutOf(evaluation, resolved, doir.core.positions.end);
	if (layout.isNull) { plan.isMemory = true; return; }
	if (layout.get.size == 0) return;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, resolved);
	if (shape == doir.core.types.Shape.base) {
		immutable flags = doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end);
		if ((flags & doir.core.components.ast.Flags.ExtendedFloat) != 0) {
			mergeSysVExtendedFloat(baseBitOffset, layout.get, plan);
			return;
		}
		immutable leafClass = ((flags & doir.core.components.ast.Flags.Float) != 0 && layout.get.size >= 32) ? SysVClass.sse : SysVClass.integer;
		mergeSysVSpan(baseBitOffset, layout.get, leafClass, plan);
		return;
	}
	if (shape == doir.core.types.Shape.pointer) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved);
		if (pointer is null) return;
		if (pointer.kind == doir.core.components.types.PointerKind.array) {
			immutable elemType = doir.core.types.demandThrough(evaluation, pointer.pointee);
			immutable elemLayout = doir.core.types.layoutOf(evaluation, elemType, doir.core.positions.end);
			if (elemLayout.isNull) { plan.isMemory = true; return; }
			immutable elemStride = doir.core.types.stride(elemLayout.get);
			foreach (index; 0 .. pointer.elementCount) {
				classifySysVFields(evaluation, elemType, baseBitOffset + index * elemStride, plan, depth + 1);
				if (plan.isMemory) return;
			}
			return;
		}
		immutable ptrClass = pointer.kind == doir.core.components.types.PointerKind.vector ? SysVClass.sse : SysVClass.integer;
		mergeSysVSpan(baseBitOffset, layout.get, ptrClass, plan);
		return;
	}
	if (shape != doir.core.types.Shape.aggregate) return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	fp.dynarray.DynamicArray!ulong offsets;
	scope(exit) { fp.dynarray.free(fields); fp.dynarray.free(offsets); }
	if (!doir.core.types.fieldsOf(evaluation, resolved, fields)
		|| !fp.dynarray.resize(offsets, fp.dynarray.size(fields))
		|| !doir.core.types.offsetsOf(evaluation, resolved, fp.dynarray.slice(offsets), doir.core.positions.end)) {
		plan.isMemory = true;
		return;
	}
	const offsetSlice = fp.dynarray.slice(offsets);
	foreach (i, fieldEntity; fp.dynarray.slice(fields)) {
		const fieldType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
		if (fieldType is null || i >= offsetSlice.length) continue;
		classifySysVFields(evaluation, fieldType.type, baseBitOffset + offsetSlice[i], plan, depth + 1);
		if (plan.isMemory) return;
	}
}

/// Classifies `typeEntity` according to System V AMD64 psABI §3.2.3 (`INTEGER`, `SSE`, or `MEMORY`).
///
/// Params:
///   evaluation = Core evaluation owning the entity store.
///   typeEntity = Type entity to classify.
///
/// Returns: Aggregate classification plan (`isAggregate == false` for non-aggregate types).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!classifySysV(evaluation, ecrs.registry.invalidEntity).isAggregate);
/// ---
SysVAggregatePlan classifySysV(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	SysVAggregatePlan plan;
	immutable isAgg = isAggregateValueType(evaluation, typeEntity);
	immutable isWide = !isAgg && isWideScalarType(evaluation, typeEntity);
	if (!isAgg && !isWide) return plan;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	immutable layout = doir.core.types.layoutOf(evaluation, resolved, doir.core.positions.end);
	if (layout.isNull) return plan;
	plan.isAggregate = isAgg;
	plan.isWideScalar = isWide;
	plan.byteSize = cast(uint) (doir.core.types.storage(layout.get) / 8);
	plan.alignBytes = cast(uint) (doir.core.types.storedAlignment(layout.get) / 8);
	if (plan.alignBytes == 0) plan.alignBytes = 1;
	if (plan.byteSize == 0) return plan;
	if (isAgg && plan.byteSize == 32 && isComplexExtendedFloatAggregate(evaluation, resolved)) {
		plan.isMemory = true;
		plan.eightbytes = [SysVClass.memory, SysVClass.memory];
		plan.returnKind = SysVReturnKind.complexX87;
		return plan;
	}
	if (plan.byteSize > 16) {
		plan.isMemory = true;
		plan.eightbytes = [SysVClass.memory, SysVClass.memory];
		plan.returnKind = SysVReturnKind.sret;
		return plan;
	}
	classifySysVFields(evaluation, resolved, 0, plan, 0);
	if (plan.isMemory || plan.eightbytes[0] == SysVClass.memory || plan.eightbytes[1] == SysVClass.memory) {
		plan.isMemory = true;
		plan.eightbytes = [SysVClass.memory, SysVClass.memory];
		plan.eightbyteCount = 0;
		plan.returnKind = SysVReturnKind.sret;
		return plan;
	}
	if (plan.eightbytes[0] == SysVClass.x87 && plan.eightbytes[1] == SysVClass.x87Up) {
		plan.isMemory = true;
		plan.eightbyteCount = 0;
		plan.returnKind = SysVReturnKind.x87;
		return plan;
	}
	if (plan.eightbytes[0] == SysVClass.x87 || plan.eightbytes[0] == SysVClass.x87Up
		|| plan.eightbytes[1] == SysVClass.x87 || plan.eightbytes[1] == SysVClass.x87Up) {
		plan.isMemory = true;
		plan.eightbytes = [SysVClass.memory, SysVClass.memory];
		plan.eightbyteCount = 0;
		plan.returnKind = SysVReturnKind.sret;
		return plan;
	}
	plan.returnKind = SysVReturnKind.normal;
	plan.eightbyteCount = plan.byteSize <= 8 ? 1 : 2;
	if (plan.eightbyteCount == 2 && plan.eightbytes[1] == SysVClass.noClass) plan.eightbyteCount = 1;
	if (plan.eightbyteCount == 1 && plan.eightbytes[0] == SysVClass.noClass) plan.eightbyteCount = 0;
	return plan;
}

/// Classifies resolved type `type` into its target register bank (`general`, `floating`, or `vector`).
/// Half-precision scalar floats (`f16`, `bf16`) stay in `RegisterClass.general` so 16-bit loads, stores, and bit reinterprets match `u16`, while SIMD vectors (`PointerKind.vector`) select `RegisterClass.vector`.
///
/// Params:
///   evaluation = Core evaluation holding the entity store and type layout queries.
///   type = Type entity (alias or concrete type).
///
/// Returns: Target `RegisterClass` for values of `type`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(registerClassOf(evaluation, ecrs.context.addEntity(store)) == RegisterClass.general);
/// ---
RegisterClass registerClassOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return RegisterClass.general;
	immutable resolved = doir.core.types.demandThrough(evaluation, type);
	if (const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved)) {
		if (ptrInfo.kind == doir.core.components.types.PointerKind.vector)
			return RegisterClass.vector;
		return RegisterClass.general;
	}
	if ((doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0) {
		const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
		if (definition !is null && definition.size >= 32 && definition.size <= 64)
			return RegisterClass.floating;
	}
	return RegisterClass.general;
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
		return doir.core.primitives.Number(evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8, false, false);
	if (shape != doir.core.types.Shape.base) return doir.core.primitives.Number(0, false, false);
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
	if (definition is null || definition.size == 0 || (definition.size > 64 && definition.size != 128))
		return doir.core.primitives.Number(0, false, false);
	immutable flags = doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end);
	return doir.core.primitives.Number(
		definition.size,
		(flags & doir.core.components.ast.Flags.Signed) != 0,
		(flags & doir.core.components.ast.Flags.Float) != 0,
		(flags & doir.core.components.ast.Flags.BFloat) != 0,
		(flags & doir.core.components.ast.Flags.ExtendedFloat) != 0,
	);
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
	const ptrComponent = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved);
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
	if (const ptrComponent = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, aggregate))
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
	fp.dynarray.free(result.assignments);
	result = AllocationResult.init;
}

/// Builds the Level-0 `FrameLayout` ECRS component (`AT-Core` ID 22) summarizing `allocation`'s stack frame size, alignment, and callee-saved register list (`REG-Phys`).
///
/// Params:
///   allocation = Finished register and stack allocation summary.
///
/// Returns: Populated `FrameLayout` ready to stamp onto a lowered function root.
///
/// Examples:
/// ---
/// AllocationResult result;
/// result.stackFrameBytes = 32;
/// result.stackFrameAlignment = 16;
/// result.usedCalleeSavedMask[0] = (1UL << 3) | (1UL << 12);
/// immutable layout = frameLayoutOf(result);
/// assert(layout.frameSize == 32);
/// assert(layout.calleeSavedCount == 2);
/// assert(layout.calleeSaved[0] == 3);
/// assert(layout.calleeSaved[1] == 12);
/// ---
doir.core.components.lowering.FrameLayout frameLayoutOf(ref const AllocationResult allocation) {
	doir.core.components.lowering.FrameLayout layout;
	layout.frameSize = allocation.stackFrameBytes;
	layout.frameAlignment = allocation.stackFrameAlignment == 0 ? 16 : allocation.stackFrameAlignment;
	layout.calleeSavedMask = allocation.usedCalleeSavedMask[0];
	uint count = 0;
	foreach (uint reg; 0 .. maxPhysicalRegs) {
		if ((allocation.usedCalleeSavedMask[reg / 64] & (1UL << (reg % 64))) == 0) continue;
		if (count < doir.core.components.lowering.maxCalleeSavedRegisters)
			layout.calleeSaved[count] = reg;
		++count;
	}
	layout.calleeSavedCount = count;
	return layout;
}

/// Allocates virtual registers (`REG-Virt`), merges `REG-Share` equivalence classes, computes loop-extended live intervals, and writes per-target `VirtualReg`, `PhysicalReg`, `FrameLayout`, and `StackOffset` components onto `lowered`'s entities in `evaluation.store`.
/// Returns `false` on semantic error (reported in `evaluation.diagnostics`) or allocation refusal (sets `evaluation.refused`).
///
/// Params:
///   evaluation = Core evaluation owning the entity store and type layout queries.
///   lowered = Flat standard-DOIR function produced by `doir.core.lowering`.
///   profile = Target register file and ABI profile.
///   result = Output allocation summary populated on success.
///   writeMode = Whether to write `VirtualReg`/`PhysicalReg` directly into the store or only populate `result.assignments`.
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
bool allocate(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ref const RegisterProfile profile, ref AllocationResult result, ComponentWrite writeMode = ComponentWrite.writeStore) {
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
	if (!collectPins(state)) return abortAllocation(result);
	if (!buildIntervals(state)) return abortAllocation(result);
	if (!validatePinConflicts(state)) return abortAllocation(result);
	if (!runLinearScan(state)) return abortAllocation(result);
	if (!layoutStackFrame(state)) return abortAllocation(result);
	if (!writeComponents(state, writeMode)) return abortAllocation(result);

	validateAllocation(state, writeMode);
	if (writeMode == ComponentWrite.writeStore)
		validateInvariants(*evaluation.store, lowered, profile, result);
	return true;
}

/// Variadic call metadata resolved from a lowered call statement (`F-Pack`).
struct VariadicCallInfo {
	bool isVariadic = false; /// True when the call targets a `Flags.RuntimeVariadic` function or function pointer.
	size_t fixedCount = 0; /// Number of fixed runtime arguments preceding the variadic tail.
}

/// Resolves whether lowered call `statement` targets a `Flags.RuntimeVariadic` callee and how many fixed arguments precede its variadic tail (`F-Pack`).
///
/// Params:
///   evaluation = Core evaluation holding the store.
///   lowered = Enclosing lowered function.
///   statement = Lowered call statement entity.
///
/// Returns: Populated `VariadicCallInfo`.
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
/// doir.core.lowering.LoweredFunction lowered;
/// assert(!variadicCallInfoOf(evaluation, lowered, ecrs.context.addEntity(store)).isVariadic);
/// ---
VariadicCallInfo variadicCallInfoOf(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return VariadicCallInfo.init;
	immutable callee = doir.core.types.through(*store, call.callee);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (declared is null) return VariadicCallInfo.init;
	ecrs.registry.EntityId functionType = doir.core.types.demandThrough(evaluation, declared.type);
	if (doir.core.lowering.isIndirectCall(lowered, statement)) {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, functionType);
		if (pointer is null || pointer.kind != doir.core.components.types.PointerKind.functionPointer)
			return VariadicCallInfo.init;
		functionType = doir.core.types.demandThrough(evaluation, pointer.pointee);
	}
	if (!doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType))
		return VariadicCallInfo.init;
	return VariadicCallInfo(true, doir.core.types.runtimeVariadicFixedCount(evaluation, functionType));
}

/// Computes the byte stride of one variadic argument of `type` in Mizu's contiguous variadic argument buffer (`F-Pack`).
///
/// Params:
///   evaluation = Core evaluation holding type layouts.
///   type = Argument type entity.
///
/// Returns: Slot stride in bytes (8 for scalars, 16 for vectors, `alignUp(size, 8)` for aggregates).
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(mizuVariadicArgBytes(evaluation, ecrs.context.addEntity(store)) == 8);
/// ---
uint mizuVariadicArgBytes(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (isFrameBackedValueType(evaluation, type)) {
		immutable plan = classifySysV(evaluation, type);
		return plan.byteSize == 0 ? 8 : cast(uint) fp.algorithms.alignUp(plan.byteSize, 8);
	}
	return registerClassOf(evaluation, type) == RegisterClass.vector ? 16 : 8;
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
	ecrs.registry.EntityId pinSite = ecrs.registry.invalidEntity;
	uint defPos = 0;
	uint ufParent = 0;
	uint hintReg = noRegisterHint;
	uint pinnedReg = noRegisterHint;
	uint aggregateBytes = 0;
	uint aggregateAlign = 1;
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
	uint pinnedReg = noRegisterHint;
	uint aggregateBytes = 0;
	uint aggregateAlign = 1;
	ecrs.registry.EntityId pinSite = ecrs.registry.invalidEntity;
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

private enum BankPresence : ubyte {
	absent,
	present,
}

private void pushMaskBit(ref ulong[maskWordCount] mask, uint reg) {
	if (reg < maxPhysicalRegs) mask[reg / 64] |= (1UL << (reg % 64));
}

private bool isFloatRangeKind(RegisterRangeKind kind) {
	return kind == RegisterRangeKind.floatCallerSaved || kind == RegisterRangeKind.floatCalleeSaved
		|| kind == RegisterRangeKind.floatArgument || kind == RegisterRangeKind.floatScratch;
}

private bool isVectorRangeKind(RegisterRangeKind kind) {
	return kind == RegisterRangeKind.vectorCallerSaved || kind == RegisterRangeKind.vectorCalleeSaved
		|| kind == RegisterRangeKind.vectorArgument || kind == RegisterRangeKind.vectorScratch;
}

private bool rangesOverlap(const(uint)[] first, const(uint)[] second) {
	foreach (reg; first)
		foreach (other; second)
			if (reg == other) return true;
	return false;
}

private bool populateGeneralBank(const(RegisterRange)[] ranges, ref OwnedRegisterProfile owned) {
	bool[maxPhysicalRegs] scratchMask = false, emptyMask = false;
	bool[maxPhysicalRegs] seenArgs = false, seenPool = false;
	if (!appendRangeRegs(owned.generalScratchRegs, ranges, RegisterRangeKind.scratch, emptyMask, scratchMask)
		|| !appendRangeRegs(owned.generalArgRegs, ranges, RegisterRangeKind.argument, scratchMask, seenArgs)
		|| !appendRangeRegs(owned.generalRegs, ranges, RegisterRangeKind.callerSaved, scratchMask, seenPool)
		|| !appendRangeRegs(owned.generalRegs, ranges, RegisterRangeKind.calleeSaved, scratchMask, seenPool))
		return false;
	if (fp.dynarray.size(owned.generalRegs) == 0
		&& !appendRangeRegs(owned.generalRegs, ranges, RegisterRangeKind.argument, scratchMask, seenPool))
		return false;
	owned.generalReturnReg = firstOrZero(owned.generalArgRegs, owned.generalRegs);
	return true;
}

private bool populateFloatBank(const(RegisterRange)[] ranges, BankPresence floatBank, ref OwnedRegisterProfile owned) {
	if (floatBank == BankPresence.absent) {
		owned.unifiedArgSlots = true;
		owned.floatReturnReg = owned.generalReturnReg;
		return copyRegArray(owned.floatRegs, fp.dynarray.slice(owned.generalRegs))
			&& copyRegArray(owned.floatArgRegs, fp.dynarray.slice(owned.generalArgRegs))
			&& copyRegArray(owned.floatScratchRegs, fp.dynarray.slice(owned.generalScratchRegs));
	}
	bool[maxPhysicalRegs] scratchMask = false, emptyMask = false;
	bool[maxPhysicalRegs] seenArgs = false, seenPool = false;
	if (!appendRangeRegs(owned.floatScratchRegs, ranges, RegisterRangeKind.floatScratch, emptyMask, scratchMask)
		|| !appendRangeRegs(owned.floatArgRegs, ranges, RegisterRangeKind.floatArgument, scratchMask, seenArgs)
		|| !appendRangeRegs(owned.floatRegs, ranges, RegisterRangeKind.floatCallerSaved, scratchMask, seenPool)
		|| !appendRangeRegs(owned.floatRegs, ranges, RegisterRangeKind.floatCalleeSaved, scratchMask, seenPool))
		return false;
	if (fp.dynarray.size(owned.floatRegs) == 0
		&& !appendRangeRegs(owned.floatRegs, ranges, RegisterRangeKind.floatArgument, scratchMask, seenPool))
		return false;
	owned.unifiedArgSlots = false;
	owned.floatReturnReg = firstOrZero(owned.floatArgRegs, owned.floatRegs);
	return true;
}

private bool populateVectorBank(const(RegisterRange)[] ranges, BankPresence floatBank, BankPresence vectorBank, ref OwnedRegisterProfile owned) {
	if (vectorBank == BankPresence.absent) {
		owned.vectorReturnReg = owned.floatReturnReg;
		owned.vectorSharesFloatBank = true;
		return copyRegArray(owned.vectorRegs, fp.dynarray.slice(owned.floatRegs))
			&& copyRegArray(owned.vectorArgRegs, fp.dynarray.slice(owned.floatArgRegs))
			&& copyRegArray(owned.vectorScratchRegs, fp.dynarray.slice(owned.floatScratchRegs));
	}
	bool[maxPhysicalRegs] scratchMask = false, emptyMask = false;
	bool[maxPhysicalRegs] seenArgs = false, seenPool = false;
	if (!appendRangeRegs(owned.vectorScratchRegs, ranges, RegisterRangeKind.vectorScratch, emptyMask, scratchMask)
		|| !appendRangeRegs(owned.vectorArgRegs, ranges, RegisterRangeKind.vectorArgument, scratchMask, seenArgs)
		|| !appendRangeRegs(owned.vectorRegs, ranges, RegisterRangeKind.vectorCallerSaved, scratchMask, seenPool)
		|| !appendRangeRegs(owned.vectorRegs, ranges, RegisterRangeKind.vectorCalleeSaved, scratchMask, seenPool))
		return false;
	if (fp.dynarray.size(owned.vectorRegs) == 0
		&& !appendRangeRegs(owned.vectorRegs, ranges, RegisterRangeKind.vectorArgument, scratchMask, seenPool))
		return false;
	owned.vectorReturnReg = firstOrZero(owned.vectorArgRegs, owned.vectorRegs);
	owned.vectorSharesFloatBank = floatBank == BankPresence.present
		&& rangesOverlap(fp.dynarray.slice(owned.vectorRegs), fp.dynarray.slice(owned.floatRegs));
	return true;
}

private const(uint)[] poolForClass(ref const RegisterProfile profile, RegisterClass regClass) {
	final switch (regClass) {
		case RegisterClass.general: return profile.generalRegs;
		case RegisterClass.floating: return profile.floatRegs.length != 0 ? profile.floatRegs : profile.generalRegs;
		case RegisterClass.vector:
			if (profile.vectorRegs.length != 0) return profile.vectorRegs;
			return profile.floatRegs.length != 0 ? profile.floatRegs : profile.generalRegs;
	}
}

private const(uint)[] argBankForClass(ref const RegisterProfile profile, RegisterClass regClass) {
	final switch (regClass) {
		case RegisterClass.general: return profile.generalArgRegs;
		case RegisterClass.floating: return profile.floatArgRegs.length != 0 ? profile.floatArgRegs : profile.generalArgRegs;
		case RegisterClass.vector:
			if (profile.vectorArgRegs.length != 0) return profile.vectorArgRegs;
			return profile.floatArgRegs.length != 0 ? profile.floatArgRegs : profile.generalArgRegs;
	}
}

private bool appendRangeRegs(
	ref fp.dynarray.DynamicArray!uint target,
	const(RegisterRange)[] ranges,
	RegisterRangeKind kind,
	ref const bool[maxPhysicalRegs] excluded,
	ref bool[maxPhysicalRegs] seen,
) {
	foreach (ref range; ranges) {
		if (range.kind != kind) continue;
		foreach (uint reg; range.first .. range.last + 1) {
			if (excluded[reg] || seen[reg]) continue;
			if (!fp.dynarray.pushBack(target, reg)) return false;
			seen[reg] = true;
		}
	}
	return true;
}

private bool copyRegArray(ref fp.dynarray.DynamicArray!uint target, const(uint)[] source) {
	foreach (reg; source)
		if (!fp.dynarray.pushBack(target, reg)) return false;
	return true;
}

private uint firstOrZero(ref const fp.dynarray.DynamicArray!uint primary, ref const fp.dynarray.DynamicArray!uint fallback) {
	if (fp.dynarray.size(primary) > 0) return primary[0];
	if (fp.dynarray.size(fallback) > 0) return fallback[0];
	return 0;
}

private ecrs.registry.EntityId sourceOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (const provenance = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(store, entity))
		if (provenance.source != ecrs.registry.invalidEntity) return provenance.source;
	return entity;
}

private bool intervalsOverlap(ref const Interval left, ref const Interval right) {
	return left.start <= right.end && right.start <= left.end;
}


// --- pass 1: value discovery and virtual register assignment -----------------

private bool producesRuntimeValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] path, const(char)[] builtin) {
	if (path == "place_label" || path == "jump_to" || path == "jump_to_if" || path == "jump_table" || path == "return" || path == "halt" || builtin == "return" || builtin == "assembler.share_register" || builtin == "assembler.pin_register")
		return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	if (declared is null) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, declared.type);
	if (resolved == ecrs.registry.invalidEntity || resolved == doir.core.resolution.builtinNamed(evaluation, "void")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "block")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "namespace")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "pack")
		|| resolved == doir.core.resolution.builtinNamed(evaluation, "deduced_type"))
		return false;
	return true;
}

private bool isCallClobberingStatement(ref const Allocator state, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, const(char)[] path, const(char)[] builtin) {
	if (doir.core.lowering.isIndirectCall(*state.lowered, statement)) return true;
	if (path != "jump_table" && ecrs.context.hasComponent!(doir.core.components.lowering.ExtraSuccessor)(*state.evaluation.store, statement)) return true;
	if (ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*state.evaluation.store, callee)) return true;
	if (path == "float.remainder" || fp.string.startsWith(path, "os.")) return true;
	if (builtin.length != 0 && builtin != "assembler.share_register" && builtin != "assembler.pin_register") return true;
	if (state.lowered.isComptime && (fp.string.startsWith(path, "stack.") || path == "pointers.load" || path == "pointers.store" || path == "pointers.load_field" || path == "pointers.store_field" || path == "pointers.difference"))
		return true;
	if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*state.evaluation.store, callee)) return true;
	if (path.length == 0 && !doir.core.evaluation.hasBody(*state.evaluation.store, callee)) return true;
	if (path.length != 0 && doir.core.lowering.isIntrinsicPrimitive(path)) return false;
	foreach (ref item; fp.dynarray.slice(state.lowered.callees))
		if (item.callSite == statement) return true;
	return path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null;
}

private void advanceSysVAggregateCounters(ref const SysVAggregatePlan plan, ref size_t genArg, ref size_t floatArg, ref size_t overflowBytes) {
	if (plan.byteSize == 0) return;
	size_t needGpr = 0, needXmm = 0;
	if (!plan.isMemory && plan.eightbyteCount > 0) {
		foreach (i; 0 .. plan.eightbyteCount) {
			if (plan.eightbytes[i] == SysVClass.sse) ++needXmm;
			else if (plan.eightbytes[i] == SysVClass.integer) ++needGpr;
		}
		if (genArg + needGpr <= 6 && floatArg + needXmm <= 8) {
			genArg += needGpr;
			floatArg += needXmm;
			return;
		}
	}
	immutable slotAlign = plan.alignBytes > 8 ? plan.alignBytes : 8;
	overflowBytes = cast(size_t) (fp.algorithms.alignUp(overflowBytes, slotAlign) + fp.algorithms.alignUp(plan.byteSize, 8));
}

private bool discoverValues(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	size_t genArg = 0, floatArg = 0, vectorArg = 0, unifiedArg = 0, overflowBytes = 0;
	immutable sysv64 = isSysV64Profile(*state.profile);
	if (state.lowered.source != evaluation.program) {
		immutable retPlan = classifySysV(*evaluation, functionReturnTypeOf(*evaluation, state.lowered.source));
		immutable needSret = sysv64 ? retPlan.usesSret : (retPlan.isFrameBacked && retPlan.byteSize > 0);
		if (needSret) {
			state.result.hasSret = true;
			state.result.sretSlotOffset = allocateSpillSlot(state, RegisterClass.general);
			if (sysv64) genArg = 1;
			else unifiedArg = 1;
		}
	}
	foreach (parameter; fp.dynarray.slice(state.lowered.parameters)) {
		if (!producesRuntimeValue(*evaluation, parameter, null, null)) continue;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		immutable aggPlan = classifySysV(*evaluation, declared.type);
		if (aggPlan.isFrameBacked) {
			if (aggPlan.byteSize == 0) continue;
			if (sysv64) advanceSysVAggregateCounters(aggPlan, genArg, floatArg, overflowBytes);
			else ++unifiedArg;
			immutable aggIdx = cast(uint) fp.dynarray.size(state.values);
			if (!fp.dynarray.pushBack(state.values, ValueEntry(parameter, ecrs.registry.invalidEntity, 0, aggIdx, noRegisterHint, noRegisterHint, aggPlan.byteSize, aggPlan.alignBytes, RegisterClass.general)))
				return refuse(state);
			continue;
		}
		immutable regClass = registerClassOf(*evaluation, declared.type);
		uint hint = noRegisterHint;
		if (regClass == RegisterClass.vector && !state.profile.vectorSharesFloatBank) {
			const regs = argBankForClass(*state.profile, RegisterClass.vector);
			if (vectorArg < regs.length) hint = regs[vectorArg];
			++vectorArg;
		} else if (state.profile.unifiedArgSlots) {
			const regs = argBankForClass(*state.profile, regClass);
			if (unifiedArg < regs.length) hint = regs[unifiedArg];
			++unifiedArg;
		} else if (regClass == RegisterClass.floating || regClass == RegisterClass.vector) {
			const regs = argBankForClass(*state.profile, regClass);
			if (floatArg < regs.length) hint = regs[floatArg];
			else if (sysv64) overflowBytes = cast(size_t) (regClass == RegisterClass.vector ? fp.algorithms.alignUp(overflowBytes, 16) + 16 : overflowBytes + 8);
			++floatArg;
		} else {
			if (genArg < state.profile.generalArgRegs.length) hint = state.profile.generalArgRegs[genArg];
			else if (sysv64) overflowBytes += 8;
			++genArg;
		}
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueEntry(parameter, ecrs.registry.invalidEntity, 0, index, hint, noRegisterHint, 0, 1, regClass))) return refuse(state);
	}
	if (state.lowered.isRuntimeVariadic) {
		state.result.hasVaRegSave = true;
		if (sysv64) {
			state.result.vaRegSaveOffset = allocateAggregateSlot(state, 176, 16);
			state.result.vaInitGpOffset = cast(uint) ((genArg < 6 ? genArg : 6) * 8);
			state.result.vaInitFpOffset = cast(uint) (48 + (floatArg < 8 ? floatArg : 8) * 16);
			state.result.vaInitOverflowBytes = cast(uint) overflowBytes;
		} else {
			state.result.vaRegSaveOffset = allocateAggregateSlot(state, 16, 8);
		}
	}
	return discoverStatements(state);
}

private void accountMizuVariadicCall(ref Allocator state, ecrs.registry.EntityId statement) {
	if (isSysV64Profile(*state.profile)) return;
	immutable info = variadicCallInfoOf(*state.evaluation, *state.lowered, statement);
	if (!info.isVariadic) return;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*state.evaluation.store, statement);
	if (inputs is null || fp.dynarray.size(inputs.related) <= info.fixedCount) return;
	uint totalBytes = 0;
	foreach (operand; fp.dynarray.slice(inputs.related)[info.fixedCount .. $]) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*state.evaluation.store, operand);
		immutable opType = declared is null ? ecrs.registry.invalidEntity : declared.type;
		totalBytes += mizuVariadicArgBytes(*state.evaluation, opType);
	}
	if (totalBytes > state.result.vaCallBufBytes) state.result.vaCallBufBytes = totalBytes;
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
		accountMizuVariadicCall(state, statement);
		if (isCallClobberingStatement(state, statement, callee, path, builtin))
			if (!fp.dynarray.pushBack(state.callPositions, pos)) return refuse(state);
		if (path == "stack.allocate" || path == "stack.allocate_aligned")
			if (!recordStackAllocation(state, statement)) return false;
		if (!producesRuntimeValue(*evaluation, statement, path, builtin)) continue;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement);
		immutable aggPlan = classifySysV(*evaluation, declared.type);
		if (aggPlan.isFrameBacked && aggPlan.byteSize == 0) continue;
		immutable regClass = aggPlan.isFrameBacked ? RegisterClass.general : registerClassOf(*evaluation, declared.type);
		immutable index = cast(uint) fp.dynarray.size(state.values);
		if (!fp.dynarray.pushBack(state.values, ValueEntry(statement, ecrs.registry.invalidEntity, pos, index, noRegisterHint, noRegisterHint, aggPlan.isFrameBacked ? aggPlan.byteSize : 0, aggPlan.isFrameBacked ? aggPlan.alignBytes : 1, regClass))) return refuse(state);
	}
	if (state.result.vaCallBufBytes > 0)
		state.result.vaCallBufOffset = allocateAggregateSlot(state, state.result.vaCallBufBytes, 8);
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
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 2) {
		const requested = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[1]);
		if (requested !is null && requested.kind == doir.core.components.semantics.ComptimeKind.integer && requested.bits > alignBytes && requested.bits <= uint.max)
			alignBytes = cast(uint) requested.bits;
	}
	if (!fp.dynarray.pushBack(state.result.stackAllocations, StackAllocation([statement], 0, sizeBytes, alignBytes)))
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
		if (!checkShareTypes(state, statement, inputs.related[0], inputs.related[1], first, second)) return false;
		immutable rootA = findRoot(state, cast(uint) first);
		immutable rootB = findRoot(state, cast(uint) second);
		if (rootA != rootB) {
			immutable keep = rootA < rootB ? rootA : rootB;
			immutable drop = rootA < rootB ? rootB : rootA;
			state.values[drop].ufParent = keep;
			if (state.values[keep].hintReg == noRegisterHint) state.values[keep].hintReg = state.values[drop].hintReg;
		}
	}
	return true;
}

private bool checkShareTypes(ref Allocator state, ecrs.registry.EntityId statement, ecrs.registry.EntityId firstEntity, ecrs.registry.EntityId secondEntity, size_t firstIndex, size_t secondIndex) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const typeA = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, firstEntity);
	const typeB = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, secondEntity);
	if (typeA !is null && typeB !is null) {
		immutable sameType = doir.core.types.equivalent(*evaluation, typeA.type, typeB.type);
		if (evaluation.refused) return false;
		if (!sameType) {
			immutable doir.core.diagnostics.Related[2] related = [
				doir.core.diagnostics.Related([sourceOf(*store, firstEntity)], "first value bound here"),
				doir.core.diagnostics.Related([sourceOf(*store, secondEntity)], "second value bound here"),
			];
			cast(void) doir.core.evaluation.report(*evaluation, sourceOf(*store, statement), diagnose.Kind.error, "REG-Share: cannot share a register between values of different types", "ensure both operands of `compiler.assembler.share_register` have the same type", related[]);
			return false;
		}
	}
	if (state.values[firstIndex].regClass != state.values[secondIndex].regClass) {
		cast(void) doir.core.evaluation.report(*evaluation, sourceOf(*store, statement), diagnose.Kind.error, "REG-Share: cannot share a register between values of different register classes", "ensure both operands of `compiler.assembler.share_register` belong to the same register class");
		return false;
	}
	return true;
}

private bool collectPins(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related);
	foreach (statement; statements) {
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[128] builtinBuf;
		if (doir.core.profile.builtinPath(*evaluation, callee, builtinBuf) != "assembler.pin_register") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null || fp.dynarray.size(inputs.related) < 3) continue;
		immutable valueIndex = findValueIndex(state, inputs.related[1]);
		if (valueIndex == fp.pointer.notFound) continue;
		const regConstant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[2]);
		if (regConstant is null || regConstant.kind != doir.core.components.semantics.ComptimeKind.integer || regConstant.bits >= maxPhysicalRegs) {
			cast(void) doir.core.evaluation.report(*evaluation, sourceOf(*store, statement), diagnose.Kind.error, "REG-Phys: `compiler.assembler.pin_register` target register is out of range", "pass a valid physical register id below 320");
			return false;
		}
		immutable reg = cast(uint) regConstant.bits;
		immutable root = findRoot(state, cast(uint) valueIndex);
		if (state.values[root].pinnedReg != noRegisterHint && state.values[root].pinnedReg != reg) {
			immutable doir.core.diagnostics.Related[1] related = [
				doir.core.diagnostics.Related([sourceOf(*store, state.values[root].pinSite)], "first pinned to a different register here"),
			];
			cast(void) doir.core.evaluation.report(*evaluation, sourceOf(*store, statement), diagnose.Kind.error, "REG-Phys: values sharing a register cannot be pinned to different physical registers", "pin every member of a `compiler.assembler.share_register` group to the same physical register", related[]);
			return false;
		}
		state.values[root].pinnedReg = reg;
		state.values[root].pinSite = statement;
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
		if (const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement)) {
			foreach (extraTarget; fp.dynarray.slice(extra.related)) {
				immutable resolvedTarget = resolveLabelArgument(*store, extraTarget);
				immutable extraPos = labelPositionOf(state, resolvedTarget);
				if (extraPos != 0 && extraPos <= pos)
					if (!fp.dynarray.pushBack(state.loops, LoopRange(extraPos, pos))) return refuse(state);
			}
		}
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
			fresh.pinnedReg = state.values[root].pinnedReg;
			fresh.aggregateBytes = state.values[i].aggregateBytes;
			fresh.aggregateAlign = state.values[i].aggregateAlign;
			fresh.pinSite = state.values[root].pinSite;
			fresh.regClass = state.values[root].regClass;
			if (!fp.dynarray.pushBack(state.intervals, fresh)) return refuse(state);
		} else {
			auto iv = &state.intervals[intervalIndex];
			if (state.values[i].defPos < iv.start) iv.start = state.values[i].defPos;
			if (state.values[i].aggregateBytes > iv.aggregateBytes) iv.aggregateBytes = state.values[i].aggregateBytes;
			if (state.values[i].aggregateAlign > iv.aggregateAlign) iv.aggregateAlign = state.values[i].aggregateAlign;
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
		immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
		char[128] builtinBuf;
		const builtin = doir.core.profile.builtinPath(*state.evaluation, callee, builtinBuf);
		if (builtin == "assembler.share_register" || builtin == "assembler.pin_register") continue;
		if (doir.core.lowering.isIndirectCall(*state.lowered, statement)) {
			immutable calleeIndex = findValueIndex(state, callee);
			if (calleeIndex != fp.pointer.notFound) {
				auto calleeIv = &state.intervals[state.rootToInterval[findRoot(state, cast(uint) calleeIndex)]];
				if (pos > calleeIv.end) calleeIv.end = pos;
				if (pos < calleeIv.start) calleeIv.start = pos;
			}
		}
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

private bool validatePinConflicts(ref Allocator state) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	const intervals = fp.dynarray.slice(state.intervals);
	foreach (i; 0 .. intervals.length) {
		const left = &intervals[i];
		if (left.pinnedReg == noRegisterHint) continue;
		foreach (j; i + 1 .. intervals.length) {
			const right = &intervals[j];
			if (right.pinnedReg != left.pinnedReg || !intervalsOverlap(*left, *right)) continue;
			immutable doir.core.diagnostics.Related[1] related = [
				doir.core.diagnostics.Related([sourceOf(*store, left.pinSite)], "other live value pinned to the same register here"),
			];
			cast(void) doir.core.evaluation.report(*evaluation, sourceOf(*store, right.pinSite), diagnose.Kind.error, "REG-Phys: two simultaneously live values are pinned to the same physical register", "pin overlapping values to distinct registers or shorten one live range", related[]);
			return false;
		}
	}
	return true;
}

private bool overlapsPinned(ref const Allocator state, ref const Interval iv, uint reg) {
	foreach (ref other; fp.dynarray.slice(state.intervals))
		if (other.pinnedReg == reg && other.canonicalId != iv.canonicalId && intervalsOverlap(iv, other))
			return true;
	return false;
}

private bool runLinearScan(ref Allocator state) {
	immutable count = fp.dynarray.size(state.intervals);
	if (!fp.dynarray.resize(state.order, count)) return refuse(state);
	foreach (i; 0 .. count) state.order[i] = i;
	sortIntervalsByStart(state);

	bool[maxPhysicalRegs] inUse = false;
	foreach (index; fp.dynarray.slice(state.order)) {
		auto iv = &state.intervals[index];
		expireOldIntervals(state, iv.start, inUse);
		if (iv.aggregateBytes > 0) {
			immutable aggOffset = allocateAggregateSlot(state, iv.aggregateBytes, iv.aggregateAlign);
			iv.assigned = doir.core.components.lowering.PhysicalReg(aggOffset, doir.core.components.lowering.PhysicalReg.Kind.spill);
			iv.isAssigned = true;
			continue;
		}
		if (iv.pinnedReg != noRegisterHint) {
			assert(!inUse[iv.pinnedReg], "pinned register must be free after conflict validation and lookahead");
			iv.assigned = doir.core.components.lowering.PhysicalReg(iv.pinnedReg, doir.core.components.lowering.PhysicalReg.Kind.register);
			iv.isAssigned = true;
			inUse[iv.pinnedReg] = true;
			if (isCalleeSaved(*state.profile, iv.pinnedReg)) pushMaskBit(state.result.usedCalleeSavedMask, iv.pinnedReg);
			if (!insertActive(state, index)) return refuse(state);
			continue;
		}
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
	immutable leftPinned = left.pinnedReg != noRegisterHint;
	immutable rightPinned = right.pinnedReg != noRegisterHint;
	if (leftPinned != rightPinned) return leftPinned;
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
	const pool = poolForClass(*state.profile, iv.regClass);
	if (iv.hintReg != noRegisterHint && iv.hintReg < maxPhysicalRegs && !inUse[iv.hintReg] && !overlapsPinned(state, iv, iv.hintReg)) {
		if (!iv.crossesCall || isCalleeSaved(*state.profile, iv.hintReg))
			foreach (reg; pool)
				if (reg == iv.hintReg) return reg;
	}
	if (!iv.crossesCall) {
		foreach (reg; pool)
			if (reg < maxPhysicalRegs && !inUse[reg] && !isCalleeSaved(*state.profile, reg) && !overlapsPinned(state, iv, reg)) return reg;
	}
	foreach (reg; pool) {
		if (reg >= maxPhysicalRegs || inUse[reg] || overlapsPinned(state, iv, reg)) continue;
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
		if (cand.regClass != iv.regClass || cand.pinnedReg != noRegisterHint) continue;
		if (iv.crossesCall && !isCalleeSaved(*state.profile, cand.assigned.value)) continue;
		if (overlapsPinned(state, *iv, cand.assigned.value)) continue;
		if (cand.end > iv.end) {
			victimPos = i;
			break;
		}
	}
	immutable slotOffset = allocateSpillSlot(state, iv.regClass);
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

private uint allocateAggregateSlot(ref Allocator state, uint byteSize, uint alignBytes) {
	immutable minAlign = state.profile.spillAlignment == 0 ? 8 : state.profile.spillAlignment;
	immutable alignment = alignBytes > minAlign ? alignBytes : minAlign;
	if (alignment > state.result.stackFrameAlignment) state.result.stackFrameAlignment = alignment;
	immutable minBytes = state.profile.spillSlotBytes == 0 ? 8 : state.profile.spillSlotBytes;
	immutable paddedBytes = cast(uint) fp.algorithms.alignUp(byteSize < minBytes ? minBytes : byteSize, minAlign);
	immutable offset = cast(uint) fp.algorithms.alignUp(state.result.spillBytes, alignment);
	state.result.spillBytes = offset + paddedBytes;
	++state.result.spillSlotCount;
	return offset;
}

private uint allocateSpillSlot(ref Allocator state, RegisterClass regClass) {
	immutable slotBytes = regClass == RegisterClass.vector
		? (state.profile.vectorSpillSlotBytes == 0 ? 16 : state.profile.vectorSpillSlotBytes)
		: (state.profile.spillSlotBytes == 0 ? 8 : state.profile.spillSlotBytes);
	immutable alignment = regClass == RegisterClass.vector
		? (state.profile.vectorSpillAlignment == 0 ? 16 : state.profile.vectorSpillAlignment)
		: (state.profile.spillAlignment == 0 ? 8 : state.profile.spillAlignment);
	if (alignment > state.result.stackFrameAlignment) state.result.stackFrameAlignment = alignment;
	immutable offset = cast(uint) fp.algorithms.alignUp(state.result.spillBytes, alignment);
	state.result.spillBytes = offset + slotBytes;
	++state.result.spillSlotCount;
	return offset;
}


// --- pass 5: frame layout and store writes -----------------------------------

private bool layoutStackFrame(ref Allocator state) {
	uint cursor = state.result.spillBytes;
	foreach (ref slot; fp.dynarray.slice(state.result.stackAllocations)) {
		immutable alignVal = slot.alignBytes == 0 ? 1 : slot.alignBytes;
		if (alignVal > state.result.stackFrameAlignment) state.result.stackFrameAlignment = alignVal;
		cursor = cast(uint) fp.algorithms.alignUp(cursor, alignVal);
		slot.offset = cursor;
		cursor += slot.sizeBytes;
	}
	immutable frameAlign = state.result.stackFrameAlignment > 16 ? state.result.stackFrameAlignment : 16;
	state.result.stackFrameBytes = cast(uint) fp.algorithms.alignUp(cursor, frameAlign);
	return true;
}

private bool writeComponents(ref Allocator state, ComponentWrite writeMode) {
	auto store = state.evaluation.store;
	immutable target = state.profile.targetIndex;
	foreach (i, ref entry; fp.dynarray.slice(state.values)) {
		immutable root = findRoot(state, cast(uint) i);
		const iv = &state.intervals[state.rootToInterval[root]];
		assert(iv.isAssigned, "every interval received a physical register or spill slot");
		if (!fp.dynarray.pushBack(state.result.assignments, RegAssignment([entry.entity], iv.canonicalId, iv.assigned)))
			return refuse(state);
		if (writeMode == ComponentWrite.writeStore) {
			if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.VirtualReg)(*store, entry.entity, target, doir.core.components.lowering.VirtualReg(iv.canonicalId))
				|| !doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, entry.entity, target, iv.assigned))
				return refuse(state);
		}
	}
	if (writeMode == ComponentWrite.writeStore) {
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.FrameLayout)(*store, state.lowered.root, target, frameLayoutOf(*state.result)))
			return refuse(state);
		foreach (ref slot; fp.dynarray.slice(state.result.stackAllocations)) {
			if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.StackOffset)(*store, slot.statement, target, doir.core.components.lowering.StackOffset(cast(long) slot.offset)))
				return refuse(state);
		}
	}
	return true;
}

private void validateAllocation(ref const Allocator state, ComponentWrite writeMode) {
	const store = state.evaluation.store;
	immutable target = state.profile.targetIndex;
	const intervals = fp.dynarray.slice(state.intervals);
	foreach (i; 0 .. intervals.length) {
		const left = &intervals[i];
		if (left.pinnedReg != noRegisterHint) {
			assert(left.assigned.kind == doir.core.components.lowering.PhysicalReg.Kind.register, "pinned interval must stay in a register");
			assert(left.assigned.value == left.pinnedReg, "pinned interval must receive its pinned register");
		}
		if (left.assigned.kind != doir.core.components.lowering.PhysicalReg.Kind.register) continue;
		foreach (j; i + 1 .. intervals.length) {
			const right = &intervals[j];
			if (right.assigned.kind == doir.core.components.lowering.PhysicalReg.Kind.register && right.assigned.value == left.assigned.value)
				assert(!intervalsOverlap(*left, *right), "overlapping intervals must not share a physical register");
		}
	}
	if (writeMode != ComponentWrite.writeStore) return;
	foreach (i, ref entry; fp.dynarray.slice(state.values)) {
		uint root = cast(uint) i;
		while (state.values[root].ufParent != root) root = state.values[root].ufParent;
		const iv = &intervals[state.rootToInterval[root]];
		const vreg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(*store, entry.entity, target);
		const preg = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, entry.entity, target);
		assert(vreg !is null, "written VirtualReg exists");
		assert(vreg.id == iv.canonicalId, "written VirtualReg matches canonical interval id");
		assert(preg !is null, "written PhysicalReg exists");
		assert(preg.kind == iv.assigned.kind, "written PhysicalReg kind matches interval assignment");
		assert(preg.value == iv.assigned.value, "written PhysicalReg value matches interval assignment");
	}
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
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tpointer : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n\tdisable_lowering_provenance : () -> void\n"
		~ "\tassembler : namespace = {\n\t\tregister : type = comptime_base_type(%64, %64)\n\t\tpin_register : (T: type, value: T, reg: register) -> register\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu8 : alias = machine.u8\n\tu32 : alias = machine.u32\n\tu64 : alias = machine.u64\n\tf64 : alias = machine.f64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: type, v: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t\tallocate_aligned : (T: type, a: pointer_sized) -> _\n\t}\n"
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

@system unittest { // buildRegisterProfile builds unified and split banks, preserves order, excludes scratch, and handles refusal
	OwnedRegisterProfile unified;
	scope(exit) free(unified);
	immutable RegisterRange[4] mizuLike = [
		RegisterRange(RegisterRangeKind.argument, 22, 23),
		RegisterRange(RegisterRangeKind.callerSaved, 1, 2),
		RegisterRange(RegisterRangeKind.calleeSaved, 38, 39),
		RegisterRange(RegisterRangeKind.scratch, 17, 18),
	];
	assert(buildRegisterProfile(mizuLike[], unified, 2), "unified profile builds cleanly");
	const uView = profileOf(unified);
	assert(uView.targetIndex == 2, "target index propagated");
	assert(uView.unifiedArgSlots, "omitting float ranges shares the general bank");
	assert(uView.generalRegs == [1, 2, 38, 39], "caller-saved and callee-saved allocated without clobbering ABI arg regs");
	assert(uView.generalArgRegs == [22, 23], "argument regs preserved separately");
	assert(uView.floatRegs == uView.generalRegs, "float pool mirrors general pool");
	assert(uView.generalScratchRegs == [17, 18], "scratch regs captured");
	assert(isCalleeSaved(uView, 38), "callee-saved bit set for 38");
	assert(!isCalleeSaved(uView, 1), "caller-saved bit clear for 1");

	OwnedRegisterProfile split;
	scope(exit) free(split);
	immutable RegisterRange[9] x64Like = [
		RegisterRange(RegisterRangeKind.argument, 7, 7),
		RegisterRange(RegisterRangeKind.argument, 6, 6),
		RegisterRange(RegisterRangeKind.scratch, 10, 11),
		RegisterRange(RegisterRangeKind.callerSaved, 7, 7),
		RegisterRange(RegisterRangeKind.callerSaved, 6, 6),
		RegisterRange(RegisterRangeKind.callerSaved, 10, 11),
		RegisterRange(RegisterRangeKind.calleeSaved, 3, 3),
		RegisterRange(RegisterRangeKind.floatArgument, 16, 17),
		RegisterRange(RegisterRangeKind.floatScratch, 30, 31),
	];
	assert(buildRegisterProfile(x64Like[], split), "split float profile builds cleanly");
	const sView = profileOf(split);
	assert(!sView.unifiedArgSlots, "float ranges enable split arg slots");
	assert(sView.generalRegs == [7, 6, 3], "scratch regs excluded from allocatable pool");
	assert(sView.floatRegs == [16, 17], "float pool falls back to floatArgument when no floatCallerSaved declared");
	assert(sView.floatScratchRegs == [30, 31], "float scratch regs captured");

	immutable RegisterRange[1] bad = [RegisterRange(RegisterRangeKind.callerSaved, 5, 3)];
	assert(!buildRegisterProfile(bad[], split), "inverted range rejected");
	immutable RegisterRange[1] oob = [RegisterRange(RegisterRangeKind.callerSaved, 0, maxPhysicalRegs)];
	assert(!buildRegisterProfile(oob[], split), "out-of-range register rejected");

	OwnedRegisterProfile refused;
	auto previous = fp.testing.limitAllocations(1);
	assert(!buildRegisterProfile(x64Like[], refused), "refused profile build fails cleanly");
	fp.testing.restoreAllocator(previous);
	assert(fp.dynarray.size(refused.generalRegs) == 0, "refused profile cleaned up");
}

@system unittest { // pin_register enforces fixed registers, allows non-overlapping reuse, and rejects conflicts
	Fixture fixture;
	openFixture(fixture, "pinned_ok : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tr7 : compiler.assembler.register = 7\n"
		~ "\tsum : std.u64 = std.integer.add(a, b)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, sum, r7)\n"
		~ "\tmid : std.u64 = std.integer.add(sum, a)\n"
		~ "\tprod : std.u64 = std.integer.add(mid, b)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, prod, r7)\n"
		~ "\t_ : _ = std.return(prod)\n}\n"
		~ "pinned_conflict : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tr3 : compiler.assembler.register = 3\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, a, r3)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, b, r3)\n"
		~ "\tsum : std.u64 = std.integer.add(a, b)\n"
		~ "\t_ : _ = std.return(sum)\n}\n"
		~ "share_pin_conflict : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tr3 : compiler.assembler.register = 3\n"
		~ "\tr6 : compiler.assembler.register = 6\n"
		~ "\t_ : std.u64 = compiler.assembler.share_register(a, b)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, a, r3)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, b, r6)\n"
		~ "\tsum : std.u64 = std.integer.add(a, b)\n"
		~ "\t_ : _ = std.return(sum)\n}\n");
	scope(exit) closeFixture(fixture);

	const root = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program);
	static immutable uint[1] oneReg = [7];
	RegisterProfile tiny;
	tiny.generalRegs = oneReg[];
	tiny.generalArgRegs = oneReg[];
	tiny.floatRegs = oneReg[];

	// Even with a single-register pool, pinned `sum` and `prod` get reg 7 while overlapping `a` spills cleanly.
	doir.core.lowering.LoweredFunction loweredOk;
	scope(exit) doir.core.lowering.free(fixture.store, loweredOk);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, root.related[0], null, loweredOk) == doir.core.lowering.Lowered.done, "pinned_ok lowers");
	AllocationResult okResult;
	scope(exit) free(okResult);
	assert(allocate(fixture.evaluation, loweredOk, tiny, okResult), "pinned_ok allocates with single-reg pool");
	assert(okResult.spillSlotCount > 0, "unpinned parameter spilled to make room for pin");

	// Overlapping pins to the same register fail with REG-Phys.
	doir.core.lowering.LoweredFunction loweredConflict;
	scope(exit) doir.core.lowering.free(fixture.store, loweredConflict);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, root.related[1], null, loweredConflict) == doir.core.lowering.Lowered.done, "pinned_conflict lowers");
	AllocationResult badResult;
	scope(exit) free(badResult);
	const x64Profile = x64RegisterProfile();
	immutable beforeOverlap = fp.dynarray.size(fixture.evaluation.diagnostics);
	assert(!allocate(fixture.evaluation, loweredConflict, x64Profile, badResult), "overlapping pin rejected");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == beforeOverlap + 1, "one REG-Phys diagnostic reported");
	assert(fp.string.startsWith(fp.string.slice(fixture.evaluation.diagnostics[$ - 1].message), "REG-Phys:"), "diagnostic carries REG-Phys tag");

	// Conflicting pins inside a share_register group fail with REG-Phys.
	doir.core.lowering.LoweredFunction loweredSharePin;
	scope(exit) doir.core.lowering.free(fixture.store, loweredSharePin);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, root.related[2], null, loweredSharePin) == doir.core.lowering.Lowered.done, "share_pin_conflict lowers");
	immutable beforeSharePin = fp.dynarray.size(fixture.evaluation.diagnostics);
	assert(!allocate(fixture.evaluation, loweredSharePin, x64Profile, badResult), "conflicting share_register pins rejected");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == beforeSharePin + 1, "one REG-Phys share conflict diagnostic reported");
	assert(fp.string.startsWith(fp.string.slice(fixture.evaluation.diagnostics[$ - 1].message), "REG-Phys:"), "share conflict carries REG-Phys tag");
}

@system unittest { // REG-Share rejects structurally different types and seeded tight pools satisfy allocation invariants
	Fixture fixture;
	openFixture(fixture, "mixed : (a: std.u64, b: std.u32) -> std.u64 = {\n"
		~ "\t_ : _ = std.return(a)\n}\n"
		~ "seeded : (a: std.u64, b: std.u64, c: std.u64, d: std.u64) -> std.u64 = {\n"
		~ "\tr3 : compiler.assembler.register = 3\n"
		~ "\ts1 : std.u64 = std.integer.add(a, b)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, s1, r3)\n"
		~ "\ts2 : std.u64 = std.integer.add(c, d)\n"
		~ "\ts3 : std.u64 = std.integer.add(s1, s2)\n"
		~ "\ts4 : std.u64 = std.integer.add(s3, a)\n"
		~ "\t_ : _ = std.return(s4)\n}\n");
	scope(exit) closeFixture(fixture);

	const root = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program);
	doir.core.lowering.LoweredFunction loweredMixed;
	scope(exit) doir.core.lowering.free(fixture.store, loweredMixed);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, root.related[0], null, loweredMixed) == doir.core.lowering.Lowered.done, "mixed lowers");

	// Inject a detached share_register between u64 and u32 parameters to test REG-Share type checking directly.
	immutable shareStmt = ecrs.context.addEntity(fixture.store);
	assert(fp.dynarray.pushBack(loweredMixed.created, shareStmt), "tracks synthetic share");
	immutable compilerNs = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.evaluation.levels[$ - 1]).related[8];
	immutable asmNs = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, compilerNs).related[$ - 1];
	immutable shareDecl = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, asmNs).related[2];
	doir.core.components.ast.FunctionInputs shareInputs;
	assert(fp.dynarray.pushBack(shareInputs.related, loweredMixed.parameters[0]), "adds first share input");
	assert(fp.dynarray.pushBack(shareInputs.related, loweredMixed.parameters[1]), "adds second share input");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Call)(fixture.store, shareStmt, doir.core.components.ast.Call([shareDecl])), "sets call");
	assert(ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, shareStmt, shareInputs), "sets inputs");
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(fixture.store, loweredMixed.root).related, shareStmt), "appends synthetic share");

	AllocationResult badShare;
	scope(exit) free(badShare);
	const x64Profile = x64RegisterProfile();
	immutable beforeShare = fp.dynarray.size(fixture.evaluation.diagnostics);
	assert(!allocate(fixture.evaluation, loweredMixed, x64Profile, badShare), "u64/u32 share_register rejected");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == beforeShare + 1, "one REG-Share diagnostic reported");
	assert(fp.string.startsWith(fp.string.slice(fixture.evaluation.diagnostics[$ - 1].message), "REG-Share:"), "diagnostic carries REG-Share tag");

	// Seeded permutations of tiny register pools all satisfy validateAllocation invariants.
	doir.core.lowering.LoweredFunction loweredSeeded;
	scope(exit) doir.core.lowering.free(fixture.store, loweredSeeded);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, root.related[1], null, loweredSeeded) == doir.core.lowering.Lowered.done, "seeded lowers");
	ulong seed = 0x5EED_900D_1234_5678UL;
	foreach (trial; 0 .. 16) {
		uint[4] regs = [7, 6, 2, 3];
		foreach (i; 0 .. regs.length) {
			seed = seed * 6_364_136_223_846_793_005UL + 1_442_695_040_888_963_407UL;
			immutable swapIdx = cast(size_t) ((seed >> 33) % regs.length);
			immutable saved = regs[i];
			regs[i] = regs[swapIdx];
			regs[swapIdx] = saved;
		}
		immutable poolLen = 1 + (trial % 4);
		RegisterProfile prof;
		prof.generalRegs = regs[0 .. poolLen];
		prof.floatRegs = regs[0 .. poolLen];
		prof.generalArgRegs = regs[0 .. poolLen];
		prof.calleeSavedMask[0] = 1UL << 3;
		AllocationResult trialResult;
		scope(exit) free(trialResult);
		assert(allocate(fixture.evaluation, loweredSeeded, prof, trialResult), "seeded tight allocation succeeds");
	}
	static assert(ecrs.registry.hasRemapEntities!StackAllocation, "StackAllocation implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!RegAssignment, "RegAssignment implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AllocationResult, "AllocationResult implements remapEntities");
}

@system unittest { // vector register ranges build split Mizu vs shared x86-64 banks and classify half-floats and vectors
	OwnedRegisterProfile mizuVec;
	scope(exit) free(mizuVec);
	immutable RegisterRange[8] mizuRanges = [
		RegisterRange(RegisterRangeKind.argument, 22, 29),
		RegisterRange(RegisterRangeKind.callerSaved, 1, 16),
		RegisterRange(RegisterRangeKind.calleeSaved, 30, 37),
		RegisterRange(RegisterRangeKind.scratch, 17, 20),
		RegisterRange(RegisterRangeKind.vectorArgument, 256, 263),
		RegisterRange(RegisterRangeKind.vectorCallerSaved, 256, 271),
		RegisterRange(RegisterRangeKind.vectorCalleeSaved, 272, 283),
		RegisterRange(RegisterRangeKind.vectorScratch, 284, 287),
	];
	assert(buildRegisterProfile(mizuRanges[], mizuVec), "Mizu vector profile builds cleanly");
	const mView = profileOf(mizuVec);
	assert(mView.unifiedArgSlots, "scalar float shares general bank on Mizu");
	assert(!mView.vectorSharesFloatBank, "Mizu v0..v31 vector bank is separate from scalar bank");
	assert(mView.vectorArgRegs.length == 8, "Mizu exposes 8 vector argument regs");
	assert(mView.vectorReturnReg == 256, "Mizu returns vectors in v0");
	assert(isCalleeSaved(mView, 272), "Mizu v16 is callee-saved");
	assert(!isCalleeSaved(mView, 256), "Mizu v0 is caller-saved");

	OwnedRegisterProfile x64Vec;
	scope(exit) free(x64Vec);
	immutable RegisterRange[8] x64Ranges = [
		RegisterRange(RegisterRangeKind.argument, 7, 7),
		RegisterRange(RegisterRangeKind.callerSaved, 7, 7),
		RegisterRange(RegisterRangeKind.scratch, 10, 11),
		RegisterRange(RegisterRangeKind.floatArgument, 16, 23),
		RegisterRange(RegisterRangeKind.floatCallerSaved, 16, 28),
		RegisterRange(RegisterRangeKind.floatScratch, 29, 30),
		RegisterRange(RegisterRangeKind.vectorArgument, 16, 23),
		RegisterRange(RegisterRangeKind.vectorCallerSaved, 16, 28),
	];
	assert(buildRegisterProfile(x64Ranges[], x64Vec), "x86-64 shared XMM vector profile builds cleanly");
	const xView = profileOf(x64Vec);
	assert(!xView.unifiedArgSlots, "x86-64 splits GPR and XMM args");
	assert(xView.vectorSharesFloatBank, "x86-64 vector bank shares XMM argument slots with floats");
	assert(xView.vectorReturnReg == 16, "x86-64 returns vectors in xmm0");

	Fixture fixture;
	openFixture(fixture, "f32_t : alias = machine.f32\n"
		~ "f16_t : alias = machine.f16\n"
		~ "bf16_t : alias = machine.bf16\n"
		~ "v4f32 : type = compiler.pointer(f32_t)\n");
	scope(exit) closeFixture(fixture);
	const root = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program);
	assert(registerClassOf(fixture.evaluation, root.related[0]) == RegisterClass.floating, "f32 uses floating bank");
	assert(registerClassOf(fixture.evaluation, root.related[1]) == RegisterClass.general, "f16 scalar stays in general bank");
	assert(registerClassOf(fixture.evaluation, root.related[2]) == RegisterClass.general, "bf16 scalar stays in general bank");
	const v4Def = doir.core.types.demandThrough(fixture.evaluation, root.related[3]);
	doir.core.components.types.PointerInformation ptrInfo = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(fixture.store, v4Def);
	ptrInfo.kind = doir.core.components.types.PointerKind.vector;
	ptrInfo.elementCount = 4;
	assert(ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(fixture.store, v4Def, ptrInfo), "writes vector PointerInformation");
	assert(registerClassOf(fixture.evaluation, root.related[3]) == RegisterClass.vector, "vector type uses vector bank");
}

@system unittest { // CFG-Edge: ExtraSuccessor statements clobber caller-saved regs across forward unwind edges and extend intervals across backward edges
	Fixture fixture;
	openFixture(fixture, "unwind_live : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tloop_top : std.meta.entity = std.place_label()\n"
		~ "\tsum : std.u64 = std.integer.add(a, b)\n"
		~ "\tnext : std.u64 = std.integer.add(sum, a)\n"
		~ "\tlanding : std.meta.entity = std.place_label()\n"
		~ "\tout : std.u64 = std.integer.add(next, b)\n"
		~ "\t_ : _ = std.return(out)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable fnEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	const bodyStmts = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fnEntity).related);
	immutable loopTop = bodyStmts[0];
	immutable sumStmt = bodyStmts[1];
	immutable nextStmt = bodyStmts[2];
	immutable landing = bodyStmts[3];
	auto sumExtra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(fixture.store, sumStmt);
	assert(sumExtra !is null, "creates forward ExtraSuccessor component");
	assert(fp.dynarray.pushBack(sumExtra.related, landing), "attaches forward landing pad ExtraSuccessor");
	auto backExtra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(fixture.store, nextStmt);
	assert(backExtra !is null, "creates backward ExtraSuccessor component");
	assert(fp.dynarray.pushBack(backExtra.related, loopTop), "attaches backward loop ExtraSuccessor");

	doir.core.lowering.LoweredFunction lowered;
	scope(exit) doir.core.lowering.free(fixture.store, lowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, fnEntity, null, lowered) == doir.core.lowering.Lowered.done, "lowers function");
	const profile = x64RegisterProfile(X64Abi.systemV);
	AllocationResult allocated;
	scope(exit) free(allocated);
	assert(allocate(fixture.evaluation, lowered, profile, allocated), "allocates registers with ExtraSuccessor");
	immutable paramB = lowered.parameters[1];
	const pregB = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(fixture.store, paramB, profile.targetIndex);
	assert(pregB !is null, "parameter b receives a physical assignment");
	assert(pregB.kind == doir.core.components.lowering.PhysicalReg.Kind.spill || isCalleeSaved(profile, pregB.value), "live value crossing ExtraSuccessor avoids caller-saved registers");
}

@system unittest { // System V AMD64 psABI §3.2.3 aggregate classifier covers int/float/mixed/large/array/unaligned-packed layouts
	Fixture fixture;
	openFixture(fixture, "Int8 : type = { a : machine.i32 ; b : machine.i32 ; }\n"
		~ "Int12 : type = { a : machine.i32 ; b : machine.i32 ; c : machine.i32 ; }\n"
		~ "Flt16 : type = { x : machine.f64 ; y : machine.f64 ; }\n"
		~ "MixIF : type = { k : machine.i64 ; v : machine.f64 ; }\n"
		~ "MixFI : type = { v : machine.f64 ; k : machine.i64 ; }\n"
		~ "MixSub : type = { a : machine.i32 ; b : machine.f32 ; c : machine.f64 ; }\n"
		~ "Big24 : type = { a : machine.i64 ; b : machine.i64 ; c : machine.i64 ; }\n"
		~ "Unaligned : type = { pad : machine.u8 ; wide : machine.u64 ; }\n"
		~ "ArrF64 : type = compiler.pointer(machine.f64)\n");
	scope(exit) closeFixture(fixture);

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related);
	immutable pInt8 = classifySysV(fixture.evaluation, decls[0]);
	assert(pInt8.isAggregate, "Int8 is an aggregate");
	assert(!pInt8.isMemory, "Int8 fits in registers");
	assert(pInt8.byteSize == 8, "Int8 is 8 bytes");
	assert(pInt8.eightbyteCount == 1, "Int8 uses one eightbyte");
	assert(pInt8.eightbytes[0] == SysVClass.integer, "Int8 classifies as INTEGER");

	immutable pInt12 = classifySysV(fixture.evaluation, decls[1]);
	assert(pInt12.byteSize == 12, "Int12 is 12 bytes");
	assert(pInt12.eightbyteCount == 2, "Int12 uses two eightbytes");
	assert(pInt12.eightbytes[0] == SysVClass.integer, "Int12 low eightbyte is INTEGER");
	assert(pInt12.eightbytes[1] == SysVClass.integer, "Int12 high eightbyte is INTEGER");

	immutable pFlt16 = classifySysV(fixture.evaluation, decls[2]);
	assert(pFlt16.eightbyteCount == 2, "Flt16 uses two eightbytes");
	assert(pFlt16.eightbytes[0] == SysVClass.sse, "Flt16 first eightbyte is SSE");
	assert(pFlt16.eightbytes[1] == SysVClass.sse, "Flt16 second eightbyte is SSE");

	immutable pMixIF = classifySysV(fixture.evaluation, decls[3]);
	assert(pMixIF.eightbytes[0] == SysVClass.integer, "MixIF first eightbyte is INTEGER");
	assert(pMixIF.eightbytes[1] == SysVClass.sse, "MixIF second eightbyte is SSE");

	immutable pMixFI = classifySysV(fixture.evaluation, decls[4]);
	assert(pMixFI.eightbytes[0] == SysVClass.sse, "MixFI first eightbyte is SSE");
	assert(pMixFI.eightbytes[1] == SysVClass.integer, "MixFI second eightbyte is INTEGER");

	immutable pMixSub = classifySysV(fixture.evaluation, decls[5]);
	assert(pMixSub.eightbytes[0] == SysVClass.integer, "INTEGER dominates SSE within one eightbyte");
	assert(pMixSub.eightbytes[1] == SysVClass.sse, "MixSub second eightbyte stays SSE");

	immutable pBig24 = classifySysV(fixture.evaluation, decls[6]);
	assert(pBig24.isMemory, "24-byte struct classifies as MEMORY");
	assert(pBig24.byteSize == 24, "Big24 reports 24 bytes");

	immutable unalignedEntity = doir.core.types.demandThrough(fixture.evaluation, decls[7]);
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(fixture.store, unalignedEntity, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Packed)), "marks Unaligned packed");
	immutable pUnaligned = classifySysV(fixture.evaluation, unalignedEntity);
	assert(pUnaligned.isMemory, "packed struct with unaligned 8-byte field classifies as MEMORY");

	immutable arrEntity = doir.core.types.demandThrough(fixture.evaluation, decls[8]);
	doir.core.components.types.PointerInformation arrInfo = ecrs.context.getComponent!(doir.core.components.types.PointerInformation)(fixture.store, arrEntity);
	arrInfo.kind = doir.core.components.types.PointerKind.array;
	arrInfo.elementCount = 2;
	assert(ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(fixture.store, arrEntity, arrInfo), "marks fixed f64[2] array");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(fixture.store, arrEntity, doir.core.components.ast.TypeDefinition(128, 64, doir.core.components.ast.ReservedUnique.structural)), "sets array layout");
	immutable pArr = classifySysV(fixture.evaluation, arrEntity);
	assert(!pArr.isMemory, "16-byte f64[2] array passes in SSE registers");
	assert(pArr.eightbyteCount == 2, "f64[2] uses two eightbytes");
	assert(pArr.eightbytes[0] == SysVClass.sse, "f64[2] low eightbyte is SSE");
	assert(pArr.eightbytes[1] == SysVClass.sse, "f64[2] high eightbyte is SSE");
	assert(!classifySysV(fixture.evaluation, doir.core.resolution.builtinNamed(fixture.evaluation, "void")).isAggregate, "zero-size builtin void is not an aggregate");
}

@system unittest { // System V AMD64 psABI §3.2.3 wide scalar (u128, i128, f80) and x87/_Complex long double classification
	Fixture fixture;
	openFixture(fixture,
		"SingleLD : type = { x : machine.f80 ; }\n"
		~ "UnionLD : type = { a : machine.f80 ; b : machine.u128 ; }\n"
		~ "PairLD : type = { re : machine.f80 ; im : machine.f80 ; }\n"
		~ "ComplexLD : type = { re : machine.f80 ; im : machine.f80 ; }\n"
		~ "ComplexF64 : type = { re : machine.f64 ; im : machine.f64 ; }\n"
		~ "WideFields : type = { u : machine.u128 ; i : machine.i128 ; f : machine.f80 ; }\n");
	scope(exit) closeFixture(fixture);

	const decls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related);
	immutable singleLd = doir.core.types.demandThrough(fixture.evaluation, decls[0]);
	immutable unionLd = doir.core.types.demandThrough(fixture.evaluation, decls[1]);
	immutable pairLd = doir.core.types.demandThrough(fixture.evaluation, decls[2]);
	immutable complexLd = doir.core.types.demandThrough(fixture.evaluation, decls[3]);
	immutable complexF64 = doir.core.types.demandThrough(fixture.evaluation, decls[4]);
	immutable wideFields = doir.core.types.demandThrough(fixture.evaluation, decls[5]);
	const wideFieldDecls = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, wideFields).related);
	immutable u128Type = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, wideFieldDecls[0]).type;
	immutable i128Type = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, wideFieldDecls[1]).type;
	immutable f80Type = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, wideFieldDecls[2]).type;
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(fixture.store, unionLd, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Union)), "marks UnionLD union");
	if (unionLd < fp.dynarray.size(fixture.evaluation.layouts))
		fixture.evaluation.layouts[unionLd].valid = false;
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(fixture.store, complexLd, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Complex)), "marks ComplexLD complex");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Flags)(fixture.store, complexF64, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Complex)), "marks ComplexF64 complex");

	immutable pU128 = classifySysV(fixture.evaluation, u128Type);
	assert(pU128.isWideScalar, "u128 is a wide scalar");
	assert(pU128.isFrameBacked, "u128 is frame-backed");
	assert(!pU128.isMemory, "u128 passes in integer registers");
	assert(pU128.byteSize == 16, "u128 is 16 bytes");
	assert(pU128.alignBytes == 16, "u128 is 16-byte aligned");
	assert(pU128.eightbyteCount == 2, "u128 spans two eightbytes");
	assert(pU128.eightbytes[0] == SysVClass.integer, "u128 low eightbyte is INTEGER");
	assert(pU128.eightbytes[1] == SysVClass.integer, "u128 high eightbyte is INTEGER");
	assert(pU128.returnKind == SysVReturnKind.normal, "u128 returns in rax:rdx");

	immutable pI128 = classifySysV(fixture.evaluation, i128Type);
	assert(pI128.isWideScalar, "i128 is a wide scalar");
	assert(!pI128.isMemory, "i128 passes in registers");
	assert(pI128.returnKind == SysVReturnKind.normal, "i128 returns in rax:rdx");

	immutable pF80 = classifySysV(fixture.evaluation, f80Type);
	assert(pF80.isWideScalar, "f80 is a wide scalar");
	assert(pF80.isMemory, "f80 passes on stack");
	assert(!pF80.usesSret, "f80 does not use sret");
	assert(pF80.byteSize == 16, "f80 is 16 bytes");
	assert(pF80.alignBytes == 16, "f80 is 16-byte aligned");
	assert(pF80.returnKind == SysVReturnKind.x87, "f80 returns in x87 st(0)");

	immutable pSingle = classifySysV(fixture.evaluation, singleLd);
	assert(pSingle.isAggregate, "SingleLD is an aggregate");
	assert(pSingle.isMemory, "SingleLD passes on stack");
	assert(!pSingle.usesSret, "SingleLD does not use sret");
	assert(pSingle.returnKind == SysVReturnKind.x87, "struct { f80 } returns in x87 st(0)");

	immutable pUnion = classifySysV(fixture.evaluation, unionLd);
	assert(pUnion.isAggregate, "UnionLD is an aggregate");
	assert(!pUnion.isMemory, "UnionLD passes in registers");
	assert(pUnion.eightbytes[0] == SysVClass.integer, "UnionLD low eightbyte merges to INTEGER");
	assert(pUnion.eightbytes[1] == SysVClass.integer, "UnionLD high eightbyte merges to INTEGER");

	immutable pPair = classifySysV(fixture.evaluation, pairLd);
	assert(pPair.isAggregate, "PairLD is an aggregate");
	assert(pPair.isMemory, "PairLD passes on stack");
	assert(pPair.usesSret, "plain struct { f80, f80 } uses hidden sret");
	assert(pPair.returnKind == SysVReturnKind.sret, "plain struct { f80, f80 } returnKind is sret");

	immutable pComplexLd = classifySysV(fixture.evaluation, complexLd);
	assert(pComplexLd.isAggregate, "ComplexLD is an aggregate");
	assert(pComplexLd.isMemory, "ComplexLD passes on stack");
	assert(!pComplexLd.usesSret, "_Complex long double does not use sret");
	assert(pComplexLd.returnKind == SysVReturnKind.complexX87, "_Complex long double returns in st(0)/st(1)");

	immutable pComplexF64 = classifySysV(fixture.evaluation, complexF64);
	assert(pComplexF64.isAggregate, "ComplexF64 is an aggregate");
	assert(!pComplexF64.isMemory, "ComplexF64 passes in XMM registers");
	assert(pComplexF64.eightbytes[0] == SysVClass.sse, "ComplexF64 low eightbyte is SSE");
	assert(pComplexF64.eightbytes[1] == SysVClass.sse, "ComplexF64 high eightbyte is SSE");
}

@system unittest { // stack.allocate_aligned aligns slot offsets and bumps stackFrameAlignment and stackFrameBytes
	Fixture fixture;
	openFixture(fixture,
		"u8_ptr : type = compiler.pointer(std.u8)\n"
		~ "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "aligned_fn : (v: std.u64) -> std.u64 = {\n"
		~ "\tc64 : std.pointer_sized = 64\n"
		~ "\tpad : u8_ptr = std.stack.allocate(std.u8)\n"
		~ "\tslot : u64_ptr = std.stack.allocate_aligned(std.u64, c64)\n"
		~ "\t_ : std.u64 = std.pointers.store(slot, v)\n"
		~ "\tout : std.u64 = std.pointers.load(slot)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n");
	scope(exit) closeFixture(fixture);
	immutable functionEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[2];
	doir.core.lowering.LoweredFunction lowered;
	scope(exit) doir.core.lowering.free(fixture.store, lowered);
	assert(doir.core.lowering.lowerFunction(fixture.evaluation, functionEntity, null, lowered) == doir.core.lowering.Lowered.done, "lowers aligned_fn");
	const profile = x64RegisterProfile();
	AllocationResult result;
	scope(exit) free(result);
	assert(allocate(fixture.evaluation, lowered, profile, result), "allocates registers and aligned stack frame");
	assert(fp.dynarray.size(result.stackAllocations) == 2, "records both stack allocations");
	assert(result.stackAllocations[1].alignBytes == 64, "second slot carries 64-byte alignment");
	assert((result.stackAllocations[1].offset & 63) == 0, "second slot offset is 64-byte aligned");
	assert(result.stackFrameAlignment == 64, "frame records 64-byte required alignment");
	assert((result.stackFrameBytes & 63) == 0, "frame size is a 64-byte multiple");
	assert(result.stackFrameBytes >= 128, "frame size accommodates aligned slots");
}
