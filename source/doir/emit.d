/// Query-owned per-function lowering, register allocation, and machine emission (`roadmap.md` Phase 9).
/// `LowerFunction`, `AllocateRegisters`, and `EmitFunction` memoize each function specialization independently on `doir.query`, writing per-target `VirtualReg` and `PhysicalReg` through `producePerTarget` and emitting each function into an isolated `doir.emission.Contribution` so an edit re-emits only affected functions (`REG-Virt`, `REG-Phys`, `O-Fixup`).
/// Spilled operands and outputs are automatically materialized around each statement through optional `compiler_impl.load_spill` and `compiler_impl.store_spill` hooks into declared scratch registers, and cycle-safe parallel copies move incoming arguments and call arguments without clobbering overlapping registers.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitState state;
/// scope(exit) free(state);
/// assert(targetProfile(state, ecrs.registry.invalidEntity) is null);
/// ---
module doir.emit;

static import diagnose;
static import doir.components.lowering;
static import doir.components.query;
static import doir.comptime;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.emission;
static import doir.jit_loader;
static import doir.lowering;
static import doir.passes;
static import doir.query;
static import doir.semantics;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.mutation;
static import std.typecons;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum comptime specialization entries carried inline in one `FunctionKey` (`C-Specialize`).
enum size_t maxSpecializationKeys = 8;

/// Maximum nesting depth of machine emitter bodies and helper calls (`REC-Bound`).
enum size_t maxMachineDepth = 64;

/// Maximum runtime arguments bound in one machine emitter call or parallel-copy group.
enum size_t maxMachineArguments = 32;

/// One comptime specialization argument bound in a `FunctionKey` (`C-Specialize`).
struct SpecializationEntry {
	mixin ecrs.relation.Relates!"parameter" ParamRel;
	doir.core.components.semantics.Comptime value; /// Comptime value bound to `parameter`.

	/// Remaps entity ids held in `parameter` and `value` (`E-Remap`).
	///
	/// Params:
	///   self = Entry to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// SpecializationEntry entry = SpecializationEntry([1]);
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// SpecializationEntry.remapEntities(entry, remap[]);
	/// assert(entry.parameter == 3);
	/// ---
	static void remapEntities(ref SpecializationEntry self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		ParamRel.remapEntities(self, remap);
		doir.core.components.semantics.Comptime.remapEntities(self.value, remap);
	}
}

/// Bit-moveable memoization key identifying one function specialization (or program root) on one target.
struct FunctionKey {
	mixin ecrs.relation.Relates!("routine", "target") HeaderRel;
	size_t targetIndex = 0; /// Per-target component index in `doir.components.lowering`.
	size_t keyCount = 0; /// Active specialization entries in `keys[0 .. keyCount]`.
	SpecializationEntry[maxSpecializationKeys] keys; /// Inline comptime parameter bindings (`C-Specialize`).

	/// Remaps every entity id held in `self` (`E-Remap`).
	///
	/// Params:
	///   self = Key to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// FunctionKey key;
	/// key.routine = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 5];
	/// FunctionKey.remapEntities(key, remap[]);
	/// assert(key.routine == 5);
	/// ---
	static void remapEntities(ref FunctionKey self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		HeaderRel.remapEntities(self, remap);
		foreach (i; 0 .. self.keyCount) SpecializationEntry.remapEntities(self.keys[i], remap);
	}
}

/// Memoized value of `LowerFunction`: detached flat standard-DOIR IR owned by the query.
struct LoweredResult {
	mixin ecrs.relation.Relates!"pendingAt" PendingRel;
	doir.core.lowering.Lowered outcome = doir.core.lowering.Lowered.done; /// Lowering outcome.
	doir.core.lowering.LoweredFunction lowered; /// Detached lowered IR whose entities live in `CreatedEntities`.
	string pendingReason; /// Static reason string when `outcome == pending`.
	size_t runtimeLines = 0; /// Count of source `Runtime` lines when lowering a program root.

	/// Remaps every entity id inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Result to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// LoweredResult result;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// LoweredResult.remapEntities(result, remap[]);
	/// assert(result.pendingAt == ecrs.registry.invalidEntity);
	/// ---
	static void remapEntities(ref LoweredResult self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		PendingRel.remapEntities(self, remap);
		doir.core.lowering.LoweredFunction.remapEntities(self.lowered, remap);
	}

	/// Hashes lowered outcome and root metadata for `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Result to hash.
	/// Returns: 64-bit content hash.
	///
	/// Examples:
	/// ---
	/// LoweredResult result;
	/// assert(LoweredResult.contentHash(result) == LoweredResult.contentHash(result));
	/// ---
	static size_t contentHash(ref const LoweredResult self) @nogc nothrow {
		ulong hash = fp.algorithms.chainStart;
		hash = fp.algorithms.combine(hash, cast(ulong) self.outcome);
		hash = fp.algorithms.combine(hash, self.pendingAt);
		hash = fp.algorithms.combine(hash, self.lowered.source);
		hash = fp.algorithms.combine(hash, self.lowered.root);
		hash = fp.algorithms.combine(hash, self.runtimeLines);
		return cast(size_t) hash;
	}

	/// Compares two lowered results for `fp.lifecycle.equal`.
	///
	/// Params:
	///   first = First lowered result.
	///   second = Second lowered result.
	/// Returns: True when both results are structurally equal.
	///
	/// Examples:
	/// ---
	/// LoweredResult left, right;
	/// assert(LoweredResult.equal(left, right));
	/// ---
	static bool equal(ref const LoweredResult first, ref const LoweredResult second) @nogc nothrow {
		return LowerFunction.valueEqual(first, second);
	}

	/// Frees heap arrays owned by `lowered`; the query engine strips detached entities via `CreatedEntities`.
	///
	/// Examples:
	/// ---
	/// LoweredResult result;
	/// result.finalize();
	/// assert(result.lowered.created.isNull);
	/// ---
	void finalize() @nogc nothrow {
		doir.core.lowering.freeArrays(lowered);
	}
}

/// Memoized value of `AllocateRegisters`: target-parameterized register and frame layout for one function.
struct AllocatedResult {
	bool ok = false; /// True if register and frame allocation succeeded.
	doir.core.regalloc.AllocationResult allocation; /// Register assignments, spill slots, and stack allocations.

	/// Remaps every entity id inside `allocation` (`E-Remap`).
	///
	/// Params:
	///   self = Result to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// AllocatedResult result;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// AllocatedResult.remapEntities(result, remap[]);
	/// assert(!result.ok);
	/// ---
	static void remapEntities(ref AllocatedResult self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		doir.core.regalloc.AllocationResult.remapEntities(self.allocation, remap);
	}

	/// Frees owned allocation tables when the query value is evicted or replaced.
	///
	/// Examples:
	/// ---
	/// AllocatedResult result;
	/// result.finalize();
	/// assert(result.allocation.assignments.isNull);
	/// ---
	void finalize() @nogc nothrow {
		doir.core.regalloc.free(allocation);
	}
}

/// Memoized value of `EmitFunction`: isolated byte buffers and relocations emitted for one function.
struct EmittedResult {
	mixin ecrs.relation.Relates!"pendingAt" PendingRel;
	doir.core.lowering.Lowered outcome = doir.core.lowering.Lowered.done; /// Emission outcome.
	doir.emission.Contribution contribution; /// Isolated per-section byte buffers and relocations.
	string pendingReason; /// Static reason string when `outcome == pending`.

	/// Remaps every entity id inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Result to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// EmittedResult result;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// EmittedResult.remapEntities(result, remap[]);
	/// assert(result.pendingAt == ecrs.registry.invalidEntity);
	/// ---
	static void remapEntities(ref EmittedResult self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		PendingRel.remapEntities(self, remap);
		doir.emission.Contribution.remapEntities(self.contribution, remap);
	}

	/// Hashes emitted outcome and contribution bytes for `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Result to hash.
	/// Returns: 64-bit content hash.
	///
	/// Examples:
	/// ---
	/// EmittedResult result;
	/// assert(EmittedResult.contentHash(result) == EmittedResult.contentHash(result));
	/// ---
	static size_t contentHash(ref const EmittedResult self) @nogc nothrow {
		ulong hash = fp.algorithms.chainStart;
		hash = fp.algorithms.combine(hash, cast(ulong) self.outcome);
		hash = fp.algorithms.combine(hash, self.pendingAt);
		hash = fp.algorithms.combine(hash, doir.emission.Contribution.contentHash(self.contribution));
		return cast(size_t) hash;
	}

	/// Compares two emitted results for `fp.lifecycle.equal`.
	///
	/// Params:
	///   first = First emitted result.
	///   second = Second emitted result.
	/// Returns: True when both emitted results match.
	///
	/// Examples:
	/// ---
	/// EmittedResult left, right;
	/// assert(EmittedResult.equal(left, right));
	/// ---
	static bool equal(ref const EmittedResult first, ref const EmittedResult second) @nogc nothrow {
		return EmitFunction.valueEqual(first, second);
	}

	/// Frees the isolated contribution when evicted or replaced.
	///
	/// Examples:
	/// ---
	/// EmittedResult result;
	/// result.finalize();
	/// assert(result.contribution.sections.isNull);
	/// ---
	void finalize() @nogc nothrow {
		doir.emission.free(contribution);
	}
}

/// Bit-moveable memoization key for `PlaceSections`: one program root placed onto one target backend.
struct PlaceKey {
	mixin ecrs.relation.Relates!("program", "target");
	size_t targetIndex = 0; /// Per-target component index.
}

/// Memoized value of `PlaceSections`: placed sections, symbols, and remaining unresolved import relocations.
struct PlacedResult {
	mixin ecrs.relation.Relates!"pendingAt" PendingRel;
	doir.core.lowering.Lowered outcome = doir.core.lowering.Lowered.done; /// Placement outcome.
	doir.emission.PlacedObject placed; /// Placed sections, symbols, and unresolved import relocations.
	string pendingReason; /// Static reason string when `outcome == pending`.

	/// Remaps every entity id held inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Placed result to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// PlacedResult result;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 2];
	/// PlacedResult.remapEntities(result, remap[]);
	/// assert(result.pendingAt == ecrs.registry.invalidEntity);
	/// ---
	static void remapEntities(ref PlacedResult self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		PendingRel.remapEntities(self, remap);
		doir.emission.PlacedObject.remapEntities(self.placed, remap);
	}

	/// Hashes placed outcome and placed object bytes for `fp.lifecycle.contentHash`.
	///
	/// Params:
	///   self = Placed result to hash.
	/// Returns: 64-bit content hash.
	///
	/// Examples:
	/// ---
	/// PlacedResult result;
	/// assert(PlacedResult.contentHash(result) == PlacedResult.contentHash(result));
	/// ---
	static size_t contentHash(ref const PlacedResult self) @nogc nothrow {
		ulong hash = fp.algorithms.chainStart;
		hash = fp.algorithms.combine(hash, cast(ulong) self.outcome);
		hash = fp.algorithms.combine(hash, self.pendingAt);
		hash = fp.algorithms.combine(hash, doir.emission.PlacedObject.contentHash(self.placed));
		return cast(size_t) hash;
	}

	/// Compares two placed results for `fp.lifecycle.equal`.
	///
	/// Params:
	///   first = First placed result.
	///   second = Second placed result.
	/// Returns: True when both placed results are identical.
	///
	/// Examples:
	/// ---
	/// PlacedResult left, right;
	/// assert(PlacedResult.equal(left, right));
	/// ---
	static bool equal(ref const PlacedResult first, ref const PlacedResult second) @nogc nothrow {
		return PlaceSections.valueEqual(first, second);
	}

	/// Frees placed buffers when evicted or replaced.
	///
	/// Examples:
	/// ---
	/// PlacedResult result;
	/// result.finalize();
	/// assert(result.placed.sections.isNull);
	/// ---
	void finalize() @nogc nothrow {
		doir.emission.free(placed);
	}
}

/// Register ranges declared by one target backend and the lazily built `OwnedRegisterProfile`.
struct TargetProfile {
	mixin ecrs.relation.Relates!"target";
	fp.dynarray.DynamicArray!(doir.core.regalloc.RegisterRange) ranges; /// Declared register ranges, in evaluation order.
	doir.core.regalloc.OwnedRegisterProfile profile; /// Built register profile for this target.
	bool built = false; /// True once `profile` reflects `ranges`.
}

/// Stable 1-based slot number and symbol entity assigned to a `FunctionKey` so label numbers and relocation targets stay deterministic across edits.
struct LabelSlot {
	mixin ecrs.relation.Relates!"symbol" SymbolRel;
	FunctionKey key; /// Function specialization key.
	uint slot = 0; /// Stable 1-based slot id; entry label is `slot << 16`.

	/// Remaps every entity id held in `symbol` and `key` (`E-Remap`).
	///
	/// Params:
	///   self = Slot to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// LabelSlot slot;
	/// slot.symbol = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 4];
	/// LabelSlot.remapEntities(slot, remap[]);
	/// assert(slot.symbol == 4);
	/// ---
	static void remapEntities(ref LabelSlot self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		SymbolRel.remapEntities(self, remap);
		FunctionKey.remapEntities(self.key, remap);
	}
}

/// Build-owned state shared across `LowerFunction`, `AllocateRegisters`, `EmitFunction`, and `PlaceSections`.
struct EmitState {
	fp.dynarray.DynamicArray!TargetProfile targets; /// Per-target declared register ranges and profiles; owned.
	fp.dynarray.DynamicArray!LabelSlot labelSlots; /// Stable specialization-to-label slot map; owned.
	doir.emission.Mark baseMark; /// Snapshot of `emission` taken before placement sync, so incremental rebuilds start clean; owned.
	bool hasBaseMark = false; /// True once `baseMark` has been taken for this build.
	doir.emission.Emission* emission = null; /// Borrowed build emission, set by `doir.build` before queries run.
	doir.comptime.Host* comptime = null; /// Borrowed target-independent Mizu comptime host for `write_object`, set by `doir.build`.
	ActiveFunction* active = null; /// Active emission frame while a machine body runs, or null.
	size_t runtimeLines = 0; /// Top-level runtime lines lowered by the latest `emitProgram`.
	size_t emittedFunctions = 0; /// Non-program function specializations emitted by the latest `emitProgram`.
	size_t emittedCalls = 0; /// Direct call sites emitted by the latest `emitProgram`.
	size_t emittedLabels = 0; /// Intra-function `place_label` statements emitted by the latest `emitProgram`.
}

/// Hook context binding `EmitState` and `doir.emission.Emission` for query compute callbacks.
struct EmitContext {
	EmitState* state = null; /// Borrowed `EmitState` on the active build.
	doir.emission.Emission* emission = null; /// Borrowed `Emission` on the active build.
}

/// Optional comptime and standalone-JIT hooks passed to `emitStandaloneFunction` (`roadmap.md` Phase 12).
struct StandaloneHooks {
	void* context = null; /// Opaque caller context forwarded to every callback.
	bool comptimeMode = false; /// True to emit `comptime_impl.*` checked operations, deadline polls, and frame tracking.
	bool hasComptimeMemory = false; /// True when `ComptimeMemory` frame enter/exit calls should be emitted.
	ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId callSite) @nogc nothrow resolveCallSymbol = null; /// Returns the relocation symbol entity for a direct call site.
	bool function(void* context, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin) @nogc nothrow isStatementHook = null; /// True when `statement` dispatches through a runtime comptime hook instead of a machine emitter body.
	ulong function(void* context, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerStatementHook = null; /// Registers a `HostServices` or compiler hook call and returns its hook index, or `ulong.max` on failure.
	ulong function(void* context, ecrs.registry.EntityId statement, const(char)[] path, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerOsCall = null; /// Registers a `std.os.*` comptime call and returns its hook index, or `ulong.max` on failure.
	ulong function(void* context, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerAssert = null; /// Registers a `std.diagnostics.assert` call and returns its hook index, or `ulong.max` on failure.
	bool function(void* context, ref const doir.core.components.semantics.Comptime constant, ref doir.core.evaluation.Evaluation evaluation, ref ulong address) @nogc nothrow registerComptimeConstant = null; /// Registers a static pointer or string literal constant in `ComptimeMemory` and writes its 64-bit address to `address`.
}

version(unittest) package(doir) __gshared size_t emitCount = 0; /// Count of `EmitFunction.compute` executions for incremental tests.


// --- lifecycle and target profiles -------------------------------------------

/// Frees all memory owned by `state`, leaving it empty.
///
/// Params:
///   state = Emit state to release.
/// Examples:
/// ---
/// EmitState state;
/// free(state);
/// assert(state.targets.isNull);
/// ---
void free(ref EmitState state) {
	foreach (ref item; fp.dynarray.slice(state.targets)) {
		fp.dynarray.free(item.ranges);
		doir.core.regalloc.free(item.profile);
	}
	fp.dynarray.free(state.targets);
	fp.dynarray.free(state.labelSlots);
	fp.dynarray.free(state.baseMark.ends);
	state.hasBaseMark = false;
	state.active = null;
	state.emission = null;
	state.comptime = null;
}

/// Records one declared register range `[first .. last]` of `kind` for backend level root `target` (`REG-Phys`).
///
/// Params:
///   state = Build emit state.
///   target = Backend level root entity that declared the range.
///   kind = Register bank kind.
///   first = First physical register id (inclusive).
///   last = Last physical register id (inclusive).
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.regalloc;
/// static import ecrs.registry;
/// EmitState state;
/// scope(exit) free(state);
/// assert(addRegisterRange(state, ecrs.registry.EntityId(5), doir.core.regalloc.RegisterRangeKind.callerSaved, 1, 15));
/// assert(targetProfile(state, ecrs.registry.EntityId(5)) !is null);
/// ---
bool addRegisterRange(ref EmitState state, ecrs.registry.EntityId target, doir.core.regalloc.RegisterRangeKind kind, uint first, uint last) {
	foreach (ref item; fp.dynarray.slice(state.targets)) {
		if (item.target != target) continue;
		item.built = false;
		return fp.dynarray.pushBack(item.ranges, doir.core.regalloc.RegisterRange(kind, first, last));
	}
	TargetProfile created;
	created.target = target;
	if (!fp.dynarray.pushBack(created.ranges, doir.core.regalloc.RegisterRange(kind, first, last)))
		return false;
	if (!fp.dynarray.pushBack(state.targets, created)) {
		fp.dynarray.free(created.ranges);
		return false;
	}
	return true;
}

/// Finds the `TargetProfile` recorded for `target`, or null if none was registered.
///
/// Params:
///   state = Build emit state.
///   target = Backend level root entity.
///
/// Returns: Pointer to the matching `TargetProfile`, or null.
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitState state;
/// assert(targetProfile(state, ecrs.registry.invalidEntity) is null);
/// ---
TargetProfile* targetProfile(ref EmitState state, ecrs.registry.EntityId target) {
	foreach (ref item; fp.dynarray.slice(state.targets))
		if (item.target == target) return &item;
	return null;
}

/// Builds or returns the cached `RegisterProfile` view for `target` at per-target index `targetIndex`.
///
/// Params:
///   state = Build emit state.
///   target = Backend level root entity.
///   targetIndex = Per-target component index.
///   profile = Output `RegisterProfile` view borrowing `state`'s storage.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.regalloc;
/// static import ecrs.registry;
/// EmitState state;
/// scope(exit) free(state);
/// assert(addRegisterRange(state, ecrs.registry.EntityId(2), doir.core.regalloc.RegisterRangeKind.callerSaved, 1, 4));
/// doir.core.regalloc.RegisterProfile profile;
/// assert(resolveProfile(state, ecrs.registry.EntityId(2), 0, profile));
/// assert(profile.generalRegs.length == 4);
/// ---
bool resolveProfile(ref EmitState state, ecrs.registry.EntityId target, size_t targetIndex, ref doir.core.regalloc.RegisterProfile profile) {
	auto entry = targetProfile(state, target);
	if (entry is null) {
		profile = doir.core.regalloc.mizuRegisterProfile(targetIndex);
		return true;
	}
	if (!entry.built) {
		if (!doir.core.regalloc.buildRegisterProfile(fp.dynarray.slice(entry.ranges), entry.profile, targetIndex))
			return false;
		entry.built = true;
	}
	entry.profile.targetIndex = targetIndex;
	profile = doir.core.regalloc.profileOf(entry.profile);
	return true;
}

/// Compares two `FunctionKey` values for query-table equality.
///
/// Params:
///   first = First key.
///   second = Second key.
///
/// Returns: True if both keys name the same routine, target, and specialization bindings.
/// Examples:
/// ---
/// FunctionKey left;
/// FunctionKey right;
/// assert(functionKeysEqual(left, right));
/// ---
bool functionKeysEqual(ref const FunctionKey first, ref const FunctionKey second) {
	if (first.routine != second.routine || first.target != second.target || first.targetIndex != second.targetIndex || first.keyCount != second.keyCount)
		return false;
	foreach (i; 0 .. first.keyCount)
		if (first.keys[i].parameter != second.keys[i].parameter
			|| first.keys[i].value.kind != second.keys[i].value.kind
			|| first.keys[i].value.entity != second.keys[i].value.entity
			|| first.keys[i].value.bits != second.keys[i].value.bits)
			return false;
	return true;
}

/// Hashes `key` consistently with `functionKeysEqual`.
///
/// Params:
///   key = Key to hash.
///
/// Returns: 64-bit hash value.
/// Examples:
/// ---
/// FunctionKey key;
/// assert(functionKeyHash(key) == functionKeyHash(key));
/// ---
size_t functionKeyHash(ref const FunctionKey key) {
	size_t hash = fp.lifecycle.contentHash(key.routine) ^ (fp.lifecycle.contentHash(key.target) * 31) ^ (key.targetIndex * 131) ^ (key.keyCount * 977);
	foreach (i; 0 .. key.keyCount) {
		hash = hash * 1_099_511_628_211UL ^ fp.lifecycle.contentHash(key.keys[i].parameter);
		hash = hash * 1_099_511_628_211UL ^ cast(size_t) key.keys[i].value.kind;
		hash = hash * 1_099_511_628_211UL ^ fp.lifecycle.contentHash(key.keys[i].value.entity);
		hash = hash * 1_099_511_628_211UL ^ cast(size_t) key.keys[i].value.bits;
	}
	return hash;
}


// --- memoized queries --------------------------------------------------------

/// Memoized per-function lowering query (`L-Lower`): produces detached flat standard DOIR owned by `CreatedEntities`.
struct LowerFunction {
	alias Key = FunctionKey; /// Routine, target backend, and specialization bindings.
	alias Value = LoweredResult; /// Detached lowered IR and outcome.

	/// Key equality hook for `doir.query`.
	///
	/// Params:
	///   first = First key.
	///   second = Second key.
	/// Returns: True when keys match.
	///
	/// Examples:
	/// ---
	/// FunctionKey left, right;
	/// assert(LowerFunction.keyEqual(left, right));
	/// ---
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return functionKeysEqual(first, second); }

	/// Key hash hook for `doir.query`.
	///
	/// Params:
	///   key = Key to hash.
	/// Returns: Hash value.
	///
	/// Examples:
	/// ---
	/// FunctionKey key;
	/// assert(LowerFunction.keyHash(key) == LowerFunction.keyHash(key));
	/// ---
	static size_t keyHash(ref const Key key) @nogc nothrow { return functionKeyHash(key); }

	/// Early-cutoff equality comparing lowered outcomes and detached entity lists.
	///
	/// Params:
	///   first = Previous lowered result.
	///   second = New lowered result.
	/// Returns: True when both results are structurally identical.
	///
	/// Examples:
	/// ---
	/// LoweredResult left, right;
	/// assert(LowerFunction.valueEqual(left, right));
	/// ---
	static bool valueEqual(ref const Value first, ref const Value second) @nogc nothrow {
		if (first.outcome != second.outcome || first.pendingAt != second.pendingAt || first.runtimeLines != second.runtimeLines)
			return false;
		if (first.lowered.source != second.lowered.source || first.lowered.root != second.lowered.root
			|| first.lowered.returnType != second.lowered.returnType || first.lowered.provenanceRecorded != second.lowered.provenanceRecorded)
			return false;
		if (fp.dynarray.slice(first.lowered.parameters) != fp.dynarray.slice(second.lowered.parameters)) return false;
		if (fp.dynarray.slice(first.lowered.created) != fp.dynarray.slice(second.lowered.created)) return false;
		return calleesEqual(first.lowered, second.lowered);
	}

	/// Lowers one function specialization or program root into detached flat IR.
	///
	/// Params:
	///   engine = Query engine running the build.
	///   key = Specialization key to lower.
	/// Returns: Detached lowered IR result.
	///
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!LowerFunction);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		return computeLowerFunction(engine, key);
	}
}

/// Memoized per-function register-allocation query (`REG-Virt`, `REG-Phys`): writes per-target `VirtualReg` and `PhysicalReg` through `producePerTarget`.
struct AllocateRegisters {
	alias Key = FunctionKey; /// Routine, target backend, and specialization bindings.
	alias Value = AllocatedResult; /// Allocation summary and frame layout.

	/// Key equality hook for `doir.query`.
	///
	/// Params:
	///   first = First key.
	///   second = Second key.
	/// Returns: True when keys match.
	///
	/// Examples:
	/// ---
	/// FunctionKey left, right;
	/// assert(AllocateRegisters.keyEqual(left, right));
	/// ---
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return functionKeysEqual(first, second); }

	/// Key hash hook for `doir.query`.
	///
	/// Params:
	///   key = Key to hash.
	/// Returns: Hash value.
	///
	/// Examples:
	/// ---
	/// FunctionKey key;
	/// assert(AllocateRegisters.keyHash(key) == AllocateRegisters.keyHash(key));
	/// ---
	static size_t keyHash(ref const Key key) @nogc nothrow { return functionKeyHash(key); }

	/// Early-cutoff equality comparing assignments, spills, and stack-frame layout.
	///
	/// Params:
	///   first = Previous allocation result.
	///   second = New allocation result.
	/// Returns: True when allocations match.
	///
	/// Examples:
	/// ---
	/// AllocatedResult left, right;
	/// assert(AllocateRegisters.valueEqual(left, right));
	/// ---
	static bool valueEqual(ref const Value first, ref const Value second) @nogc nothrow {
		return allocationsEqual(first, second);
	}

	/// Runs linear-scan allocation on `LowerFunction(key)` and produces per-target register components.
	///
	/// Params:
	///   engine = Query engine running the build.
	///   key = Specialization key to allocate.
	/// Returns: Allocation result and stack-frame summary.
	///
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!AllocateRegisters);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		return computeAllocateRegisters(engine, key);
	}
}

/// Memoized per-function machine-emission query (`O-Fixup`, `O-Reloc`): runs target machine bodies into an isolated `Contribution`.
struct EmitFunction {
	alias Key = FunctionKey; /// Routine, target backend, and specialization bindings.
	alias Value = EmittedResult; /// Isolated section byte buffers and relocations.

	/// Key equality hook for `doir.query`.
	///
	/// Params:
	///   first = First key.
	///   second = Second key.
	/// Returns: True when keys match.
	///
	/// Examples:
	/// ---
	/// FunctionKey left, right;
	/// assert(EmitFunction.keyEqual(left, right));
	/// ---
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return functionKeysEqual(first, second); }

	/// Key hash hook for `doir.query`.
	///
	/// Params:
	///   key = Key to hash.
	/// Returns: Hash value.
	///
	/// Examples:
	/// ---
	/// FunctionKey key;
	/// assert(EmitFunction.keyHash(key) == EmitFunction.keyHash(key));
	/// ---
	static size_t keyHash(ref const Key key) @nogc nothrow { return functionKeyHash(key); }

	/// Early-cutoff equality comparing emitted bytes and relocations verbatim.
	///
	/// Params:
	///   first = Previous emission result.
	///   second = New emission result.
	/// Returns: True when emitted bytes and relocations are identical.
	///
	/// Examples:
	/// ---
	/// EmittedResult left, right;
	/// assert(EmitFunction.valueEqual(left, right));
	/// ---
	static bool valueEqual(ref const Value first, ref const Value second) @nogc nothrow {
		return first.outcome == second.outcome && first.pendingAt == second.pendingAt
			&& doir.emission.contributionEqual(first.contribution, second.contribution);
	}

	/// Emits machine bytes and relocations for `key` into an isolated `Contribution`.
	///
	/// Params:
	///   engine = Query engine running the build.
	///   key = Specialization key to emit.
	/// Returns: Isolated contribution and outcome.
	///
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!EmitFunction);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		return computeEmitFunction(engine, key);
	}
}

/// Memoized placement query (`O-Section`, `O-Reloc`, `O-Format`): joins emitted function contributions, static slots, and section pointers, assigns addresses, and resolves internal relocations.
struct PlaceSections {
	alias Key = PlaceKey; /// Program root and target backend.
	alias Value = PlacedResult; /// Placed sections, symbols, and unresolved import relocations.

	/// Early-cutoff equality comparing placed bytes, symbols, and unresolved relocations.
	///
	/// Params:
	///   first = Previous placed result.
	///   second = New placed result.
	/// Returns: True when both placed results are identical.
	///
	/// Examples:
	/// ---
	/// PlacedResult left, right;
	/// assert(PlaceSections.valueEqual(left, right));
	/// ---
	static bool valueEqual(ref const Value first, ref const Value second) @nogc nothrow {
		return first.outcome == second.outcome && first.pendingAt == second.pendingAt
			&& doir.emission.placedEqual(first.placed, second.placed);
	}

	/// Places all reachable emitted functions, static slots, and imports for `key`.
	///
	/// Params:
	///   engine = Query engine running the build.
	///   key = Program and target backend to place.
	/// Returns: Placed object result.
	///
	/// Examples:
	/// ---
	/// static import doir.query;
	/// static assert(doir.query.isQuery!PlaceSections);
	/// ---
	static Value compute(ref doir.query.QueryEngine engine, Key key) @nogc nothrow {
		return computePlaceSections(engine, key);
	}
}


// --- assembler builtin folding -----------------------------------------------

/// Folds `compiler.assembler.*`, `compiler.argument*`, and `compiler.indicate_return` while `EmitFunction` runs a machine body (`REG-Phys`, `B-Label`).
///
/// Params:
///   state = Build emit state whose `active` frame is non-null.
///   evaluation = Active evaluation.
///   call = Builtin call declaration entity.
///   path = Builtin path below `compiler`.
///   given = Evaluated comptime arguments.
///   result = Output comptime value.
///
/// Returns: Fold hook outcome.
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitState state;
/// doir.core.components.semantics.Comptime result;
/// assert(foldAssembler(state, evaluation, ecrs.context.addEntity(store), "indicate_return", null, result) == doir.core.host.HookResult.done);
/// ---
doir.core.host.HookResult foldAssembler(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (path == "indicate_return") {
		result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none);
		return doir.core.host.HookResult.done;
	}
	if (state.active is null)
		return failHook(evaluation, call, "REG-Phys: this assembler builtin runs only while emitting a machine body", "call it inside a target machine emitter body");
	auto active = state.active;
	if (path == "assembler.return_register") return foldReturnRegister(*active, evaluation, call, given, result);
	if (path == "assembler.register_for") return foldRegisterFor(state, *active, evaluation, call, given, result);
	if (path == "assembler.placed_label") return numberResult(evaluation, call, active.currentLabelNumber, result);
	if (path == "assembler.label_number") return foldLabelNumber(*active, evaluation, call, given, result);
	if (path == "assembler.frame_size") return numberResult(evaluation, call, active.allocation.stackFrameBytes, result);
	if (path == "assembler.callee_saved_count") return numberResult(evaluation, call, active.calleeSavedCount, result);
	if (path == "assembler.callee_saved_at") return foldCalleeSavedAt(*active, evaluation, call, given, result);
	if (path == "assembler.stack_offset") return foldStackOffset(*active, evaluation, call, result);
	if (path == "argument_count" || path == "argument") return foldCallArguments(*active, evaluation, call, path, given, result);
	doir.core.evaluation.pending(evaluation, call, "this assembler builtin is handled during lowering rather than machine body emission");
	return doir.core.host.HookResult.pending;
}


/// Per-descent state shared across compiler emission passes executed by `doir.passes.runSchedule` (`L-Lower`).
struct EmitPipeline {
	EmitState* state = null; /// Borrowed build emit state.
	doir.emission.Emission* emission = null; /// Borrowed build emission.
	fp.dynarray.DynamicArray!FunctionKey worklist; /// Reachable function specializations populated by `inline_functions`; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports; /// Referenced dynamic imports populated by `inline_functions`; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) loweredRoots; /// Detached `LoweredFunction.root` blocks populated by `inline_functions`; owned.
	const(doir.emission.PlacedObject)* placed = null; /// Placed object populated by `place_sections` for `write_object` / `jit_load_memory`.
	doir.jit_loader.LoadedImage* jitImage = null; /// Target `LoadedImage` populated by `jit_load_memory`, or null.
	doir.jit_loader.HostSymbolResolver jitResolver = null; /// Optional host symbol resolver forwarded to `jit_load_memory`.
	void* jitResolverContext = null; /// Opaque context forwarded to `jitResolver`.
	bool inlined = false; /// True once `inline_functions` has collected reachable lowered IR.
	bool registersAssigned = false; /// True once `assign_registers` has run `AllocateRegisters`.
	bool immediatesMaterialized = false; /// True once `materialize_immediates` has run.
	bool labelsMaterialized = false; /// True once `materialize_labels` has run.
	bool loweredFunctions = false; /// True once `lower_functions` has run `EmitFunction`.
	bool sectionsPlaced = false; /// True once `place_sections` has run `PlaceSections` and synced sections.
	bool objectWritten = false; /// True once `write_object` has run `compiler_impl.write_object`.
	bool imageLoaded = false; /// True once `jit_load_memory` has loaded `placed` into W^X memory.
}

/// Releases buffers owned by `pipeline`.
///
/// Params:
///   pipeline = Emission pipeline to free.
/// Examples:
/// ---
/// EmitPipeline pipeline;
/// free(pipeline);
/// assert(pipeline.worklist.isNull);
/// ---
void free(ref EmitPipeline pipeline) {
	fp.dynarray.free(pipeline.worklist);
	fp.dynarray.free(pipeline.imports);
	fp.dynarray.free(pipeline.loweredRoots);
	pipeline = EmitPipeline.init;
}

/// Registers every compiler-provided lowering and emission pass (`inline_functions`, `assign_registers`, `materialize_immediates`, `materialize_labels`, `lower_functions`, `place_sections`, `write_object`, `jit_load_memory`) in `registry`.
/// Returns false on allocation refusal.
///
/// Params:
///   registry = Pass registry to populate.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.passes;
/// doir.passes.PassRegistry registry;
/// scope(exit) doir.passes.free(registry);
/// assert(registerCompilerPasses(registry));
/// assert(doir.passes.find(registry, "inline_functions") !is null);
/// assert(doir.passes.find(registry, "write_object") !is null);
/// assert(doir.passes.find(registry, "jit_load_memory") !is null);
/// ---
bool registerCompilerPasses(ref doir.passes.PassRegistry registry) {
	return doir.passes.registerCompilerPass(registry, "inline_functions", &passInlineFunctions)
		&& doir.passes.registerCompilerPass(registry, "assign_registers", &passAssignRegisters)
		&& doir.passes.registerCompilerPass(registry, "materialize_immediates", &passMaterializeImmediates)
		&& doir.passes.registerCompilerPass(registry, "materialize_labels", &passMaterializeLabels)
		&& doir.passes.registerCompilerPass(registry, "lower_functions", &passLowerFunctions)
		&& doir.passes.registerCompilerPass(registry, "place_sections", &passPlaceSections)
		&& doir.passes.registerCompilerPass(registry, "write_object", &passWriteObject)
		&& doir.passes.registerCompilerPass(registry, "jit_load_memory", &passJitLoadMemory);
}

// --- program driver ----------------------------------------------------------

/// Executes `passes` as a declared schedule over the compiler emission passes registered by `registerCompilerPasses` (`L-Lower`).
///
/// Params:
///   engine = Build query engine.
///   state = Build emit state.
///   emission = Build emission receiving appended contributions and format artifacts.
///   program = Program root entity.
///   target = Host target backend root entity.
///   targetIndex = Per-target component index.
///   passes = Declared pass schedule string.
///   edgeSite = `lower_to` edge entity for `L-Lower` diagnostics.
///
/// Returns: Overall lowering outcome.
/// Examples:
/// ---
/// static import doir.emission;
/// static import doir.query;
/// static import doir.semantics;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = doir.query.create(store);
/// scope(exit) doir.query.free(engine);
/// doir.semantics.Semantics semantics;
/// scope(exit) doir.semantics.free(semantics);
/// assert(doir.semantics.attach(semantics, engine, null));
/// EmitState state;
/// doir.emission.Emission emission;
/// immutable root = ecrs.context.addEntity(store);
/// assert(emitProgram(engine, state, emission, root, root, 0, "bad_pass", root) == doir.lowering.Lowered.failed);
/// ---
doir.lowering.Lowered emitProgram(ref doir.query.QueryEngine engine, ref EmitState state, ref doir.emission.Emission emission, ecrs.registry.EntityId program, ecrs.registry.EntityId target, size_t targetIndex, const(char)[] passes, ecrs.registry.EntityId edgeSite) {
	auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
	state.emission = &emission;
	doir.passes.PassRegistry registry;
	scope(exit) doir.passes.free(registry);
	if (!registerCompilerPasses(registry)) return refuseEmit(*evaluation);
	EmitPipeline pipeline;
	pipeline.state = &state;
	pipeline.emission = &emission;
	scope(exit) free(pipeline);
	doir.passes.PassContext context;
	context.engine = &engine;
	context.evaluation = evaluation;
	context.driver = &pipeline;
	context.program = program;
	context.target = target;
	context.activeRoot = program;
	context.edgeSite = edgeSite;
	context.targetIndex = targetIndex;
	bool changed;
	changed = false;
	return fromPassOutcome(doir.passes.runSchedule(registry, context, passes, changed));
}

/// Runs a zero-argument comptime machine or format body (such as `compiler_impl.write_object`) directly against `evaluation`.
///
/// Params:
///   state = Build emit state.
///   evaluation = Active evaluation.
///   site = Calling site entity for diagnostics.
///   bodyEntity = Defined function entity whose body runs.
///   target = Host target backend root entity.
///
/// Returns: Outcome of running the body.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitState state;
/// immutable empty = ecrs.context.addEntity(store);
/// assert(runZeroArgBody(state, evaluation, empty, empty, empty) == doir.lowering.Lowered.failed);
/// ---
doir.lowering.Lowered runZeroArgBody(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, ecrs.registry.EntityId target) {
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, bodyEntity))
		return doir.lowering.Lowered.failed;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, bodyEntity))
		return failEmit(evaluation, site, "L-Lower: emitter body has no block to run", "give the target hook a body");
	BodyRunner runner;
	runner.state = &state;
	runner.evaluation = &evaluation;
	runner.target = target;
	scope(exit) fp.dynarray.free(runner.bindings);
	doir.core.components.semantics.Comptime ignored;
	return executeBody(runner, site, bodyEntity, null, ecrs.registry.invalidEntity, 0, ignored);
}

/// Emits one lowered and register-allocated function into `contribution` directly against `evaluation` and `emission` without requiring a `QueryEngine` (`roadmap.md` Phase 12).
///
/// Params:
///   state = Standalone emit state (may be separate from any active build's emit state).
///   evaluation = Active evaluation holding `target` and the lowered IR.
///   emission = Target emission receiving section bytes and relocations via `contribution`.
///   target = Host target backend root entity (e.g. `x64_comptime_jit`).
///   routine = Source routine entity.
///   symbolEntity = Symbol entity representing this function's entry point.
///   lowered = Detached lowered IR for `routine`.
///   allocation = Register and frame allocation for `lowered`.
///   profile = Target register profile used during allocation.
///   contribution = Output contribution populated on `Lowered.done`.
///   hooks = Optional comptime and standalone-JIT hooks, or null for plain native emission.
///
/// Returns: Emission outcome (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import doir.core.regalloc;
/// static import doir.emission;
/// static import doir.lowering;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitState state;
/// doir.emission.Emission emission;
/// doir.core.lowering.LoweredFunction lowered;
/// doir.core.regalloc.AllocationResult allocation;
/// doir.core.regalloc.RegisterProfile profile;
/// doir.emission.Contribution contribution;
/// scope(exit) doir.emission.free(contribution);
/// immutable empty = ecrs.context.addEntity(store);
/// assert(emitStandaloneFunction(state, evaluation, emission, empty, empty, empty, lowered, allocation, profile, contribution) == doir.lowering.Lowered.failed);
/// ---
doir.lowering.Lowered emitStandaloneFunction(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Emission emission, ecrs.registry.EntityId target, ecrs.registry.EntityId routine, ecrs.registry.EntityId symbolEntity, ref const doir.core.lowering.LoweredFunction lowered, ref const doir.core.regalloc.AllocationResult allocation, ref const doir.core.regalloc.RegisterProfile profile, ref doir.emission.Contribution contribution, StandaloneHooks* hooks = null) {
	doir.emission.free(contribution);
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (rootBlock is null)
		return failEmit(evaluation, routine, "L-Lower: standalone emission requires a lowered function block", "lower the function before emitting it");
	const statements = fp.dynarray.slice(rootBlock.related);
	ActiveFunction active;
	scope(exit) fp.dynarray.free(active.localLabels);
	active.state = &state;
	active.key.routine = routine;
	active.key.target = target;
	active.key.targetIndex = profile.targetIndex;
	active.lowered = &lowered;
	active.allocation = &allocation;
	active.profile = profile;
	active.funcSlot = 1;
	active.symbolEntity = symbolEntity;
	active.standalone = hooks;
	collectCalleeSaved(active);
	if (!collectLocalLabels(active, evaluation, statements)) return refuseEmit(evaluation);

	StandaloneFoldContext foldContext;
	foldContext = StandaloneFoldContext(&state, &emission);
	auto saved = pushStandaloneScope(state, evaluation, emission, active, contribution, foldContext);
	scope(exit) popStandaloneScope(state, evaluation, emission, saved);
	doir.lowering.Lowered emitted = emitFunctionBody(active, evaluation, statements);
	if (emitted == doir.lowering.Lowered.done && !resolveLocalLabelRelocations(active, evaluation, contribution))
		emitted = doir.lowering.Lowered.failed;
	if (emitted == doir.lowering.Lowered.done && !doir.emission.finishContribution(evaluation, emission, contribution))
		emitted = doir.lowering.Lowered.failed;
	return emitted;
}

private struct StandaloneScope {
	doir.emission.Emission* stateEmission = null;
	ActiveFunction* active = null;
	doir.emission.Contribution* contribution = null;
	doir.core.host.Hook builtinHook = null;
	void* builtinContext = null;
	doir.core.host.Hook comptimeHook = null;
	void* comptimeContext = null;
	ecrs.registry.EntityId pendingAt = ecrs.registry.invalidEntity;
	string pendingReason;
	size_t savedLevelCount = 0;
	bool pushedTargetLevel = false;
	doir.core.profile.Profile savedProfile = doir.core.profile.Profile.core;
}

private StandaloneScope pushStandaloneScope(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Emission emission, ref ActiveFunction active, ref doir.emission.Contribution outContribution, ref StandaloneFoldContext foldContext) {
	StandaloneScope saved;
	saved.stateEmission = state.emission;
	saved.active = state.active;
	saved.contribution = emission.activeContribution;
	saved.builtinHook = evaluation.builtinHook;
	saved.builtinContext = evaluation.builtinContext;
	saved.comptimeHook = evaluation.comptimeHook;
	saved.comptimeContext = evaluation.comptimeContext;
	saved.pendingAt = evaluation.pendingAt;
	saved.pendingReason = evaluation.pendingReason;
	saved.savedProfile = evaluation.profile;
	saved.savedLevelCount = fp.dynarray.size(evaluation.levels);
	if (doir.core.evaluation.levelOf(evaluation, active.key.target) == fp.pointer.notFound && saved.savedLevelCount > 0) {
		if (doir.core.evaluation.addLevel(evaluation, active.key.target)) {
			immutable builtinLevel = evaluation.levels[saved.savedLevelCount - 1];
			evaluation.levels[saved.savedLevelCount - 1] = active.key.target;
			evaluation.levels[saved.savedLevelCount] = builtinLevel;
			saved.pushedTargetLevel = true;
		}
	}
	state.emission = &emission;
	state.active = &active;
	emission.activeContribution = &outContribution;
	evaluation.builtinHook = &standaloneFoldBuiltin;
	evaluation.builtinContext = &foldContext;
	evaluation.comptimeHook = null;
	evaluation.comptimeContext = null;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.profile = doir.core.profile.Profile.full;
	return saved;
}

private void popStandaloneScope(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Emission emission, ref StandaloneScope saved) {
	if (saved.pushedTargetLevel) {
		evaluation.levels[saved.savedLevelCount - 1] = evaluation.levels[saved.savedLevelCount];
		cast(void) fp.dynarray.resize(evaluation.levels, saved.savedLevelCount);
	}
	state.emission = saved.stateEmission;
	state.active = saved.active;
	emission.activeContribution = saved.contribution;
	evaluation.builtinHook = saved.builtinHook;
	evaluation.builtinContext = saved.builtinContext;
	evaluation.comptimeHook = saved.comptimeHook;
	evaluation.comptimeContext = saved.comptimeContext;
	evaluation.pendingAt = saved.pendingAt;
	evaluation.pendingReason = saved.pendingReason;
	evaluation.profile = saved.savedProfile;
}

private struct StandaloneFoldContext {
	EmitState* state = null;
	doir.emission.Emission* emission = null;
}

private extern(C) doir.core.host.HookResult standaloneFoldBuiltin(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	auto context = cast(StandaloneFoldContext*) evaluation.builtinContext;
	if (context is null || context.state is null || context.emission is null)
		return doir.core.host.HookResult.failed;
	const given = count == 0 ? null : arguments[0 .. count];
	char[128] pathBuf;
	const path = doir.core.profile.builtinPath(*evaluation, prototype, pathBuf);
	if (path == "load_library") return doir.core.host.loadLibrary(*evaluation, site, given, *result);
	if (path == "load_from_library") return doir.core.host.loadFromLibrary(*evaluation, site, given, *result);
	if (path == "set_symbol_name") return doir.core.host.setSymbolName(*evaluation, site, given, *result);
	if ((path == "shift_right" && count == 2) || (path == "truncate_to_byte" && count == 1)) {
		ulong value = given[0].bits & 0xFF;
		if (count == 2) value = given[1].bits >= 64 ? 0 : given[0].bits >> given[1].bits;
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (path == "indicate_return" || path == "argument_count" || path == "argument"
		|| (fp.string.startsWith(path, "assembler.") && path != "assembler.bit_order" && path != "assembler.register_range"))
		return foldAssembler(*context.state, *evaluation, call, path, given, *result);
	return doir.emission.foldWith(*evaluation, *context.emission, call, prototype, given, result);
}


// --- internal types for active function emission -----------------------------

private struct OperandOverride {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	uint register = 0;
}

private struct LocalLabel {
	ecrs.registry.EntityId statement = ecrs.registry.invalidEntity;
	ulong number = 0;
	size_t section = fp.pointer.notFound;
	ulong byteOffset = 0;
	bool placed = false;
}

private struct CopyMove {
	uint targetReg = 0;
	uint sourceReg = 0;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	bool isFloat = false;
}

private struct ActiveFunction {
	EmitState* state = null;
	FunctionKey key;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	const(doir.core.regalloc.AllocationResult)* allocation = null;
	doir.core.regalloc.RegisterProfile profile;
	uint funcSlot = 0;
	ecrs.registry.EntityId symbolEntity = ecrs.registry.invalidEntity;
	uint[doir.core.regalloc.maxPhysicalRegs] calleeSavedRegs;
	size_t calleeSavedCount = 0;
	fp.dynarray.DynamicArray!LocalLabel localLabels;
	ecrs.registry.EntityId currentStatement = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId currentCall = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId calleeTarget = ecrs.registry.invalidEntity;
	ulong calleeLabelNumber = 0;
	ulong currentLabelNumber = 0;
	OperandOverride[maxMachineArguments] overrides;
	size_t overrideCount = 0;
	uint usedGenScratch = 0;
	uint usedFloatScratch = 0;
	uint resultReg = 0;
	uint resultSpillOffset = 0;
	bool hasResultReg = false;
	bool resultSpill = false;
	bool resultIsFloat = false;
	bool inCallMarshal = false;
	StandaloneHooks* standalone = null;
}

private struct MachineBinding {
	ecrs.registry.EntityId source = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
}

private struct BodyRunner {
	EmitState* state = null;
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!MachineBinding bindings;
}

private struct BodyYield {
	bool yielded = false;
	bool returned = false;
	doir.core.components.semantics.Comptime value;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
}


// --- compiler pass handlers --------------------------------------------------

private doir.passes.PassOutcome toPassOutcome(doir.lowering.Lowered outcome) {
	final switch (outcome) {
		case doir.lowering.Lowered.done: return doir.passes.PassOutcome.done;
		case doir.lowering.Lowered.pending: return doir.passes.PassOutcome.pending;
		case doir.lowering.Lowered.failed: return doir.passes.PassOutcome.failed;
	}
}

private doir.lowering.Lowered fromPassOutcome(doir.passes.PassOutcome outcome) {
	final switch (outcome) {
		case doir.passes.PassOutcome.done: return doir.lowering.Lowered.done;
		case doir.passes.PassOutcome.pending: return doir.lowering.Lowered.pending;
		case doir.passes.PassOutcome.failed: return doir.lowering.Lowered.failed;
	}
}

private doir.passes.PassOutcome passInlineFunctions(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (pipeline.inlined) return doir.passes.PassOutcome.done;
	auto state = pipeline.state;
	auto emission = pipeline.emission;
	auto evaluation = context.evaluation;
	state.emission = emission;
	state.runtimeLines = 0;
	state.emittedFunctions = 0;
	state.emittedCalls = 0;
	state.emittedLabels = 0;
	if (state.hasBaseMark) doir.emission.rewind(*emission, state.baseMark);
	if (!doir.emission.take(*emission, state.baseMark)) {
		evaluation.refused = true;
		return doir.passes.PassOutcome.failed;
	}
	state.hasBaseMark = true;
	fp.dynarray.clear(pipeline.worklist);
	fp.dynarray.clear(pipeline.imports);
	fp.dynarray.clear(pipeline.loweredRoots);
	FunctionKey programKey;
	programKey.routine = context.program;
	programKey.target = context.target;
	programKey.targetIndex = context.targetIndex;
	immutable discovered = collectReachable(*context.engine, *state, *evaluation, programKey, pipeline.worklist, pipeline.imports, true);
	if (discovered != doir.lowering.Lowered.done) return toPassOutcome(discovered);
	foreach (functionKey; fp.dynarray.slice(pipeline.worklist)) {
		const lowered = doir.query.query!LowerFunction(*context.engine, functionKey);
		if (lowered is null) {
			evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
		if (lowered.lowered.root != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(pipeline.loweredRoots, lowered.lowered.root)) {
			evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
	}
	context.loweredRoots = fp.dynarray.slice(pipeline.loweredRoots);
	pipeline.inlined = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passAssignRegisters(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined) {
		if (hasTopLevelRuntime(*context.evaluation, context.program)) {
			cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `assign_registers` requires `inline_functions` to run first", "add `inline_functions` before `assign_registers` in the lowering schedule");
			return doir.passes.PassOutcome.failed;
		}
		return doir.passes.PassOutcome.done;
	}
	if (pipeline.state.runtimeLines == 0 || pipeline.registersAssigned) return doir.passes.PassOutcome.done;
	foreach (functionKey; fp.dynarray.slice(pipeline.worklist)) {
		const allocated = doir.query.query!AllocateRegisters(*context.engine, functionKey);
		if (allocated is null) {
			context.evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
		if (!allocated.ok) return doir.passes.PassOutcome.failed;
	}
	pipeline.registersAssigned = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passMaterializeImmediates(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (pipeline.inlined) pipeline.immediatesMaterialized = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passMaterializeLabels(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (pipeline.inlined) pipeline.labelsMaterialized = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passLowerFunctions(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined) {
		if (hasTopLevelRuntime(*context.evaluation, context.program)) {
			cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `lower_functions` requires `inline_functions` to run first", "add `inline_functions` before `lower_functions` in the lowering schedule");
			return doir.passes.PassOutcome.failed;
		}
		return doir.passes.PassOutcome.done;
	}
	if (pipeline.state.runtimeLines == 0 || pipeline.loweredFunctions) return doir.passes.PassOutcome.done;
	if (!pipeline.registersAssigned) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `lower_functions` requires `assign_registers` to run first", "add `assign_registers` before `lower_functions` in the lowering schedule");
		return doir.passes.PassOutcome.failed;
	}
	foreach (functionKey; fp.dynarray.slice(pipeline.worklist)) {
		const emitted = doir.query.query!EmitFunction(*context.engine, functionKey);
		if (emitted is null) {
			context.evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
		if (emitted.outcome != doir.core.lowering.Lowered.done)
			return toPassOutcome(mapCoreOutcome(*context.evaluation, emitted.outcome, emitted.pendingAt, emitted.pendingReason));
	}
	pipeline.state.emittedFunctions = fp.dynarray.size(pipeline.worklist) > 0 ? fp.dynarray.size(pipeline.worklist) - 1 : 0;
	pipeline.loweredFunctions = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passPlaceSections(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.sectionsPlaced) return doir.passes.PassOutcome.done;
	if (!pipeline.loweredFunctions) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `place_sections` requires `lower_functions` to run first", "add `lower_functions` before `place_sections` in the lowering schedule");
		return doir.passes.PassOutcome.failed;
	}
	const placed = doir.query.query!PlaceSections(*context.engine, PlaceKey([context.program, context.target], context.targetIndex));
	if (placed is null) {
		context.evaluation.refused = true;
		return doir.passes.PassOutcome.failed;
	}
	if (placed.outcome != doir.core.lowering.Lowered.done)
		return toPassOutcome(mapCoreOutcome(*context.evaluation, placed.outcome, placed.pendingAt, placed.pendingReason));
	if (!doir.emission.syncPlacedSections(*pipeline.emission, placed.placed)) {
		context.evaluation.refused = true;
		return doir.passes.PassOutcome.failed;
	}
	pipeline.placed = &placed.placed;
	pipeline.sectionsPlaced = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passWriteObject(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.objectWritten) return doir.passes.PassOutcome.done;
	if (!pipeline.sectionsPlaced || pipeline.placed is null) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `write_object` requires `place_sections` to run first", "add `place_sections` before `write_object` in the lowering schedule");
		return doir.passes.PassOutcome.failed;
	}
	pipeline.emission.placed = pipeline.placed;
	scope(exit) pipeline.emission.placed = null;
	immutable outcome = runWriteObject(*pipeline.state, *context.evaluation, context.program, context.target);
	if (outcome == doir.lowering.Lowered.done) pipeline.objectWritten = true;
	return toPassOutcome(outcome);
}

private doir.passes.PassOutcome passJitLoadMemory(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.imageLoaded) return doir.passes.PassOutcome.done;
	if (!pipeline.sectionsPlaced || pipeline.placed is null) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `jit_load_memory` requires `place_sections` to run first", "add `place_sections` before `jit_load_memory` in the lowering schedule");
		return doir.passes.PassOutcome.failed;
	}
	if (pipeline.jitImage is null) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `jit_load_memory` requires a build-owned `LoadedImage` slot", "invoke lowering through `doir.build`");
		return doir.passes.PassOutcome.failed;
	}
	if (!doir.jit_loader.loadImage(*pipeline.placed, *pipeline.jitImage, pipeline.jitResolver, pipeline.jitResolverContext)) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `jit_load_memory` failed to map, relocate, or W^X-seal the placed image", "ensure sections are page-aligned (`format.jit.doir`), imports are resolvable, and the host allows executable pages");
		return doir.passes.PassOutcome.failed;
	}
	pipeline.imageLoaded = true;
	return doir.passes.PassOutcome.done;
}


// --- query implementations ---------------------------------------------------

private LoweredResult computeLowerFunction(ref doir.query.QueryEngine engine, FunctionKey key) {
	auto evaluation = &(cast(doir.semantics.Semantics*) engine.semantics).evaluation;
	LoweredResult result;
	if (!doir.query.read(engine, key.routine) || !doir.query.read(engine, key.target)) return result;

	doir.core.evaluation.WriteLog* outerWrites = null;
	std.algorithm.mutation.swap(outerWrites, evaluation.writes);
	immutable outerOwner = evaluation.logOwner;
	immutable outerPendingAt = evaluation.pendingAt;
	immutable outerReason = evaluation.pendingReason;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	doir.core.evaluation.WriteLog writes;
	doir.core.evaluation.ReadLog reads;
	scope(exit) {
		doir.core.evaluation.free(writes);
		doir.core.evaluation.free(reads);
		std.algorithm.mutation.swap(outerWrites, evaluation.writes);
		evaluation.logOwner = outerOwner;
		evaluation.pendingAt = outerPendingAt;
		evaluation.pendingReason = outerReason;
	}
	evaluation.writes = &writes;
	evaluation.logOwner = doir.query.currentQuery(engine);
	evaluation.pendingAt = ecrs.registry.invalidEntity;

	if (key.routine == evaluation.program) {
		result.runtimeLines = countTopLevelRuntime(*evaluation, key.routine);
		result.outcome = doir.core.lowering.lowerProgram(*evaluation, key.routine, result.lowered, key.target, &reads);
	} else {
		doir.core.lowering.KeyEntry[maxSpecializationKeys] specKeys;
		foreach (i; 0 .. key.keyCount) specKeys[i] = doir.core.lowering.KeyEntry([key.keys[i].parameter], key.keys[i].value);
		result.outcome = doir.core.lowering.lowerFunction(*evaluation, key.routine, specKeys[0 .. key.keyCount], result.lowered, key.target, &reads);
	}
	if (result.outcome == doir.core.lowering.Lowered.pending) {
		result.pendingAt = evaluation.pendingAt;
		result.pendingReason = evaluation.pendingReason;
	}
	recordQueryLogs(engine, *evaluation, writes, reads, reported);
	return result;
}

private AllocatedResult computeAllocateRegisters(ref doir.query.QueryEngine engine, FunctionKey key) {
	auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
	auto evaluation = &semantics.evaluation;
	auto state = emitStateOf(*semantics);
	AllocatedResult result;
	const lowered = doir.query.query!LowerFunction(engine, key);
	if (lowered is null || lowered.outcome != doir.core.lowering.Lowered.done) return result;
	if (!doir.query.read(engine, key.target)) return result;

	doir.core.regalloc.RegisterProfile profile;
	if (!resolveProfile(*state, key.target, key.targetIndex, profile)) {
		doir.query.fail(engine);
		return result;
	}
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	immutable ok = doir.core.regalloc.allocate(*evaluation, lowered.lowered, profile, result.allocation, doir.core.regalloc.ComponentWrite.collectOnly);
	transferDiagnostics(engine, *evaluation, reported);
	if (evaluation.refused) {
		evaluation.refused = false;
		doir.query.fail(engine);
		return result;
	}
	if (!ok) return result;
	foreach (ref item; fp.dynarray.slice(result.allocation.assignments)) {
		auto vreg = doir.components.lowering.producePerTarget!(doir.components.lowering.VirtualReg)(engine, item.entity, key.targetIndex);
		auto preg = doir.components.lowering.producePerTarget!(doir.components.lowering.PhysicalReg)(engine, item.entity, key.targetIndex);
		if (vreg is null || preg is null) return result;
		vreg.id = item.virtualReg;
		*preg = item.physicalReg;
	}
	result.ok = true;
	return result;
}

private bool prepareActiveFunction(ref ActiveFunction active, ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, FunctionKey key, ref const doir.core.lowering.LoweredFunction lowered, ref const doir.core.regalloc.AllocationResult allocation, const(ecrs.registry.EntityId)[] statements) {
	active.state = &state;
	active.key = key;
	active.lowered = &lowered;
	active.allocation = &allocation;
	if (!resolveProfile(state, key.target, key.targetIndex, active.profile)) return false;
	const slot = ensureSlot(state, evaluation, key);
	if (slot is null) return false;
	active.funcSlot = slot.slot;
	active.symbolEntity = slot.symbol;
	collectCalleeSaved(active);
	return collectLocalLabels(active, evaluation, statements);
}

private EmittedResult computeEmitFunction(ref doir.query.QueryEngine engine, FunctionKey key) {
	version(unittest) ++emitCount;
	auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
	auto evaluation = &semantics.evaluation;
	auto state = emitStateOf(*semantics);
	EmittedResult result;
	const lowered = doir.query.query!LowerFunction(engine, key);
	if (lowered is null) return result;
	if (lowered.outcome != doir.core.lowering.Lowered.done) {
		result.outcome = lowered.outcome;
		result.pendingAt = lowered.pendingAt;
		result.pendingReason = lowered.pendingReason;
		return result;
	}
	const allocated = doir.query.query!AllocateRegisters(engine, key);
	if (allocated is null || !allocated.ok) {
		result.outcome = doir.core.lowering.Lowered.failed;
		return result;
	}
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.lowered.root).related);
	if (key.routine == evaluation.program && statements.length == 0) {
		result.outcome = doir.core.lowering.Lowered.done;
		return result;
	}
	ActiveFunction active;
	scope(exit) fp.dynarray.free(active.localLabels);
	if (!prepareActiveFunction(active, *state, *evaluation, key, lowered.lowered, allocated.allocation, statements)) {
		doir.query.fail(engine);
		return result;
	}
	auto emission = state.emission;
	assert(emission !is null, "EmitState.emission must be bound before EmitFunction runs");
	doir.emission.Contribution* savedContribution = null;
	savedContribution = emission.activeContribution;
	ActiveFunction* savedActive = null;
	savedActive = state.active;
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedReason = evaluation.pendingReason;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	emission.activeContribution = &result.contribution;
	state.active = &active;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	scope(exit) {
		emission.activeContribution = savedContribution;
		state.active = savedActive;
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedReason;
	}
	doir.lowering.Lowered emitted = emitFunctionBody(active, *evaluation, statements);
	if (emitted == doir.lowering.Lowered.done && !resolveLocalLabelRelocations(active, *evaluation, result.contribution))
		emitted = doir.lowering.Lowered.failed;
	if (emitted == doir.lowering.Lowered.done)
		cast(void) doir.emission.finishContribution(*evaluation, *emission, result.contribution);
	result.outcome = toCoreOutcome(emitted);
	if (result.outcome == doir.core.lowering.Lowered.pending) {
		result.pendingAt = evaluation.pendingAt;
		result.pendingReason = evaluation.pendingReason;
	}
	transferDiagnostics(engine, *evaluation, reported);
	if (evaluation.refused) {
		evaluation.refused = false;
		doir.query.fail(engine);
	}
	return result;
}

private PlacedResult computePlaceSections(ref doir.query.QueryEngine engine, PlaceKey key) {
	auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
	auto evaluation = &semantics.evaluation;
	auto state = emitStateOf(*semantics);
	auto emission = state.emission;
	assert(emission !is null, "EmitState.emission must be bound before PlaceSections runs");
	PlacedResult result;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedReason = evaluation.pendingReason;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	scope(exit) {
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedReason;
	}

	FunctionKey programKey;
	programKey.routine = key.program;
	programKey.target = key.target;
	programKey.targetIndex = key.targetIndex;
	fp.dynarray.DynamicArray!FunctionKey worklist;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports;
	fp.dynarray.DynamicArray!(doir.emission.PlacedContribution) items;
	scope(exit) {
		fp.dynarray.free(worklist);
		fp.dynarray.free(imports);
		fp.dynarray.free(items);
	}
	immutable discovered = collectReachable(engine, *state, *evaluation, programKey, worklist, imports, false);
	if (discovered != doir.lowering.Lowered.done) {
		result.outcome = toCoreOutcome(discovered);
		result.pendingAt = evaluation.pendingAt;
		result.pendingReason = evaluation.pendingReason;
		transferDiagnostics(engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(engine);
		}
		return result;
	}
	foreach (fnKey; fp.dynarray.slice(worklist)) {
		const emitted = doir.query.query!EmitFunction(engine, fnKey);
		if (emitted is null) {
			doir.query.fail(engine);
			result.outcome = doir.core.lowering.Lowered.failed;
			return result;
		}
		if (emitted.outcome != doir.core.lowering.Lowered.done) {
			result.outcome = emitted.outcome;
			result.pendingAt = emitted.pendingAt;
			result.pendingReason = emitted.pendingReason;
			return result;
		}
		const slot = ensureSlot(*state, *evaluation, fnKey);
		if (slot is null || !fp.dynarray.pushBack(items, doir.emission.PlacedContribution(slot.symbol, &emitted.contribution))) {
			doir.query.fail(engine);
			result.outcome = doir.core.lowering.Lowered.failed;
			return result;
		}
	}
	immutable ok = doir.emission.placeSections(*evaluation, *emission, key.target, key.program, fp.dynarray.slice(items), fp.dynarray.slice(imports), result.placed);
	result.outcome = ok ? doir.core.lowering.Lowered.done : doir.core.lowering.Lowered.failed;
	transferDiagnostics(engine, *evaluation, reported);
	if (evaluation.refused) {
		evaluation.refused = false;
		doir.query.fail(engine);
	}
	return result;
}


// --- function emission pipeline ----------------------------------------------

private doir.lowering.Lowered emitFunctionBody(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements) {
	immutable isProgram = active.key.routine == evaluation.program;
	immutable needsPrologue = !isProgram || active.allocation.stackFrameBytes > 0
		|| active.calleeSavedCount > 0 || fp.dynarray.size(active.lowered.callees) > 0
		|| hasReturnStatement(evaluation, statements);
	if (!isProgram) {
		immutable labelHook = findTargetStd(evaluation, active.key.target, "place_label");
		if (labelHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `std.place_label`, so this function cannot be emitted", "give the machine a `std.place_label` body");
		active.currentStatement = active.key.routine;
		active.currentLabelNumber = cast(ulong) active.funcSlot << 16;
		immutable placed = runHook(active, evaluation, active.key.routine, labelHook, null, ecrs.registry.invalidEntity);
		if (placed != doir.lowering.Lowered.done) return placed;
	}
	if (needsPrologue) {
		immutable prologue = findTargetHook(evaluation, active.key.target, "prologue");
		if (prologue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `compiler_impl.prologue`, so this function cannot be emitted", "give the machine a `compiler_impl.prologue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		active.currentStatement = active.key.routine;
		immutable pro = runHook(active, evaluation, active.key.routine, prologue, frameArg[], ecrs.registry.invalidEntity);
		if (pro != doir.lowering.Lowered.done) return pro;
	}
	if (!isProgram) {
		immutable moved = emitIncomingParameters(active, evaluation);
		if (moved != doir.lowering.Lowered.done) return moved;
	}
	immutable isComptime = active.standalone !is null && active.standalone.comptimeMode;
	if (isComptime && active.standalone.hasComptimeMemory) {
		immutable entered = emitComptimeHelper(active, evaluation, active.key.routine, "enter_frame");
		if (entered != doir.lowering.Lowered.done) return entered;
	}
	if (isComptime) {
		immutable polled = emitComptimeHelper(active, evaluation, active.key.routine, "poll");
		if (polled != doir.lowering.Lowered.done) return polled;
	}
	bool endedWithReturn = false;
	foreach (statement; statements) {
		immutable emitted = emitStatement(active, evaluation, statement, endedWithReturn);
		if (emitted != doir.lowering.Lowered.done) return emitted;
	}
	if (!isProgram && !endedWithReturn) {
		if (isComptime && active.standalone.hasComptimeMemory) {
			immutable exited = emitComptimeHelper(active, evaluation, active.key.routine, "exit_frame");
			if (exited != doir.lowering.Lowered.done) return exited;
		}
		immutable epilogue = findTargetHook(evaluation, active.key.target, "epilogue");
		if (epilogue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `compiler_impl.epilogue`, so this function cannot return", "give the machine a `compiler_impl.epilogue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		return runHook(active, evaluation, active.key.routine, epilogue, frameArg[], ecrs.registry.invalidEntity);
	}
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered emitIncomingParameters(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	const parameters = fp.dynarray.slice(active.lowered.parameters);
	if (parameters.length == 0) return doir.lowering.Lowered.done;
	CopyMove[maxMachineArguments] moves;
	size_t moveCount = 0;
	size_t genIdx = 0, floatIdx = 0, unifiedIdx = 0;
	struct StackParam {
		ecrs.registry.EntityId type;
		doir.core.components.lowering.PhysicalReg target;
		size_t stackIndex;
		bool isFloat;
	}
	StackParam[maxMachineArguments] stackParams;
	size_t stackParamCount = 0;
	size_t stackArgIndex = 0;

	foreach (parameter; parameters) {
		const phys = findAssignment(*active.allocation, parameter);
		immutable type = entityType(evaluation, parameter);
		immutable isFloat = isFloatType(evaluation, type);
		bool inReg = false;
		uint argReg = 0;
		if (active.profile.unifiedArgSlots) {
			const regs = isFloat ? active.profile.floatArgRegs : active.profile.generalArgRegs;
			if (unifiedIdx < regs.length) {
				inReg = true;
				argReg = regs[unifiedIdx];
			}
			++unifiedIdx;
		} else if (isFloat) {
			if (floatIdx < active.profile.floatArgRegs.length) {
				inReg = true;
				argReg = active.profile.floatArgRegs[floatIdx];
			}
			++floatIdx;
		} else {
			if (genIdx < active.profile.generalArgRegs.length) {
				inReg = true;
				argReg = active.profile.generalArgRegs[genIdx];
			}
			++genIdx;
		}
		if (!inReg) {
			if (phys !is null && stackParamCount < stackParams.length)
				stackParams[stackParamCount++] = StackParam(type, *phys, stackArgIndex, isFloat);
			++stackArgIndex;
			continue;
		}
		if (phys is null) continue;
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable stored = emitSpillOp(active, evaluation, active.key.routine, "store_spill", type, argReg, phys.value);
			if (stored != doir.lowering.Lowered.done) return stored;
		} else if (phys.value != argReg && moveCount < moves.length) {
			moves[moveCount++] = CopyMove(phys.value, argReg, type, isFloat);
		}
	}
	immutable copied = emitParallelCopies(active, evaluation, active.key.routine, moves[0 .. moveCount]);
	if (copied != doir.lowering.Lowered.done) return copied;
	foreach (ref item; stackParams[0 .. stackParamCount]) {
		immutable reg = item.target.kind == doir.core.components.lowering.PhysicalReg.Kind.register
			? item.target.value : scratchReg(active.profile, item.isFloat, 0);
		immutable loaded = emitSpillOp(active, evaluation, active.key.routine, "load_stack_argument", item.type, reg, cast(uint) item.stackIndex);
		if (loaded != doir.lowering.Lowered.done) return loaded;
		if (item.target.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable stored = emitSpillOp(active, evaluation, active.key.routine, "store_spill", item.type, reg, item.target.value);
			if (stored != doir.lowering.Lowered.done) return stored;
		}
	}
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered emitStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref bool endedWithReturn) {
	endedWithReturn = false;
	resetStatementState(active, statement);
	auto store = evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
	char[256] pathBuf;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	const builtin = doir.core.profile.builtinPath(evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register")
		return doir.lowering.Lowered.done;
	if (path == "place_label") {
		immutable labelHook = findTargetStd(evaluation, active.key.target, "place_label");
		if (labelHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `std.place_label`", "give the machine a `std.place_label` body");
		recordLocalLabelOffset(active, evaluation, statement);
		active.currentLabelNumber = localLabelNumber(active, statement);
		immutable placed = runHook(active, evaluation, statement, labelHook, null, ecrs.registry.invalidEntity);
		if (placed != doir.lowering.Lowered.done) return placed;
		if (active.standalone !is null && active.standalone.comptimeMode)
			return emitComptimeHelper(active, evaluation, statement, "poll");
		return doir.lowering.Lowered.done;
	}
	const inputsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputsComp is null ? null : fp.dynarray.slice(inputsComp.related);
	if (path == "return") {
		endedWithReturn = true;
		return emitReturnStatement(active, evaluation, statement, operands);
	}
	if (active.standalone !is null && active.standalone.comptimeMode) {
		immutable hooked = tryEmitComptimeHookStatement(active, evaluation, statement, path, builtin, operands);
		if (hooked != ComptimeHookDispatch.notHandled)
			return hooked == ComptimeHookDispatch.done ? doir.lowering.Lowered.done : doir.lowering.Lowered.failed;
	}
	if (const calleeRef = findCalleeReference(*active.lowered, statement))
		return emitDirectCallStatement(active, evaluation, statement, *calleeRef, operands);
	return emitPrimitiveStatement(active, evaluation, statement, callee, path, operands);
}

private doir.lowering.Lowered emitReturnStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory) {
		immutable exited = emitComptimeHelper(active, evaluation, statement, "exit_frame");
		if (exited != doir.lowering.Lowered.done) return exited;
	}
	if (operands.length == 0) {
		immutable epilogue = findTargetHook(evaluation, active.key.target, "epilogue");
		if (epilogue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.epilogue`", "give the machine an `epilogue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		return runHook(active, evaluation, statement, epilogue, frameArg[], ecrs.registry.invalidEntity);
	}
	immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operands[0]);
	if (reloaded != doir.lowering.Lowered.done) return reloaded;
	immutable hook = findTargetHook(evaluation, active.key.target, "emit_return");
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.emit_return`", "give the machine an `emit_return` body");
	doir.core.components.semantics.Comptime[2] returnArguments = [
		doir.core.components.semantics.Comptime([operands[0]], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, statement, hook, returnArguments[], ecrs.registry.invalidEntity);
}

private doir.lowering.Lowered emitDirectCallStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const doir.core.lowering.CalleeReference calleeRef, const(ecrs.registry.EntityId)[] operands) {
	immutable callHook = findTargetHook(evaluation, active.key.target, "call");
	if (callHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.call`", "give the machine a `compiler_impl.call` body");
	if (active.profile.unifiedArgSlots) {
		immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, operands);
		if (copied != doir.lowering.Lowered.done) return copied;
	}

	ecrs.registry.EntityId targetSym = ecrs.registry.invalidEntity;
	ulong targetLabel = 0;
	if (active.standalone !is null && active.standalone.resolveCallSymbol !is null) {
		targetSym = active.standalone.resolveCallSymbol(active.standalone.context, statement);
		if (targetSym == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "C-Interpret: standalone JIT could not resolve direct call target symbol", "ensure the callee slot is registered before emission");
	} else {
		FunctionKey calleeKey;
		if (!buildCalleeKey(*active.lowered, calleeRef, active.key.target, active.key.targetIndex, calleeKey))
			return failEmit(evaluation, statement, "C-Specialize: direct call exceeds maximum inline specialization arguments", "reduce the number of comptime parameters on this function");
		const calleeSlot = ensureSlot(*active.state, evaluation, calleeKey);
		if (calleeSlot is null) {
			evaluation.refused = true;
			return doir.lowering.Lowered.failed;
		}
		targetSym = calleeSlot.symbol;
		targetLabel = cast(ulong) calleeSlot.slot << 16;
	}
	prepareStatementDestination(active, evaluation, statement);
	active.currentCall = statement;
	active.calleeTarget = targetSym;
	active.calleeLabelNumber = targetLabel;
	active.inCallMarshal = true;
	scope(exit) active.inCallMarshal = false;

	doir.core.components.semantics.Comptime[2] callArguments = [
		doir.core.components.semantics.Comptime([targetSym], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	immutable ran = runHook(active, evaluation, statement, callHook, callArguments[], entityType(evaluation, statement));
	if (ran != doir.lowering.Lowered.done) return ran;
	return finalizeStatementDestination(active, evaluation, statement);
}

private doir.lowering.Lowered emitPrimitiveStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	immutable comptimeMode = active.standalone !is null && active.standalone.comptimeMode;
	if (path == "comptime_to_runtime" && operands.length == 1) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operands[0]);
		if (constant !is null && comptimeMode) {
			if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer || constant.kind == doir.core.components.semantics.ComptimeKind.bytes) {
				ulong address;
				address = 0;
				if (active.standalone.registerComptimeConstant is null
					|| !active.standalone.registerComptimeConstant(active.standalone.context, *constant, evaluation, address))
					return failEmit(evaluation, statement, "MEM-Comptime: failed to register comptime static or string constant", "ensure ComptimeMemory is active");
				return emitComptimeIntToRuntime(active, evaluation, statement, address);
			}
			if (constant.kind == doir.core.components.semantics.ComptimeKind.entity)
				return emitComptimeIntToRuntime(active, evaluation, statement, constant.entity);
		}
		if (constant !is null && constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
			immutable staticHook = findTargetHook(evaluation, active.key.target, "load_static_address");
			if (staticHook != ecrs.registry.invalidEntity) {
				prepareStatementDestination(active, evaluation, statement);
				immutable outReg = assignReturnReg(active);
				doir.core.components.semantics.Comptime[2] hookArgs = [
					doir.core.components.semantics.Comptime([constant.entity], 0, doir.core.components.semantics.ComptimeKind.entity),
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], outReg, doir.core.components.semantics.ComptimeKind.integer),
				];
				immutable ran = runHook(active, evaluation, statement, staticHook, hookArgs[], ecrs.registry.invalidEntity);
				return ran == doir.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
			}
		}
	}
	ecrs.registry.EntityId bodyEntity = ecrs.registry.invalidEntity;
	if (comptimeMode && path.length != 0)
		bodyEntity = findTargetComptime(evaluation, active.key.target, path);
	if (bodyEntity == ecrs.registry.invalidEntity)
		bodyEntity = path.length != 0 ? findTargetStd(evaluation, active.key.target, path) : callee;
	if (bodyEntity != ecrs.registry.invalidEntity && !doir.core.evaluation.ensureBodyHydrated(evaluation, bodyEntity))
		return doir.lowering.Lowered.failed;
	if (bodyEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, bodyEntity)) {
		doir.core.evaluation.pending(evaluation, sourceSite(evaluation, statement), "the host target gives this callee no body to lower it with yet");
		return doir.lowering.Lowered.pending;
	}
	if (operands.length > maxMachineArguments)
		return failEmit(evaluation, statement, "L-Lower: primitive call exceeds maximum argument count", "pass at most thirty-two arguments");

	doir.core.components.semantics.Comptime[maxMachineArguments] given;
	size_t givenCount = 0;
	if (comptimeMode && path == "would_overflow.truncate" && operands.length == 1)
		given[givenCount++] = doir.core.components.semantics.Comptime([entityType(evaluation, statement)], 0, doir.core.components.semantics.ComptimeKind.entity);
	foreach (operand; operands) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand);
		if (constant !is null) {
			given[givenCount++] = *constant;
			continue;
		}
		immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operand);
		if (reloaded != doir.lowering.Lowered.done) return reloaded;
		given[givenCount++] = doir.core.components.semantics.Comptime([operand], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	prepareStatementDestination(active, evaluation, statement);
	immutable ran = runHook(active, evaluation, statement, bodyEntity, given[0 .. givenCount], entityType(evaluation, statement));
	if (ran != doir.lowering.Lowered.done) return ran;
	return finalizeStatementDestination(active, evaluation, statement);
}

private enum ComptimeHookDispatch { notHandled, done, failed }

private doir.lowering.Lowered emitComptimeIntToRuntime(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ulong bits) {
	immutable bodyEntity = findTargetStd(evaluation, active.key.target, "comptime_to_runtime");
	if (bodyEntity == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `std.comptime_to_runtime`", "give the machine a `std.comptime_to_runtime` body");
	immutable resType = entityType(evaluation, statement);
	doir.core.components.semantics.Comptime[1] given = [
		doir.core.components.semantics.Comptime([resType], bits, doir.core.components.semantics.ComptimeKind.integer),
	];
	prepareStatementDestination(active, evaluation, statement);
	immutable ran = runHook(active, evaluation, statement, bodyEntity, given[], resType);
	return ran == doir.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.lowering.Lowered emitComptimeHelper(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string name) {
	immutable helper = findTargetComptime(evaluation, active.key.target, name);
	if (helper == ecrs.registry.invalidEntity) return doir.lowering.Lowered.done;
	return runHook(active, evaluation, site, helper, null, ecrs.registry.invalidEntity);
}

private ComptimeHookDispatch tryEmitComptimeHookStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin, const(ecrs.registry.EntityId)[] operands) {
	auto hooks = active.standalone;
	if (fp.string.startsWith(path, "os.") && hooks.registerOsCall !is null) {
		immutable hookIndex = hooks.registerOsCall(hooks.context, statement, path, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		return emitVarargHookCall(active, evaluation, statement, 17, hookIndex, operands, true) == doir.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	if (hooks.isStatementHook !is null && hooks.registerStatementHook !is null
		&& hooks.isStatementHook(hooks.context, statement, path, builtin)) {
		immutable hookIndex = hooks.registerStatementHook(hooks.context, statement, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		return emitVarargHookCall(active, evaluation, statement, 16, hookIndex, operands, true) == doir.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	if (path == "diagnostics.assert" && hooks.registerAssert !is null) {
		immutable hookIndex = hooks.registerAssert(hooks.context, statement, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		const condSlice = operands.length >= 1 ? operands[0 .. 1] : null;
		return emitVarargHookCall(active, evaluation, statement, 15, hookIndex, condSlice, false) == doir.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	return ComptimeHookDispatch.notHandled;
}

private doir.lowering.Lowered emitVarargHookCall(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ulong fnId, ulong hookIndex, const(ecrs.registry.EntityId)[] operands, bool mayProduceOutput) {
	immutable pushConst = findTargetComptime(evaluation, active.key.target, "push_const");
	immutable pushReg = findTargetComptime(evaluation, active.key.target, "push_reg");
	immutable invoke = findTargetComptime(evaluation, active.key.target, "invoke_vararg");
	if (pushConst == ecrs.registry.invalidEntity || pushReg == ecrs.registry.invalidEntity || invoke == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: comptime target lacks `comptime_impl.{push_const,push_reg,invoke_vararg}`", "paste `os/os.comptime.doir` into the comptime JIT backend");
	immutable paddedSlots = operands.length + (operands.length & 1);
	if (paddedSlots > operands.length) {
		doir.core.components.semantics.Comptime[1] padArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer)];
		immutable padded = runHook(active, evaluation, statement, pushConst, padArg[], ecrs.registry.invalidEntity);
		if (padded != doir.lowering.Lowered.done) return padded;
	}
	for (size_t rev = operands.length; rev > 0; --rev) {
		immutable pushed = pushComptimeHookOperand(active, evaluation, statement, operands[rev - 1], pushConst, pushReg);
		if (pushed != doir.lowering.Lowered.done) return pushed;
	}
	prepareStatementDestination(active, evaluation, statement);
	immutable writeOut = mayProduceOutput && active.hasResultReg;
	doir.core.components.semantics.Comptime[6] callArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fnId, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], hookIndex, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], operands.length, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], paddedSlots * 8, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], writeOut ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], writeOut ? active.resultReg : 0UL, doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = runHook(active, evaluation, statement, invoke, callArgs[], ecrs.registry.invalidEntity);
	if (ran != doir.lowering.Lowered.done) return ran;
	return finalizeStatementDestination(active, evaluation, statement);
}

private doir.lowering.Lowered pushComptimeHookOperand(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId operand, ecrs.registry.EntityId pushConst, ecrs.registry.EntityId pushReg) {
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	if (const phys = findAssignment(*active.allocation, operand)) {
		uint reg = phys.value;
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable loaded = reloadOperandIfSpilled(active, evaluation, statement, operand);
			if (loaded != doir.lowering.Lowered.done) return loaded;
			if (const over = findOverride(active, operand)) reg = over.register;
		}
		doir.core.components.semantics.Comptime[1] regArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], reg, doir.core.components.semantics.ComptimeKind.integer)];
		return runHook(active, evaluation, statement, pushReg, regArg[], ecrs.registry.invalidEntity);
	}
	ulong bits = 0;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand)) {
		if (constant.kind == doir.core.components.semantics.ComptimeKind.integer || constant.kind == doir.core.components.semantics.ComptimeKind.float_)
			bits = constant.bits;
		else if (constant.kind == doir.core.components.semantics.ComptimeKind.entity)
			bits = constant.entity;
		else if ((constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer || constant.kind == doir.core.components.semantics.ComptimeKind.bytes)
			&& active.standalone.registerComptimeConstant !is null) {
			if (!active.standalone.registerComptimeConstant(active.standalone.context, *constant, evaluation, bits))
				return failEmit(evaluation, statement, "MEM-Comptime: failed to register comptime hook constant", "ensure ComptimeMemory is active");
		}
	}
	doir.core.components.semantics.Comptime[1] valArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], bits, doir.core.components.semantics.ComptimeKind.integer)];
	return runHook(active, evaluation, statement, pushConst, valArg[], ecrs.registry.invalidEntity);
}


// --- spills and parallel copies ----------------------------------------------

private doir.lowering.Lowered reloadOperandIfSpilled(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId operand) {
	if (findOverride(active, operand) !is null) return doir.lowering.Lowered.done;
	const phys = findAssignment(*active.allocation, operand);
	if (phys is null || phys.kind != doir.core.components.lowering.PhysicalReg.Kind.spill)
		return doir.lowering.Lowered.done;
	immutable type = entityType(evaluation, operand);
	immutable isFloat = isFloatType(evaluation, type);
	immutable reg = takeScratch(active, isFloat);
	immutable loaded = emitSpillOp(active, evaluation, site, "load_spill", type, reg, phys.value);
	if (loaded != doir.lowering.Lowered.done) return loaded;
	if (active.overrideCount < active.overrides.length)
		active.overrides[active.overrideCount++] = OperandOverride(operand, reg);
	return doir.lowering.Lowered.done;
}

private void prepareStatementDestination(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	immutable type = entityType(evaluation, statement);
	active.resultIsFloat = isFloatType(evaluation, type);
	const phys = findAssignment(*active.allocation, statement);
	if (phys is null) return;
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
		active.resultReg = phys.value;
		active.hasResultReg = true;
		return;
	}
	active.resultReg = pickOutputScratch(active, active.resultIsFloat);
	active.resultSpillOffset = phys.value;
	active.hasResultReg = true;
	active.resultSpill = true;
}

private doir.lowering.Lowered finalizeStatementDestination(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	if (!active.resultSpill) return doir.lowering.Lowered.done;
	immutable type = entityType(evaluation, statement);
	return emitSpillOp(active, evaluation, statement, "store_spill", type, active.resultReg, active.resultSpillOffset);
}

private doir.lowering.Lowered emitSpillOp(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ecrs.registry.EntityId type, uint reg, uint offset) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "REG-Phys: spilled value or stack argument needs target `compiler_impl` spill hook", "implement `load_spill`, `store_spill`, and `load_stack_argument` on the target machine");
	immutable resolvedType = type == ecrs.registry.invalidEntity ? doir.core.resolution.builtinNamed(evaluation, "void") : type;
	doir.core.components.semantics.Comptime[3] spillArguments = [
		doir.core.components.semantics.Comptime([resolvedType], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], reg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], offset, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, spillArguments[], ecrs.registry.invalidEntity);
}

private doir.lowering.Lowered preCopyConflictingCallArgs(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] operands) {
	if (operands.length == 0) return doir.lowering.Lowered.done;
	CopyMove[maxMachineArguments] moves;
	ecrs.registry.EntityId[maxMachineArguments] moveEntities;
	size_t moveCount = 0;
	size_t genIdx = 0, floatIdx = 0, unifiedIdx = 0;
	bool anyConflict = false;

	foreach (operand; operands) {
		const phys = findAssignment(*active.allocation, operand);
		immutable type = entityType(evaluation, operand);
		immutable isFloat = isFloatType(evaluation, type);
		bool hasArgReg = false;
		uint dstReg = 0;
		if (active.profile.unifiedArgSlots) {
			const regs = isFloat ? active.profile.floatArgRegs : active.profile.generalArgRegs;
			if (unifiedIdx < regs.length) {
				hasArgReg = true;
				dstReg = regs[unifiedIdx];
			}
			++unifiedIdx;
		} else if (isFloat) {
			if (floatIdx < active.profile.floatArgRegs.length) {
				hasArgReg = true;
				dstReg = active.profile.floatArgRegs[floatIdx];
			}
			++floatIdx;
		} else {
			if (genIdx < active.profile.generalArgRegs.length) {
				hasArgReg = true;
				dstReg = active.profile.generalArgRegs[genIdx];
			}
			++genIdx;
		}
		if (!hasArgReg || phys is null || phys.kind != doir.core.components.lowering.PhysicalReg.Kind.register)
			continue;
		if (isArgReg(active.profile, phys.value)) anyConflict = true;
		if (moveCount < moves.length) {
			moves[moveCount] = CopyMove(dstReg, phys.value, type, isFloat);
			moveEntities[moveCount] = operand;
			++moveCount;
		}
	}
	if (!anyConflict || moveCount == 0) return doir.lowering.Lowered.done;
	immutable copied = emitParallelCopies(active, evaluation, site, moves[0 .. moveCount]);
	if (copied != doir.lowering.Lowered.done) return copied;
	foreach (i; 0 .. moveCount)
		if (active.overrideCount < active.overrides.length)
			active.overrides[active.overrideCount++] = OperandOverride(moveEntities[i], moves[i].targetReg);
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered emitParallelCopies(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, CopyMove[] pending) {
	CopyMove[maxMachineArguments] work;
	size_t count = 0;
	foreach (ref move; pending)
		if (move.targetReg != move.sourceReg && count < work.length) work[count++] = move;
	if (count == 0) return doir.lowering.Lowered.done;
	immutable copyHook = findTargetStd(evaluation, active.key.target, "copy");
	if (copyHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: the host target has no `std.copy`", "give the machine a `std.copy` body");

	while (count > 0) {
		size_t ready = fp.pointer.notFound;
		foreach (i; 0 .. count) {
			bool blocked = false;
			foreach (j; 0 .. count)
				if (i != j && work[j].sourceReg == work[i].targetReg) blocked = true;
			if (!blocked) {
				ready = i;
				break;
			}
		}
		if (ready != fp.pointer.notFound) {
			immutable move = work[ready];
			work[ready] = work[--count];
			immutable emitted = emitRegCopy(active, evaluation, site, copyHook, move.type, move.targetReg, move.sourceReg);
			if (emitted != doir.lowering.Lowered.done) return emitted;
			continue;
		}
		immutable broken = work[0];
		immutable scratch = scratchReg(active.profile, broken.isFloat, 0);
		immutable saved = emitRegCopy(active, evaluation, site, copyHook, broken.type, scratch, broken.sourceReg);
		if (saved != doir.lowering.Lowered.done) return saved;
		foreach (i; 0 .. count)
			if (work[i].sourceReg == broken.sourceReg) work[i].sourceReg = scratch;
	}
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered emitRegCopy(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId copyHook, ecrs.registry.EntityId type, uint targetReg, uint sourceReg) {
	immutable savedResultReg = active.resultReg;
	immutable savedHasResult = active.hasResultReg;
	immutable savedSpill = active.resultSpill;
	immutable savedOverrideCount = active.overrideCount;
	scope(exit) {
		active.resultReg = savedResultReg;
		active.hasResultReg = savedHasResult;
		active.resultSpill = savedSpill;
		active.overrideCount = savedOverrideCount;
	}
	immutable fakeOperand = site;
	active.resultReg = targetReg;
	active.hasResultReg = true;
	active.resultSpill = false;
	active.overrides[0] = OperandOverride(fakeOperand, sourceReg);
	active.overrideCount = 1;
	doir.core.components.semantics.Comptime[2] copyArguments = [
		doir.core.components.semantics.Comptime([type], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([fakeOperand], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, site, copyHook, copyArguments[], type);
}


// --- machine body comptime runner --------------------------------------------

private doir.lowering.Lowered runHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType) {
	BodyRunner runner;
	runner.state = active.state;
	runner.evaluation = &evaluation;
	runner.target = active.key.target;
	scope(exit) fp.dynarray.free(runner.bindings);
	doir.core.components.semantics.Comptime ignored;
	return executeBody(runner, site, bodyEntity, arguments, resultType, 0, ignored);
}

// bounded: `maxMachineDepth`
private doir.lowering.Lowered executeBody(ref BodyRunner runner, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType, size_t depth, ref doir.core.components.semantics.Comptime outValue) {
	if (depth >= maxMachineDepth) {
		doir.core.evaluation.pending(*runner.evaluation, site, "machine emitter body exceeded maximum comptime call depth");
		return doir.lowering.Lowered.pending;
	}
	immutable mark = fp.dynarray.size(runner.bindings);
	scope(exit) cast(void) fp.dynarray.resize(runner.bindings, mark);
	immutable bound = bindMachineParams(runner, site, bodyEntity, arguments, resultType);
	if (bound != doir.lowering.Lowered.done) return bound;
	BodyYield yield;
	immutable ran = executeBlock(runner, bodyEntity, depth + 1, yield);
	if (ran != doir.lowering.Lowered.done) return ran;
	if (yield.yielded) outValue = yield.value;
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered bindMachineParams(ref BodyRunner runner, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, bodyEntity);
	if (declared is null) return arguments.length == 0 ? doir.lowering.Lowered.done : failEmit(*evaluation, site, "L-Lower: emitter body has no function type", "declare the emitter with a function type");
	immutable fnType = doir.core.types.through(*store, declared.type);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable deduced = doir.core.resolution.builtinNamed(*evaluation, "deduced_type");
	immutable typeBuiltin = doir.core.resolution.builtinNamed(*evaluation, "type");
	size_t nextArg = 0;
	foreach (parameter; formal) {
		if (runnerLineType(runner, parameter) == deduced) continue;
		doir.core.components.semantics.Comptime value;
		if (nextArg < arguments.length) value = arguments[nextArg++];
		else {
			const defVal = doir.core.folding.valueOf(*evaluation, parameter);
			if (defVal.isNull) return failEmit(*evaluation, site, "L-Lower: emitter call passes too few arguments", "pass one argument per non-deduced parameter");
			value = defVal.get;
		}
		immutable argType = inferArgType(*evaluation, value, runnerLineType(runner, parameter));
		immutable isNumber = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_;
		if (isNumber && value.entity == ecrs.registry.invalidEntity && argType != ecrs.registry.invalidEntity)
			value.entity = argType;
		if (!fp.dynarray.pushBack(runner.bindings, MachineBinding(parameter, argType, value)))
			return refuseEmit(*evaluation);
	}
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	foreach (parameter; formal) {
		if (runnerLineType(runner, parameter) != deduced) continue;
		ecrs.registry.EntityId solved = (returned !is null && returned.type == parameter) ? resultType : ecrs.registry.invalidEntity;
		foreach (typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			if (const found = findRunnerBinding(runner, typed)) {
				if (found.type != ecrs.registry.invalidEntity) solved = found.type;
			}
			break;
		}
		if (solved != ecrs.registry.invalidEntity) {
			if (!fp.dynarray.pushBack(runner.bindings, MachineBinding(parameter, typeBuiltin, doir.core.components.semantics.Comptime([solved], 0, doir.core.components.semantics.ComptimeKind.entity))))
				return refuseEmit(*evaluation);
		}
	}
	return doir.lowering.Lowered.done;
}

// bounded: `maxMachineDepth`
private doir.lowering.Lowered executeBlock(ref BodyRunner runner, ecrs.registry.EntityId blockEntity, size_t depth, ref BodyYield yield) {
	auto evaluation = runner.evaluation;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, blockEntity)) return doir.lowering.Lowered.failed;
	auto store = evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity);
	if (block is null) return failEmit(*evaluation, blockEntity, "L-Lower: expected block in machine body", "pass a block declared with `: block = { ... }`");
	immutable count = fp.dynarray.size(block.related);
	foreach (i; 0 .. count) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related[i];
		doir.core.types.demand(*evaluation, entry);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			if (!fp.dynarray.pushBack(runner.bindings, MachineBinding(entry, runnerLineType(runner, entry), doir.core.components.semantics.Comptime([entry], 0, doir.core.components.semantics.ComptimeKind.entity))))
				return refuseEmit(*evaluation);
			continue;
		}
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			const found = lookUpMachineOperand(runner, entry);
			if (!found.isNull) {
				MachineBinding bound = found.get;
				bound.source = entry;
				if (!fp.dynarray.pushBack(runner.bindings, bound)) return refuseEmit(*evaluation);
			}
			continue;
		}
		immutable ran = executeLine(runner, entry, depth, yield);
		if (ran != doir.lowering.Lowered.done || yield.yielded) return ran;
	}
	return doir.lowering.Lowered.done;
}

// bounded: `maxMachineDepth`
private doir.lowering.Lowered executeLine(ref BodyRunner runner, ecrs.registry.EntityId line, size_t depth, ref BodyYield yield) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, line)) {
		immutable type = inferArgType(*evaluation, *folded, runnerLineType(runner, line));
		return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, *folded)) ? doir.lowering.Lowered.done : refuseEmit(*evaluation);
	}
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
	const inputsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	const rawArgs = inputsComp is null ? null : fp.dynarray.slice(inputsComp.related);
	if (rawArgs.length > maxMachineArguments)
		return failEmit(*evaluation, line, "L-Lower: machine body call passes more arguments than supported", "pass at most thirty-two arguments");

	char[256] pathBuf;
	const path = doir.core.folding.stdPath(*evaluation, callee, pathBuf);
	if (path == "meta.entity_of" && rawArgs.length == 1) {
		ecrs.registry.EntityId reflected = doir.core.types.through(*store, rawArgs[0]);
		if (const found = findRunnerBinding(runner, rawArgs[0])) {
			if (found.value.kind == doir.core.components.semantics.ComptimeKind.entity && found.value.entity != ecrs.registry.invalidEntity)
				reflected = found.value.entity;
		}
		return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, runnerLineType(runner, line), doir.core.components.semantics.Comptime([reflected], 0, doir.core.components.semantics.ComptimeKind.entity))) ? doir.lowering.Lowered.done : refuseEmit(*evaluation);
	}
	if (path == "meta.type_of" && rawArgs.length == 1) {
		const found = lookUpMachineOperand(runner, rawArgs[0]);
		if (!found.isNull && found.get.value.kind == doir.core.components.semantics.ComptimeKind.entity) {
			immutable resolved = entityType(*evaluation, found.get.value.entity);
			if (resolved != ecrs.registry.invalidEntity)
				return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, runnerLineType(runner, line), doir.core.components.semantics.Comptime([resolved], 0, doir.core.components.semantics.ComptimeKind.entity))) ? doir.lowering.Lowered.done : refuseEmit(*evaluation);
		}
	}

	doir.core.components.semantics.Comptime[maxMachineArguments] values;
	foreach (i, argument; rawArgs) {
		const found = lookUpMachineOperand(runner, argument);
		if (found.isNull) {
			doir.core.evaluation.pending(*evaluation, line, "machine body argument has no comptime binding");
			return doir.lowering.Lowered.pending;
		}
		values[i] = found.get.value;
	}
	if (path == "return" || path == "block_result") {
		yield.yielded = true;
		yield.returned = path == "return";
		if (rawArgs.length == 1) yield.value = values[0];
		yield.type = runnerLineType(runner, line);
		return doir.lowering.Lowered.done;
	}
	if (path == "run_block" && rawArgs.length == 1) return spliceMachineBlock(runner, line, values[0].entity, depth, yield);
	if (path == "if" && rawArgs.length == 3 && values[0].kind == doir.core.components.semantics.ComptimeKind.integer)
		return spliceMachineBlock(runner, line, values[0].bits != 0 ? values[1].entity : values[2].entity, depth, yield);
	return executeMachineCall(runner, line, callee, path, values[0 .. rawArgs.length], depth);
}

// bounded: `maxMachineDepth`
private doir.lowering.Lowered spliceMachineBlock(ref BodyRunner runner, ecrs.registry.EntityId line, ecrs.registry.EntityId blockEntity, size_t depth, ref BodyYield outerYield) {
	if (depth >= maxMachineDepth) {
		doir.core.evaluation.pending(*runner.evaluation, line, "machine emitter block splicing exceeded maximum depth");
		return doir.lowering.Lowered.pending;
	}
	immutable mark = fp.dynarray.size(runner.bindings);
	BodyYield inner;
	immutable ran = executeBlock(runner, blockEntity, depth + 1, inner);
	cast(void) fp.dynarray.resize(runner.bindings, mark);
	if (ran != doir.lowering.Lowered.done || !inner.yielded) return ran;
	if (inner.returned) {
		outerYield = inner;
		return doir.lowering.Lowered.done;
	}
	immutable type = inferArgType(*runner.evaluation, inner.value, runnerLineType(runner, line));
	return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, inner.value)) ? doir.lowering.Lowered.done : refuseEmit(*runner.evaluation);
}

// bounded: `maxMachineDepth`
private doir.lowering.Lowered executeMachineCall(ref BodyRunner runner, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] stdName, const(doir.core.components.semantics.Comptime)[] values, size_t depth) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	char[128] builtinBuf;
	const builtin = doir.core.profile.builtinPath(*evaluation, callee, builtinBuf);
	immutable shouldFold = builtin.length != 0 || stdName.length != 0 || !doir.core.evaluation.hasBody(*store, callee);
	if (shouldFold) {
		doir.core.components.semantics.Comptime foldedValue;
		immutable savedHook = evaluation.typeHook;
		void* savedContext;
		savedContext = evaluation.typeContext;
		evaluation.typeHook = &runnerTypeHook;
		evaluation.typeContext = &runner;
		scope(exit) {
			evaluation.typeHook = savedHook;
			evaluation.typeContext = savedContext;
		}
		final switch (doir.core.folding.foldCallWith(*evaluation, line, line, values, foldedValue)) {
			case doir.core.folding.Folding.folded:
				immutable type = inferArgType(*evaluation, foldedValue, runnerLineType(runner, line));
				return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, foldedValue)) ? doir.lowering.Lowered.done : refuseEmit(*evaluation);
			case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed:
				return doir.lowering.Lowered.failed;
			case doir.core.folding.Folding.pending:
				if (!doir.core.evaluation.hasBody(*store, callee)) return doir.lowering.Lowered.pending;
				if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, callee)) return doir.lowering.Lowered.failed;
				evaluation.pendingAt = ecrs.registry.invalidEntity;
				break;
		}
	}
	doir.core.components.semantics.Comptime calledValue;
	immutable ran = executeBody(runner, line, callee, values, runnerLineType(runner, line), depth, calledValue);
	if (ran != doir.lowering.Lowered.done) return ran;
	immutable type = inferArgType(*evaluation, calledValue, runnerLineType(runner, line));
	return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, calledValue)) ? doir.lowering.Lowered.done : refuseEmit(*evaluation);
}


// --- assembler fold helpers --------------------------------------------------

private doir.core.host.HookResult foldReturnRegister(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length == 1 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity && !active.hasResultReg)
		active.resultIsFloat = isFloatType(evaluation, given[0].entity);
	immutable reg = assignReturnReg(active);
	return numberResult(evaluation, call, reg, result);
}

private doir.core.host.HookResult foldRegisterFor(ref EmitState, ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 2)
		return failHook(evaluation, call, "REG-Phys: `register_for` expects a runtime value", "pass a runtime binding to `register_for`");
	immutable typeEntity = given[0].kind == doir.core.components.semantics.ComptimeKind.entity ? given[0].entity : ecrs.registry.invalidEntity;
	if (given[1].kind != doir.core.components.semantics.ComptimeKind.entity) {
		if (active.standalone !is null)
			return materializeConstantInScratch(active, evaluation, call, typeEntity, given[1], result);
		return failHook(evaluation, call, "REG-Phys: `register_for` expects a runtime value", "pass a runtime binding to `register_for`");
	}
	immutable target = given[1].entity;
	if (const overridden = findOverride(active, target))
		return numberResult(evaluation, call, overridden.register, result);
	const phys = findAssignment(*active.allocation, target);
	if (phys is null) {
		immutable through = doir.core.types.through(*evaluation.store, target);
		if (const overThrough = findOverride(active, through))
			return numberResult(evaluation, call, overThrough.register, result);
		const physThrough = findAssignment(*active.allocation, through);
		if (physThrough is null) {
			if (active.standalone !is null) {
				const constant = doir.core.folding.valueOf(evaluation, target);
				if (!constant.isNull)
					return materializeConstantInScratch(active, evaluation, call, typeEntity, constant.get, result);
			}
			return failHook(evaluation, call, "REG-Phys: `register_for` found no physical register for this value", "ensure the value has a runtime definition in this function");
		}
		return resolvePhysicalForRead(active, evaluation, call, through, *physThrough, result);
	}
	return resolvePhysicalForRead(active, evaluation, call, target, *phys, result);
}

private doir.core.host.HookResult materializeConstantInScratch(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId typeEntity, doir.core.components.semantics.Comptime constant, ref doir.core.components.semantics.Comptime result) {
	ulong bits = constant.bits;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) {
		bits = constant.entity;
	} else if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer
		|| constant.kind == doir.core.components.semantics.ComptimeKind.bytes) {
		if (active.standalone is null || active.standalone.registerComptimeConstant is null
			|| !active.standalone.registerComptimeConstant(active.standalone.context, constant, evaluation, bits))
			return failHook(evaluation, call, "MEM-Comptime: failed to materialize comptime static or string constant", "ensure ComptimeMemory is active");
	}
	immutable bodyEntity = findTargetStd(evaluation, active.key.target, "comptime_to_runtime");
	if (bodyEntity == ecrs.registry.invalidEntity)
		return failHook(evaluation, call, "T-Sig: the host target has no `std.comptime_to_runtime`", "give the machine a `std.comptime_to_runtime` body");
	immutable resolvedType = typeEntity != ecrs.registry.invalidEntity ? typeEntity : constant.entity;
	immutable isFlt = isFloatType(evaluation, resolvedType);
	immutable scratchIndex = isFlt ? active.usedFloatScratch : active.usedGenScratch;
	immutable scratch = scratchReg(active.profile, isFlt, scratchIndex);
	if (isFlt) {
		if (active.usedFloatScratch + 1 < active.profile.floatScratchRegs.length) ++active.usedFloatScratch;
	} else {
		if (active.usedGenScratch + 1 < active.profile.generalScratchRegs.length) ++active.usedGenScratch;
	}
	immutable savedHas = active.hasResultReg;
	immutable savedReg = active.resultReg;
	immutable savedFlt = active.resultIsFloat;
	active.hasResultReg = true;
	active.resultReg = scratch;
	active.resultIsFloat = isFlt;
	scope(exit) {
		active.hasResultReg = savedHas;
		active.resultReg = savedReg;
		active.resultIsFloat = savedFlt;
	}
	doir.core.components.semantics.Comptime[1] valueArguments = [
		doir.core.components.semantics.Comptime([resolvedType], bits, isFlt ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = runHook(active, evaluation, call, bodyEntity, valueArguments[], resolvedType);
	if (ran != doir.lowering.Lowered.done) return doir.core.host.HookResult.failed;
	return numberResult(evaluation, call, scratch, result);
}

private doir.core.host.HookResult resolvePhysicalForRead(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId entity, doir.core.components.lowering.PhysicalReg phys, ref doir.core.components.semantics.Comptime result) {
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
		return numberResult(evaluation, call, phys.value, result);
	if (!active.inCallMarshal)
		return failHook(evaluation, call, "REG-Phys: spilled value was not materialized into a scratch register before `register_for`", "ensure the machine declares scratch registers and spill hooks");
	immutable type = entityType(evaluation, entity);
	immutable isFloat = isFloatType(evaluation, type);
	immutable scratch = scratchReg(active.profile, isFloat, 0);
	immutable loaded = emitSpillOp(active, evaluation, call, "load_spill", type, scratch, phys.value);
	if (loaded != doir.lowering.Lowered.done) return doir.core.host.HookResult.failed;
	return numberResult(evaluation, call, scratch, result);
}

private doir.core.host.HookResult foldLabelNumber(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return failHook(evaluation, call, "B-Label: `label_number` expects a label or function entity", "pass a label placed by `std.place_label()` or a function entity");
	immutable entity = given[0].entity;
	immutable localNum = localLabelNumber(active, entity);
	if (localNum != 0) return numberResult(evaluation, call, localNum, result);
	if (entity == active.calleeTarget && active.calleeLabelNumber != 0)
		return numberResult(evaluation, call, active.calleeLabelNumber, result);
	if (entity == active.symbolEntity || entity == active.key.routine)
		return numberResult(evaluation, call, cast(ulong) active.funcSlot << 16, result);
	return failHook(evaluation, call, "B-Label: this entity names no label or function in the active emission unit", "pass a label from `std.place_label()` or a direct callee");
}

private doir.core.host.HookResult foldCalleeSavedAt(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].bits >= active.calleeSavedCount)
		return failHook(evaluation, call, "REG-Phys: `callee_saved_at` index is out of range", "pass an index below `compiler.assembler.callee_saved_count(function)`");
	return numberResult(evaluation, call, active.calleeSavedRegs[cast(size_t) given[1].bits], result);
}

private doir.core.host.HookResult foldStackOffset(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ref doir.core.components.semantics.Comptime result) {
	foreach (ref slot; fp.dynarray.slice(active.allocation.stackAllocations))
		if (slot.statement == active.currentStatement)
			return numberResult(evaluation, call, slot.offset, result);
	return failHook(evaluation, call, "MEM-Stack: `stack_offset` called outside a `std.stack.allocate` statement", "call `compiler.assembler.stack_offset()` only inside `std.stack.allocate`");
}

private doir.core.host.HookResult foldCallArguments(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length == 0 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity)
		return failHook(evaluation, call, "T-Sig: `argument_count` and `argument` expect a call entity", "pass the call handle supplied to `compiler_impl.call`");
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, given[0].entity);
	const callOperands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (path == "argument_count") return numberResult(evaluation, call, callOperands.length, result);
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].bits >= callOperands.length)
		return failHook(evaluation, call, "T-Sig: `argument` index out of bounds", "pass an index below `compiler.argument_count(call)`");
	result = doir.core.components.semantics.Comptime([callOperands[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}


// --- small helpers -----------------------------------------------------------

private EmitState* emitStateOf(ref doir.semantics.Semantics semantics) {
	assert(semantics.emitContext !is null, "semantics.emitContext must be set before emission queries run");
	return cast(EmitState*) semantics.emitContext;
}

private const(doir.core.lowering.CalleeReference)* findCalleeReference(ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	foreach (ref item; fp.dynarray.slice(lowered.callees))
		if (item.callSite == statement) return &item;
	return null;
}

private doir.lowering.Lowered collectReachable(ref doir.query.QueryEngine engine, ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports, bool recordStats) {
	if (!fp.dynarray.pushBack(worklist, rootKey)) return refuseEmit(evaluation);
	for (size_t index = 0; index < fp.dynarray.size(worklist); ++index) {
		immutable current = worklist[index];
		const lowered = doir.query.query!LowerFunction(engine, current);
		if (lowered is null) {
			evaluation.refused = true;
			return doir.lowering.Lowered.failed;
		}
		if (lowered.outcome != doir.core.lowering.Lowered.done)
			return mapCoreOutcome(evaluation, lowered.outcome, lowered.pendingAt, lowered.pendingReason);
		if (index == 0 && recordStats) state.runtimeLines = lowered.runtimeLines;
		if (index == 0 && lowered.runtimeLines == 0) return doir.lowering.Lowered.done;
		if (recordStats) state.emittedLabels += countPlaceLabels(evaluation, lowered.lowered.root);
		foreach (ref calleeRef; fp.dynarray.slice(lowered.lowered.callees)) {
			if (recordStats) ++state.emittedCalls;
			if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, calleeRef.routine)) {
				bool seenImport = false;
				foreach (existing; fp.dynarray.slice(imports)) {
					if (existing == calleeRef.routine) seenImport = true;
				}
				if (!seenImport && !fp.dynarray.pushBack(imports, calleeRef.routine)) return refuseEmit(evaluation);
				continue;
			}
			FunctionKey calleeKey;
			if (!buildCalleeKey(lowered.lowered, calleeRef, current.target, current.targetIndex, calleeKey))
				return failEmit(evaluation, calleeRef.callSite, "C-Specialize: direct call exceeds maximum inline specialization arguments", "reduce the number of comptime parameters on this function");
			bool seen = false;
			foreach (ref existing; fp.dynarray.slice(worklist))
				if (functionKeysEqual(existing, calleeKey)) seen = true;
			if (!seen && !fp.dynarray.pushBack(worklist, calleeKey)) return refuseEmit(evaluation);
		}
	}
	return doir.lowering.Lowered.done;
}

private doir.lowering.Lowered runWriteObject(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program, ecrs.registry.EntityId target) {
	immutable writer = findTargetHook(evaluation, target, "write_object");
	if (writer == ecrs.registry.invalidEntity)
		return failEmit(evaluation, program, "O-Format: the host target has no `compiler_impl.write_object`, so the program's code is never written", "paste an executable format into the host's backend namespace beside its machine");
	if (state.comptime !is null) {
		doir.core.components.semantics.Comptime ignored;
		final switch (doir.comptime.evaluate(*state.comptime, evaluation, program, writer, null, ignored, doir.comptime.FailurePolicy.reportErrors)) {
			case doir.core.host.HookResult.done:
				return doir.lowering.Lowered.done;
			case doir.core.host.HookResult.pending:
				return doir.lowering.Lowered.pending;
			case doir.core.host.HookResult.failed:
				return doir.lowering.Lowered.failed;
		}
	}
	return runZeroArgBody(state, evaluation, program, writer, target);
}

private bool buildCalleeKey(ref const doir.core.lowering.LoweredFunction lowered, ref const doir.core.lowering.CalleeReference calleeRef, ecrs.registry.EntityId target, size_t targetIndex, ref FunctionKey key) {
	if (calleeRef.keyCount > maxSpecializationKeys) return false;
	key = FunctionKey.init;
	key.routine = calleeRef.routine;
	key.target = target;
	key.targetIndex = targetIndex;
	key.keyCount = calleeRef.keyCount;
	const entries = fp.dynarray.slice(lowered.calleeKeys);
	foreach (i; 0 .. calleeRef.keyCount) {
		const entry = entries[calleeRef.keyStart + i];
		key.keys[i] = SpecializationEntry([entry.parameter], entry.value);
	}
	return true;
}

private const(LabelSlot)* ensureSlot(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ref const FunctionKey key) {
	foreach (ref item; fp.dynarray.slice(state.labelSlots))
		if (functionKeysEqual(item.key, key)) return &item;
	ecrs.registry.EntityId sym = key.routine;
	if (key.keyCount > 0) {
		sym = ecrs.context.addEntity(*evaluation.store);
		if (sym == ecrs.registry.invalidEntity) return null;
		if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Name)(*evaluation.store, sym, *named);
		if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, sym, *typed);
	}
	immutable nextSlot = cast(uint) (fp.dynarray.size(state.labelSlots) + 1);
	if (!fp.dynarray.pushBack(state.labelSlots, LabelSlot([sym], key, nextSlot))) return null;
	return &state.labelSlots[fp.dynarray.size(state.labelSlots) - 1];
}

private void collectCalleeSaved(ref ActiveFunction active) {
	active.calleeSavedCount = 0;
	foreach (reg; 0 .. doir.core.regalloc.maxPhysicalRegs) {
		immutable word = reg / 64;
		immutable bit = reg % 64;
		if ((active.allocation.usedCalleeSavedMask[word] & (1UL << bit)) != 0)
			active.calleeSavedRegs[active.calleeSavedCount++] = reg;
	}
}

private bool collectLocalLabels(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements) {
	uint labelIndex = 0;
	foreach (statement; statements) {
		immutable callee = doir.core.types.through(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*evaluation.store, statement).callee);
		char[256] pathBuf;
		if (doir.core.folding.stdPath(evaluation, callee, pathBuf) != "place_label") continue;
		++labelIndex;
		immutable labelId = (cast(ulong) active.funcSlot << 16) | labelIndex;
		if (!fp.dynarray.pushBack(active.localLabels, LocalLabel(statement, labelId))) return false;
	}
	return true;
}

private ulong localLabelNumber(ref const ActiveFunction active, ecrs.registry.EntityId statement) {
	foreach (ref item; fp.dynarray.slice(active.localLabels))
		if (item.statement == statement) return item.number;
	return 0;
}

private const(LocalLabel)* findLocalLabel(ref const ActiveFunction active, ecrs.registry.EntityId statement) {
	foreach (ref item; fp.dynarray.slice(active.localLabels))
		if (item.statement == statement) return &item;
	return null;
}

private ulong contributionSectionSize(ref const doir.emission.Contribution contribution, size_t section) {
	foreach (ref part; fp.dynarray.slice(contribution.sections))
		if (part.section == section) return fp.dynarray.size(part.bytes);
	return 0;
}

private size_t findTargetCodeSection(ref doir.core.evaluation.Evaluation evaluation, ref const doir.emission.Emission emission, ecrs.registry.EntityId target) {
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
			if (memberName is null || doir.core.strings.text(*evaluation.strings, memberName.value) != "code") continue;
			const resolved = doir.core.resolution.alpha(evaluation, member, member, null);
			immutable targetEntity = resolved.outcome == doir.core.resolution.Outcome.found ? doir.core.types.demandThrough(evaluation, resolved.entity) : doir.core.types.demandThrough(evaluation, member);
			const foundValue = doir.core.folding.valueOf(evaluation, targetEntity);
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer && foundValue.get.bits < fp.dynarray.size(emission.sections))
				return cast(size_t) foundValue.get.bits;
		}
	}
	return fp.pointer.notFound;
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
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer)
				return foundValue.get.bits;
		}
	}
	return 0;
}

private void recordLocalLabelOffset(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	auto emission = active.state.emission;
	if (emission is null || emission.activeContribution is null) return;
	immutable codeSec = findTargetCodeSection(evaluation, *emission, active.key.target);
	if (codeSec == fp.pointer.notFound) return;
	immutable offset = contributionSectionSize(*emission.activeContribution, codeSec);
	foreach (ref item; fp.dynarray.slice(active.localLabels)) {
		if (item.statement != statement) continue;
		item.section = codeSec;
		item.byteOffset = offset;
		item.placed = true;
		return;
	}
}

private bool resolveLocalLabelRelocations(ref const ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Contribution contribution) {
	auto relocs = fp.dynarray.slice(contribution.relocations);
	if (relocs.length == 0) return true;
	immutable bigEndian = targetByteOrder(evaluation, active.key.target) != 0;
	size_t kept = 0;
	foreach (reloc; relocs) {
		const label = findLocalLabel(active, reloc.target);
		if (label is null) {
			relocs[kept++] = reloc;
			continue;
		}
		if (!label.placed || label.section != reloc.section) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: intra-function jump targets an unplaced or cross-section label", "place the label in the same code section with `std.place_label`");
			return false;
		}
		if (reloc.kind != doir.emission.RelocationKind.pcRelative32) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: intra-function label relocation must use `pc_relative_32`", "use `compiler.relocations.pc_relative_32` for local branches");
			return false;
		}
		if (!patchLocalDisp32(evaluation, contribution, reloc, label.byteOffset, bigEndian)) return false;
	}
	cast(void) fp.dynarray.resize(contribution.relocations, kept);
	return true;
}

private bool patchLocalDisp32(ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Contribution contribution, ref const doir.emission.Relocation reloc, ulong targetOffset, bool bigEndian) {
	foreach (ref part; fp.dynarray.slice(contribution.sections)) {
		if (part.section != reloc.section) continue;
		auto buffer = fp.dynarray.slice(part.bytes);
		if (reloc.offset > buffer.length || buffer.length - reloc.offset < 4) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: local label patch site extends past emitted bytes", "emit a 32-bit placeholder before recording the branch relocation");
			return false;
		}
		immutable long displacement = cast(long) targetOffset + reloc.addend - cast(long) reloc.offset;
		if (displacement < int.min || displacement > int.max) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: local branch target exceeds signed 32-bit displacement", "keep local branch targets within 2 GiB");
			return false;
		}
		immutable uint encoded = cast(uint) cast(int) displacement;
		immutable pos = cast(size_t) reloc.offset;
		foreach (byteIdx; 0 .. 4) {
			immutable shift = (bigEndian ? (3 - byteIdx) : byteIdx) * 8;
			buffer[pos + byteIdx] = cast(ubyte) ((encoded >> shift) & 0xFF);
		}
		return true;
	}
	cast(void) failEmit(evaluation, reloc.site, "O-Reloc: local branch relocation refers to an empty section contribution", "emit the branch instruction into `object.code` before relocating");
	return false;
}

private bool hasReturnStatement(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements) {
	foreach (statement; statements) {
		immutable callee = doir.core.types.through(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*evaluation.store, statement).callee);
		char[256] pathBuf;
		if (doir.core.folding.stdPath(evaluation, callee, pathBuf) == "return") return true;
	}
	return false;
}

private void resetStatementState(ref ActiveFunction active, ecrs.registry.EntityId statement) {
	active.currentStatement = statement;
	active.currentCall = ecrs.registry.invalidEntity;
	active.calleeTarget = ecrs.registry.invalidEntity;
	active.calleeLabelNumber = 0;
	active.currentLabelNumber = 0;
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	active.resultReg = 0;
	active.resultSpillOffset = 0;
	active.hasResultReg = false;
	active.resultSpill = false;
	active.resultIsFloat = false;
}

private const(OperandOverride)* findOverride(ref const ActiveFunction active, ecrs.registry.EntityId entity) {
	foreach (i; 0 .. active.overrideCount)
		if (active.overrides[i].entity == entity) return &active.overrides[i];
	return null;
}

private const(doir.core.components.lowering.PhysicalReg)* findAssignment(ref const doir.core.regalloc.AllocationResult allocation, ecrs.registry.EntityId entity) {
	foreach (ref item; fp.dynarray.slice(allocation.assignments))
		if (item.entity == entity) return &item.physicalReg;
	return null;
}

private uint scratchReg(ref const doir.core.regalloc.RegisterProfile profile, bool isFloat, size_t index) {
	const bank = (isFloat && profile.floatScratchRegs.length != 0) ? profile.floatScratchRegs : profile.generalScratchRegs;
	if (bank.length != 0) return bank[index < bank.length ? index : 0];
	const fallback = (isFloat && profile.floatRegs.length != 0) ? profile.floatRegs : profile.generalRegs;
	return fallback.length != 0 ? fallback[$ - 1] : 0;
}

private uint takeScratch(ref ActiveFunction active, bool isFloat) {
	if (isFloat && active.profile.floatScratchRegs.length != 0)
		return scratchReg(active.profile, true, active.usedFloatScratch++);
	return scratchReg(active.profile, false, active.usedGenScratch++);
}

private uint pickOutputScratch(ref ActiveFunction active, bool isFloat) {
	const bank = (isFloat && active.profile.floatScratchRegs.length != 0) ? active.profile.floatScratchRegs : active.profile.generalScratchRegs;
	immutable used = (isFloat && active.profile.floatScratchRegs.length != 0) ? active.usedFloatScratch : active.usedGenScratch;
	if (bank.length == 0) return scratchReg(active.profile, isFloat, 0);
	return used < bank.length ? bank[used] : bank[0];
}

private uint assignReturnReg(ref ActiveFunction active) {
	if (active.hasResultReg) return active.resultReg;
	active.resultReg = pickOutputScratch(active, active.resultIsFloat);
	active.hasResultReg = true;
	active.resultSpill = false;
	return active.resultReg;
}

private bool isArgReg(ref const doir.core.regalloc.RegisterProfile profile, uint reg) {
	foreach (candidate; profile.generalArgRegs) {
		if (candidate == reg) return true;
	}
	foreach (candidate; profile.floatArgRegs) {
		if (candidate == reg) return true;
	}
	return false;
}

private ecrs.registry.EntityId entityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	return declared is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, declared.type);
}

private bool isFloatType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, type);
	return (doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
}

private const(MachineBinding)* findRunnerBinding(ref const BodyRunner runner, ecrs.registry.EntityId source) {
	auto list = fp.dynarray.slice(runner.bindings);
	foreach_reverse (ref binding; list)
		if (binding.source == source) return &binding;
	return null;
}

private ecrs.registry.EntityId runnerResolveType(ref BodyRunner runner, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return type;
	immutable through = doir.core.types.through(*runner.evaluation.store, type);
	if (const bound = findRunnerBinding(runner, through)) {
		if (bound.value.kind == doir.core.components.semantics.ComptimeKind.entity && bound.value.entity != ecrs.registry.invalidEntity)
			return doir.core.types.demandThrough(*runner.evaluation, bound.value.entity);
	}
	return doir.core.types.demandThrough(*runner.evaluation, through);
}

// wrapper: Evaluation.typeHook callback for machine body folding
private ecrs.registry.EntityId runnerTypeHook(void* raw, ecrs.registry.EntityId type) {
	return runnerResolveType(*cast(BodyRunner*) raw, type);
}

private ecrs.registry.EntityId runnerLineType(ref BodyRunner runner, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*runner.evaluation.store, entity);
	return declared is null ? ecrs.registry.invalidEntity : runnerResolveType(runner, declared.type);
}

private ecrs.registry.EntityId inferArgType(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value, ecrs.registry.EntityId fallback) {
	immutable isNumber = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_;
	if (isNumber && value.entity != ecrs.registry.invalidEntity) return doir.core.types.through(*evaluation.store, value.entity);
	if (value.kind == doir.core.components.semantics.ComptimeKind.entity && value.entity != ecrs.registry.invalidEntity) {
		immutable declared = entityType(evaluation, value.entity);
		if (declared != ecrs.registry.invalidEntity) return declared;
	}
	return fallback;
}

private std.typecons.Nullable!MachineBinding lookUpMachineOperand(ref BodyRunner runner, ecrs.registry.EntityId argument) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (const found = findRunnerBinding(runner, argument)) return typeof(return)(*found);
	immutable target = doir.core.types.through(*store, argument);
	if (const found = findRunnerBinding(runner, target)) return typeof(return)(*found);
	const constant = doir.core.folding.valueOf(*evaluation, argument);
	if (!constant.isNull) {
		doir.core.components.semantics.Comptime resolved = constant.get;
		immutable isNumber = resolved.kind == doir.core.components.semantics.ComptimeKind.integer || resolved.kind == doir.core.components.semantics.ComptimeKind.float_;
		if (isNumber && resolved.entity != ecrs.registry.invalidEntity) resolved.entity = runnerResolveType(runner, resolved.entity);
		immutable type = inferArgType(*evaluation, resolved, runnerLineType(runner, target));
		return typeof(return)(MachineBinding(argument, type, resolved));
	}
	if (runnerLineType(runner, target) == doir.core.resolution.builtinNamed(*evaluation, "void"))
		return typeof(return)(MachineBinding(argument, doir.core.resolution.builtinNamed(*evaluation, "void"), doir.core.components.semantics.Comptime.init));
	if (doir.core.evaluation.hasBody(*store, target))
		return typeof(return)(MachineBinding(argument, runnerLineType(runner, target), doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity)));
	return typeof(return).init;
}

// bounded: `segments.length`
private ecrs.registry.EntityId findTargetPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char[])[] segments) {
	if (block == ecrs.registry.invalidEntity || segments.length == 0 || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	immutable leaf = segments.length == 1;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		immutable hasEntries = leaf
			? doir.core.evaluation.hasBody(*evaluation.store, entry)
			: ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != segments[0] || !hasEntries) continue;
		if (leaf) {
			if (!doir.core.evaluation.ensureBodyHydrated(evaluation, entry)) return ecrs.registry.invalidEntity;
			return entry;
		}
		immutable found = findTargetPath(evaluation, entry, segments[1 .. $]);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

// wrapper: pins root namespace to `std` for target primitive lookup
private ecrs.registry.EntityId findTargetStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] path) {
	return findTargetUnder(evaluation, target, "std", path);
}

// wrapper: pins root namespace to `comptime_impl` for checked comptime override lookup
private ecrs.registry.EntityId findTargetComptime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] path) {
	return findTargetUnder(evaluation, target, "comptime_impl", path);
}

private ecrs.registry.EntityId findTargetUnder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, string root, const(char)[] path) {
	const(char)[][16] segments;
	size_t count = 1;
	segments[0] = root;
	size_t start = 0;
	foreach (i; 0 .. path.length + 1) {
		if (i < path.length && path[i] != '.') continue;
		if (count == segments.length) return ecrs.registry.invalidEntity;
		segments[count++] = path[start .. i];
		start = i + 1;
	}
	return findTargetPath(evaluation, target, segments[0 .. count]);
}

private ecrs.registry.EntityId findTargetHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, string name) {
	const(char[])[2] path = ["compiler_impl", name];
	return findTargetPath(evaluation, target, path[]);
}

private size_t countTopLevelRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, program);
	if (block is null) return 0;
	size_t count = 0;
	foreach (entry; fp.dynarray.slice(block.related))
		if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*evaluation.store, entry)) ++count;
	return count;
}

private bool hasTopLevelRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	return countTopLevelRuntime(evaluation, program) != 0;
}

private size_t countPlaceLabels(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, root);
	if (block is null) return 0;
	size_t count = 0;
	foreach (statement; fp.dynarray.slice(block.related)) {
		immutable callee = doir.core.types.through(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*evaluation.store, statement).callee);
		char[256] pathBuf;
		if (doir.core.folding.stdPath(evaluation, callee, pathBuf) == "place_label") ++count;
	}
	return count;
}

private bool calleesEqual(ref const doir.core.lowering.LoweredFunction first, ref const doir.core.lowering.LoweredFunction second) {
	const left = fp.dynarray.slice(first.callees);
	const right = fp.dynarray.slice(second.callees);
	if (left.length != right.length) return false;
	foreach (i; 0 .. left.length)
		if (left[i].callSite != right[i].callSite || left[i].routine != right[i].routine || left[i].keyStart != right[i].keyStart || left[i].keyCount != right[i].keyCount)
			return false;
	const leftKeys = fp.dynarray.slice(first.calleeKeys);
	const rightKeys = fp.dynarray.slice(second.calleeKeys);
	if (leftKeys.length != rightKeys.length) return false;
	foreach (i; 0 .. leftKeys.length)
		if (leftKeys[i].parameter != rightKeys[i].parameter || leftKeys[i].value.kind != rightKeys[i].value.kind
			|| leftKeys[i].value.entity != rightKeys[i].value.entity || leftKeys[i].value.bits != rightKeys[i].value.bits)
			return false;
	return true;
}

private bool allocationsEqual(ref const AllocatedResult first, ref const AllocatedResult second) {
	if (first.ok != second.ok || first.allocation.virtualRegCount != second.allocation.virtualRegCount
		|| first.allocation.spillSlotCount != second.allocation.spillSlotCount
		|| first.allocation.spillBytes != second.allocation.spillBytes
		|| first.allocation.stackFrameBytes != second.allocation.stackFrameBytes
		|| first.allocation.usedCalleeSavedMask != second.allocation.usedCalleeSavedMask)
		return false;
	const leftSlots = fp.dynarray.slice(first.allocation.stackAllocations);
	const rightSlots = fp.dynarray.slice(second.allocation.stackAllocations);
	if (leftSlots.length != rightSlots.length) return false;
	foreach (i; 0 .. leftSlots.length)
		if (leftSlots[i].statement != rightSlots[i].statement || leftSlots[i].offset != rightSlots[i].offset
			|| leftSlots[i].sizeBytes != rightSlots[i].sizeBytes || leftSlots[i].alignBytes != rightSlots[i].alignBytes)
			return false;
	const leftAssign = fp.dynarray.slice(first.allocation.assignments);
	const rightAssign = fp.dynarray.slice(second.allocation.assignments);
	if (leftAssign.length != rightAssign.length) return false;
	foreach (i; 0 .. leftAssign.length)
		if (leftAssign[i].entity != rightAssign[i].entity || leftAssign[i].virtualReg != rightAssign[i].virtualReg
			|| leftAssign[i].physicalReg.value != rightAssign[i].physicalReg.value
			|| leftAssign[i].physicalReg.kind != rightAssign[i].physicalReg.kind)
			return false;
	return true;
}

private void recordQueryLogs(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.evaluation.WriteLog writes, ref doir.core.evaluation.ReadLog reads, size_t reported) {
	foreach (ref item; fp.dynarray.slice(writes.items))
		if (!doir.query.recordOutput(engine, doir.components.query.Output(item.component, item.strip, item.hash, [item.entity]), doir.query.OutputUniqueness.shared_)) return;
	foreach (entity; fp.dynarray.slice(reads.entities))
		if (!doir.query.read(engine, entity)) return;
	transferDiagnostics(engine, evaluation, reported);
	if (evaluation.refused) {
		evaluation.refused = false;
		doir.query.fail(engine);
	}
}

private void transferDiagnostics(ref doir.query.QueryEngine engine, ref doir.core.evaluation.Evaluation evaluation, size_t from) {
	auto diagnostics = fp.dynarray.slice(evaluation.diagnostics);
	foreach (ref diagnostic; diagnostics[from .. $]) {
		doir.core.diagnostics.Related[8] related;
		size_t count = 0;
		foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations))
			if (count < related.length) related[count++] = doir.core.diagnostics.Related([annotation.target], fp.string.slice(annotation.message));
		cast(void) doir.query.report(engine, diagnostic.subject, diagnostic.kind, fp.string.slice(diagnostic.message), fp.string.slice(diagnostic.hint), related[0 .. count]);
	}
	foreach (ref diagnostic; diagnostics[from .. $]) doir.core.diagnostics.free(diagnostic);
	cast(void) fp.dynarray.removeLast(evaluation.diagnostics, diagnostics.length - from);
}

private doir.lowering.Lowered mapCoreOutcome(ref doir.core.evaluation.Evaluation evaluation, doir.core.lowering.Lowered outcome, ecrs.registry.EntityId pendingAt, string pendingReason) {
	final switch (outcome) {
		case doir.core.lowering.Lowered.done: return doir.lowering.Lowered.done;
		case doir.core.lowering.Lowered.failed: return doir.lowering.Lowered.failed;
		case doir.core.lowering.Lowered.pending:
			if (evaluation.pendingAt == ecrs.registry.invalidEntity && pendingAt != ecrs.registry.invalidEntity)
				doir.core.evaluation.pending(evaluation, pendingAt, pendingReason);
			return doir.lowering.Lowered.pending;
	}
}

private doir.core.lowering.Lowered toCoreOutcome(doir.lowering.Lowered outcome) {
	final switch (outcome) {
		case doir.lowering.Lowered.done: return doir.core.lowering.Lowered.done;
		case doir.lowering.Lowered.failed: return doir.core.lowering.Lowered.failed;
		case doir.lowering.Lowered.pending: return doir.core.lowering.Lowered.pending;
	}
}

private doir.core.host.HookResult numberResult(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ulong value, ref doir.core.components.semantics.Comptime result) {
	immutable type = entityType(evaluation, call);
	result = doir.core.components.semantics.Comptime([type], value, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult failHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, hint);
	return doir.core.host.HookResult.failed;
}

private ecrs.registry.EntityId sourceSite(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*evaluation.store, entity);
	if (prov !is null && prov.source != ecrs.registry.invalidEntity) return prov.source;
	return entity;
}

private doir.lowering.Lowered failEmit(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, sourceSite(evaluation, site), diagnose.Kind.error, message, hint);
	return doir.lowering.Lowered.failed;
}

private doir.lowering.Lowered refuseEmit(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return doir.lowering.Lowered.failed;
}


// --- tests -------------------------------------------------------------------

@system unittest { // query keys and values satisfy E-Remap and query protocol checks
	static assert(ecrs.registry.hasRemapEntities!SpecializationEntry, "SpecializationEntry implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!FunctionKey, "FunctionKey implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!LoweredResult, "LoweredResult implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AllocatedResult, "AllocatedResult implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!EmittedResult, "EmittedResult implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PlaceKey, "PlaceKey implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!PlacedResult, "PlacedResult implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!LabelSlot, "LabelSlot implements remapEntities");
	static assert(doir.query.isQuery!LowerFunction, "LowerFunction satisfies Query protocol");
	static assert(doir.query.isQuery!AllocateRegisters, "AllocateRegisters satisfies Query protocol");
	static assert(doir.query.isQuery!EmitFunction, "EmitFunction satisfies Query protocol");
	static assert(doir.query.isQuery!PlaceSections, "PlaceSections satisfies Query protocol");
}
