/// Standalone per-function machine body emitter (`roadmap.md` Phase 9, Phase 12 & Phase 13).
/// Evaluates DOIR-source architecture/ABI emitter bodies (`architectures/architecture.x86.doir`, `abis/abi.x86_64.sysv.doir`, `os/os.comptime.doir`, `formats/format.jit.doir`, etc.) against detached lowered IR and linear-scan register allocations without requiring a `QueryEngine`, writing bytes and relocations into an isolated `doir.core.emission.Contribution`.
/// Full `DOIR`'s `doir.emit` wraps this engine inside memoized `LowerFunction`, `AllocateRegisters`, `EmitFunction`, and `PlaceSections` queries.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitCore state;
/// scope(exit) free(state);
/// assert(targetProfile(state, ecrs.registry.invalidEntity) is null);
/// ---
module doir.core.emit;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.emission;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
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
enum size_t maxMachineDepth = 512;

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
	size_t targetIndex = 0; /// Per-target component index in `doir.core.components.lowering`.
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


/// Register ranges declared by one target backend and the lazily built `OwnedRegisterProfile`.
struct TargetProfile {
	mixin ecrs.relation.Relates!"target";
	fp.dynarray.DynamicArray!(doir.core.regalloc.RegisterRange) ranges; /// Declared register ranges, in evaluation order.
	doir.core.regalloc.OwnedRegisterProfile profile; /// Built register profile for this target.
	bool unifiedArgSlots = false; /// True when the ABI declares shared positional GPR/float argument slots (e.g. Win64).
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


/// Standalone query-free emission state holding declared target register profiles, stable label slots, and the active machine-body frame.
struct EmitCore {
	fp.dynarray.DynamicArray!TargetProfile targets; /// Per-target declared register ranges and profiles; owned.
	fp.dynarray.DynamicArray!LabelSlot labelSlots; /// Stable specialization-to-label slot map; owned.
	doir.core.emission.Emission* emission = null; /// Borrowed target emission while emitting a function.
	ActiveFunction* active = null; /// Active emission frame while a machine body runs, or null.
}

/// Optional comptime and standalone-JIT hooks passed to `emitStandaloneFunction` (`roadmap.md` Phase 12 & Phase 13).
struct StandaloneHooks {
	void* context = null; /// Opaque caller context forwarded to every callback.
	bool comptimeMode = false; /// True to emit `comptime_impl.*` checked operations, deadline polls, and frame tracking.
	bool hasComptimeMemory = false; /// True when `ComptimeMemory` frame enter/exit and checked memory calls should be emitted.
	bool pollDeadline = false; /// True to emit cooperative `IL-Steps` deadline polls at function entries and labels even outside comptime mode.
	bool checkedArith = false; /// True to emit trap-safe checked division, remainder, shift, overflow, and halt helpers even outside comptime mode.
	bool isExportedEntry = false; /// True when emitting a cross-target entry function through `compiler_impl.export_entry` (`T-Bridge`).
	ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId callSite) @nogc nothrow resolveCallSymbol = null; /// Returns the relocation symbol entity for a direct call site.
	ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) @nogc nothrow resolveBridgeHook = null; /// Returns `compiler_impl.bridges.<peer>.call` for a cross-target call site, or `invalidEntity` for ordinary calls (`T-Bridge`).
	ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId callee) @nogc nothrow resolveExternalSymbol = null; /// Returns the relocation symbol entity for a bodyless registered external C prototype, or `invalidEntity`.
	bool function(void* context, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin) @nogc nothrow isStatementHook = null; /// True when `statement` dispatches through a runtime comptime or host-callback hook instead of a machine emitter body.
	ulong function(void* context, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerStatementHook = null; /// Registers a `HostServices`, external callback, or compiler hook call and returns its hook index, or `ulong.max` on failure.
	ulong function(void* context, ecrs.registry.EntityId statement, const(char)[] path, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerOsCall = null; /// Registers a `std.os.*` call and returns its hook index, or `ulong.max` on failure.
	ulong function(void* context, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @nogc nothrow registerAssert = null; /// Registers a `std.diagnostics.assert` call and returns its hook index, or `ulong.max` on failure.
	bool function(void* context, ref const doir.core.components.semantics.Comptime constant, ref doir.core.evaluation.Evaluation evaluation, ref ulong address) @nogc nothrow registerComptimeConstant = null; /// Registers a static pointer or string literal constant and writes its 64-bit address to `address`.
}


// --- lifecycle and target profiles -------------------------------------------

/// Frees all memory owned by `state`, leaving it empty.
///
/// Params:
///   state = Standalone emit state to release.
/// Examples:
/// ---
/// EmitCore state;
/// free(state);
/// assert(state.targets.isNull);
/// ---
void free(ref EmitCore state) {
	foreach (ref item; fp.dynarray.slice(state.targets)) {
		fp.dynarray.free(item.ranges);
		doir.core.regalloc.free(item.profile);
	}
	fp.dynarray.free(state.targets);
	fp.dynarray.free(state.labelSlots);
	state.active = null;
	state.emission = null;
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
/// EmitCore state;
/// scope(exit) free(state);
/// assert(addRegisterRange(state, ecrs.registry.EntityId(5), doir.core.regalloc.RegisterRangeKind.callerSaved, 1, 15));
/// assert(targetProfile(state, ecrs.registry.EntityId(5)) !is null);
/// ---
bool addRegisterRange(ref EmitCore state, ecrs.registry.EntityId target, doir.core.regalloc.RegisterRangeKind kind, uint first, uint last) {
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

/// Marks `target` as using shared positional integer/float argument slots (`compiler.assembler.unified_argument_slots`, e.g. Win64).
///
/// Params:
///   state = Build emit state.
///   target = Backend level root entity.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitCore state;
/// scope(exit) free(state);
/// assert(enableUnifiedArgSlots(state, ecrs.registry.EntityId(5)));
/// assert(targetProfile(state, ecrs.registry.EntityId(5)).unifiedArgSlots);
/// ---
bool enableUnifiedArgSlots(ref EmitCore state, ecrs.registry.EntityId target) {
	foreach (ref item; fp.dynarray.slice(state.targets)) {
		if (item.target != target) continue;
		item.unifiedArgSlots = true;
		item.built = false;
		return true;
	}
	TargetProfile created;
	created.target = target;
	created.unifiedArgSlots = true;
	return fp.dynarray.pushBack(state.targets, created);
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
/// EmitCore state;
/// assert(targetProfile(state, ecrs.registry.invalidEntity) is null);
/// ---
TargetProfile* targetProfile(ref EmitCore state, ecrs.registry.EntityId target) {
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
/// EmitCore state;
/// scope(exit) free(state);
/// assert(addRegisterRange(state, ecrs.registry.EntityId(2), doir.core.regalloc.RegisterRangeKind.callerSaved, 1, 4));
/// doir.core.regalloc.RegisterProfile profile;
/// assert(resolveProfile(state, ecrs.registry.EntityId(2), 0, profile));
/// assert(profile.generalRegs.length == 4);
/// ---
bool resolveProfile(ref EmitCore state, ecrs.registry.EntityId target, size_t targetIndex, ref doir.core.regalloc.RegisterProfile profile) {
	auto entry = targetProfile(state, target);
	if (entry is null) {
		profile = doir.core.regalloc.mizuRegisterProfile(targetIndex);
		return true;
	}
	if (!entry.built) {
		if (!doir.core.regalloc.buildRegisterProfile(fp.dynarray.slice(entry.ranges), entry.profile, targetIndex))
			return false;
		if (entry.unifiedArgSlots) entry.profile.unifiedArgSlots = true;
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
	ulong hash = fp.lifecycle.contentHash(key.routine) ^ (fp.lifecycle.contentHash(key.target) * 31) ^ (key.targetIndex * 131) ^ (key.keyCount * 977);
	foreach (i; 0 .. key.keyCount) {
		hash = hash * 1_099_511_628_211UL ^ fp.lifecycle.contentHash(key.keys[i].parameter);
		hash = hash * 1_099_511_628_211UL ^ cast(ulong) key.keys[i].value.kind;
		hash = hash * 1_099_511_628_211UL ^ fp.lifecycle.contentHash(key.keys[i].value.entity);
		hash = hash * 1_099_511_628_211UL ^ key.keys[i].value.bits;
	}
	return cast(size_t) hash;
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
/// EmitCore state;
/// doir.core.components.semantics.Comptime result;
/// assert(foldAssembler(state, evaluation, ecrs.context.addEntity(store), "indicate_return", null, result) == doir.core.host.HookResult.done);
/// ---
doir.core.host.HookResult foldAssembler(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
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
	if (path == "assembler.frame_size") return numberResult(evaluation, call, active.frameSize, result);
	if (path == "assembler.frame_alignment") return numberResult(evaluation, call, active.frameAlignment, result);
	if (path == "assembler.callee_saved_count") return numberResult(evaluation, call, active.calleeSavedCount, result);
	if (path == "assembler.callee_saved_at") return foldCalleeSavedAt(*active, evaluation, call, given, result);
	if (path == "assembler.stack_offset") return foldStackOffset(*active, evaluation, call, result);
	if (path == "argument_count" || path == "argument") return foldCallArguments(*active, evaluation, call, path, given, result);
	doir.core.evaluation.pending(evaluation, call, "this assembler builtin is handled during lowering rather than machine body emission");
	return doir.core.host.HookResult.pending;
}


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
/// EmitCore state;
/// immutable empty = ecrs.context.addEntity(store);
/// assert(runZeroArgBody(state, evaluation, empty, empty, empty) == doir.core.lowering.Lowered.failed);
/// ---
doir.core.lowering.Lowered runZeroArgBody(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, ecrs.registry.EntityId target) {
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, bodyEntity))
		return doir.core.lowering.Lowered.failed;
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

/// Invokes a target's optional `compiler_impl.apply_relocation(section, offset, kind, target_addr, place_addr, addend) -> bit` hook on a live section buffer (`O-Fixup`).
/// Returns `unresolved` when the target defines no `apply_relocation` hook or the hook returns `0`.
///
/// Params:
///   state = Standalone emit state.
///   evaluation = Active evaluation holding `target`.
///   emission = Target emission receiving the temporary `PatchOverlay`.
///   target = Host target backend root entity.
///   site = Relocation call site entity for diagnostics.
///   sectionHandle = Section handle in `emission.sections`.
///   offset = Byte offset inside `sectionBytes` to patch.
///   kind = Target-defined relocation kind (`>= 64`).
///   targetAddr = Resolved virtual or runtime target address.
///   placeAddr = Virtual or runtime address of the patch site.
///   addend = Signed relocation addend.
///   sectionBytes = Writable section byte buffer exposed to `compiler.patch` and `compiler.sections.byte_at`.
///   sectionSize = Byte length of `sectionBytes`.
///
/// Returns: `resolved`, `unresolved`, or `failed`.
/// Examples:
/// ---
/// static import doir.core.emission;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitCore state;
/// doir.core.emission.Emission emission;
/// immutable root = ecrs.context.addEntity(store);
/// assert(applyTargetRelocation(state, evaluation, emission, root, root, 0, 0, 64, 0, 0, 0, null, 0) == doir.core.emission.TargetRelocationOutcome.unresolved);
/// ---
doir.core.emission.TargetRelocationOutcome applyTargetRelocation(
	ref EmitCore state,
	ref doir.core.evaluation.Evaluation evaluation,
	ref doir.core.emission.Emission emission,
	ecrs.registry.EntityId target,
	ecrs.registry.EntityId site,
	size_t sectionHandle,
	ulong offset,
	ulong kind,
	ulong targetAddr,
	ulong placeAddr,
	long addend,
	ubyte* sectionBytes,
	size_t sectionSize,
) @trusted {
	immutable hook = findTargetHook(evaluation, target, "apply_relocation");
	if (hook == ecrs.registry.invalidEntity) return doir.core.emission.TargetRelocationOutcome.unresolved;
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, hook))
		return doir.core.emission.TargetRelocationOutcome.failed;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, hook)) {
		cast(void) failEmit(evaluation, site, "O-Fixup: `compiler_impl.apply_relocation` must be a function with a body", "give `compiler_impl.apply_relocation` a body returning `compiler.bit`");
		return doir.core.emission.TargetRelocationOutcome.failed;
	}
	doir.core.emission.PatchOverlay savedOverlay;
	savedOverlay = emission.patchOverlay;
	immutable savedBuiltinHook = evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = evaluation.builtinContext;
	StandaloneFoldContext foldContext;
	foldContext = StandaloneFoldContext(&state, &emission);
	emission.patchOverlay = doir.core.emission.PatchOverlay(sectionHandle, sectionBytes, sectionSize, true);
	if (evaluation.builtinHook is null) {
		evaluation.builtinHook = &standaloneFoldBuiltin;
		evaluation.builtinContext = &foldContext;
	}
	scope(exit) {
		emission.patchOverlay = savedOverlay;
		evaluation.builtinHook = savedBuiltinHook;
		evaluation.builtinContext = savedBuiltinContext;
	}
	doir.core.components.semantics.Comptime[6] passed = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], offset, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], kind, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], targetAddr, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], placeAddr, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) addend, doir.core.components.semantics.ComptimeKind.integer),
	];
	BodyRunner runner;
	runner.state = &state;
	runner.evaluation = &evaluation;
	runner.target = target;
	scope(exit) fp.dynarray.free(runner.bindings);
	doir.core.components.semantics.Comptime returned;
	immutable ran = executeBody(runner, site, hook, passed[], ecrs.registry.invalidEntity, 0, returned);
	if (ran != doir.core.lowering.Lowered.done)
		return doir.core.emission.TargetRelocationOutcome.failed;
	immutable resolved = returned.kind == doir.core.components.semantics.ComptimeKind.integer && returned.bits != 0;
	return resolved ? doir.core.emission.TargetRelocationOutcome.resolved : doir.core.emission.TargetRelocationOutcome.unresolved;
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
/// static import doir.core.emission;
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import doir.core.regalloc;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitCore state;
/// doir.core.emission.Emission emission;
/// doir.core.lowering.LoweredFunction lowered;
/// doir.core.regalloc.AllocationResult allocation;
/// doir.core.regalloc.RegisterProfile profile;
/// doir.core.emission.Contribution contribution;
/// scope(exit) doir.core.emission.free(contribution);
/// immutable empty = ecrs.context.addEntity(store);
/// assert(emitStandaloneFunction(state, evaluation, emission, empty, empty, empty, lowered, allocation, profile, contribution) == doir.core.lowering.Lowered.failed);
/// ---
doir.core.lowering.Lowered emitStandaloneFunction(
	ref EmitCore state,
	ref doir.core.evaluation.Evaluation evaluation,
	ref doir.core.emission.Emission emission,
	ecrs.registry.EntityId target,
	ecrs.registry.EntityId routine,
	ecrs.registry.EntityId symbolEntity,
	ref const doir.core.lowering.LoweredFunction lowered,
	ref const doir.core.regalloc.AllocationResult allocation,
	ref const doir.core.regalloc.RegisterProfile profile,
	ref doir.core.emission.Contribution contribution,
	StandaloneHooks* hooks = null,
) {
	doir.core.emission.free(contribution);
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (rootBlock is null)
		return failEmit(evaluation, routine, "L-Lower: standalone emission requires a lowered function block", "lower the function before emitting it");
	const statements = fp.dynarray.slice(rootBlock.related);
	ActiveFunction active;
	scope(exit) fp.dynarray.free(active.localLabels);
	active.state = &state;
	active.store = evaluation.store;
	active.key.routine = routine;
	active.key.target = target;
	active.key.targetIndex = profile.targetIndex;
	active.lowered = &lowered;
	active.allocation = &allocation;
	active.profile = profile;
	active.funcSlot = 1;
	active.symbolEntity = symbolEntity;
	active.standalone = hooks;
	active.standaloneEntry = hooks !is null;
	resolveFrameLayout(active, evaluation);
	if (!collectLocalLabels(active, evaluation, statements)) return refuseEmit(evaluation);

	StandaloneFoldContext foldContext;
	foldContext = StandaloneFoldContext(&state, &emission);
	auto saved = pushStandaloneScope(state, evaluation, emission, active, contribution, foldContext);
	scope(exit) popStandaloneScope(state, evaluation, emission, saved);
	doir.core.lowering.Lowered emitted = emitFunctionBody(active, evaluation, statements);
	if (emitted == doir.core.lowering.Lowered.done && !resolveLocalLabelRelocations(active, evaluation, contribution))
		emitted = doir.core.lowering.Lowered.failed;
	if (emitted == doir.core.lowering.Lowered.done && !doir.core.emission.finishContribution(evaluation, emission, contribution))
		emitted = doir.core.lowering.Lowered.failed;
	return emitted;
}

private struct StandaloneScope {
	doir.core.emission.Emission* stateEmission = null;
	ActiveFunction* active = null;
	doir.core.emission.Contribution* contribution = null;
	doir.core.host.Hook builtinHook = null;
	void* builtinContext = null;
	doir.core.host.Hook comptimeHook = null;
	void* comptimeContext = null;
	doir.core.evaluation.CreateHook createHook = null;
	doir.core.evaluation.WriteLog* writes = null;
	ecrs.registry.EntityId pendingAt = ecrs.registry.invalidEntity;
	string pendingReason;
	size_t savedLevelCount = 0;
	size_t savedBelowCount = 0;
	ulong[doir.core.evaluation.maxTowerLevels] savedBelow;
	bool pushedTargetLevel = false;
	doir.core.profile.Profile savedProfile = doir.core.profile.Profile.core;
}

private void pushStandaloneBelow(ref doir.core.evaluation.Evaluation evaluation, ref StandaloneScope saved) {
	immutable belowCount = fp.dynarray.size(evaluation.below);
	if (belowCount == 0 || saved.savedLevelCount >= doir.core.evaluation.maxTowerLevels) return;
	saved.savedBelowCount = belowCount < saved.savedBelow.length ? belowCount : saved.savedBelow.length;
	foreach (i; 0 .. saved.savedBelowCount) saved.savedBelow[i] = evaluation.below[i];
	immutable newCount = saved.savedLevelCount + 1;
	if (fp.dynarray.resize(evaluation.below, newCount) is null) {
		saved.savedBelowCount = 0;
		return;
	}
	immutable oldBuiltinIdx = saved.savedLevelCount - 1;
	immutable oldBuiltinBit = 1UL << oldBuiltinIdx;
	immutable newBuiltinBit = 1UL << saved.savedLevelCount;
	foreach (i; 0 .. oldBuiltinIdx) {
		ulong mask = i < belowCount ? saved.savedBelow[i] : ~((2UL << i) - 1);
		if ((mask & oldBuiltinBit) != 0) mask = (mask & ~oldBuiltinBit) | newBuiltinBit;
		evaluation.below[i] = mask;
	}
	evaluation.below[oldBuiltinIdx] = newBuiltinBit;
	evaluation.below[saved.savedLevelCount] = 0;
}

private void popStandaloneBelow(ref doir.core.evaluation.Evaluation evaluation, ref const StandaloneScope saved) {
	if (saved.savedBelowCount == 0) return;
	cast(void) fp.dynarray.resize(evaluation.below, saved.savedBelowCount);
	foreach (i; 0 .. saved.savedBelowCount) evaluation.below[i] = saved.savedBelow[i];
}

private StandaloneScope pushStandaloneScope(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Emission emission, ref ActiveFunction active, ref doir.core.emission.Contribution outContribution, ref StandaloneFoldContext foldContext) {
	StandaloneScope saved;
	saved.stateEmission = state.emission;
	saved.active = state.active;
	saved.contribution = emission.activeContribution;
	saved.builtinHook = evaluation.builtinHook;
	saved.builtinContext = evaluation.builtinContext;
	saved.comptimeHook = evaluation.comptimeHook;
	saved.comptimeContext = evaluation.comptimeContext;
	saved.createHook = evaluation.demand.createEntity;
	saved.writes = evaluation.writes;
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
			pushStandaloneBelow(evaluation, saved);
		}
	}
	state.emission = &emission;
	state.active = &active;
	emission.activeContribution = &outContribution;
	evaluation.builtinHook = &standaloneFoldBuiltin;
	evaluation.builtinContext = &foldContext;
	evaluation.comptimeHook = null;
	evaluation.comptimeContext = null;
	evaluation.demand.createEntity = null;
	evaluation.writes = null;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.profile = doir.core.profile.Profile.full;
	return saved;
}

private void popStandaloneScope(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Emission emission, ref StandaloneScope saved) {
	if (saved.pushedTargetLevel) {
		popStandaloneBelow(evaluation, saved);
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
	evaluation.demand.createEntity = saved.createHook;
	evaluation.writes = saved.writes;
	evaluation.pendingAt = saved.pendingAt;
	evaluation.pendingReason = saved.pendingReason;
	evaluation.profile = saved.savedProfile;
}

private struct StandaloneFoldContext {
	EmitCore* state = null;
	doir.core.emission.Emission* emission = null;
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
	return doir.core.emission.foldWith(*evaluation, *context.emission, call, prototype, given, result);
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
	doir.core.regalloc.RegisterClass regClass = doir.core.regalloc.RegisterClass.general;
}

private struct ArgSlotCounters {
	size_t generalIndex = 0;
	size_t floatIndex = 0;
	size_t vectorIndex = 0;
	size_t unifiedIndex = 0;
}

private struct ActiveFunction {
	EmitCore* state = null;
	const(ecrs.context.Context)* store = null;
	FunctionKey key;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	const(doir.core.regalloc.AllocationResult)* allocation = null;
	doir.core.regalloc.RegisterProfile profile;
	uint funcSlot = 0;
	ecrs.registry.EntityId symbolEntity = ecrs.registry.invalidEntity;
	ulong frameSize = 0;
	ulong frameAlignment = 16;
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
	uint usedVectorScratch = 0;
	uint resultReg = 0;
	uint resultSpillOffset = 0;
	doir.core.regalloc.RegisterClass resultClass = doir.core.regalloc.RegisterClass.general;
	bool hasResultReg = false;
	bool resultSpill = false;
	bool inCallMarshal = false;
	StandaloneHooks* standalone = null;
	bool standaloneEntry = false;
}

private struct MachineBinding {
	ecrs.registry.EntityId source = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
}

private struct BodyRunner {
	EmitCore* state = null;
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

/// Emits one lowered and register-allocated function key into `contribution` using `state`'s slot table and target profile (used by `doir.emit.EmitFunction`).
///
/// Params:
///   state = Standalone emit core holding target profiles and label slots.
///   evaluation = Active evaluation holding `key.target` and the lowered IR.
///   emission = Target emission receiving contribution buffers and relocations.
///   key = Function specialization key to emit.
///   lowered = Detached lowered IR for `key`.
///   allocation = Register and frame allocation for `lowered`.
///   contribution = Output contribution populated on `Lowered.done`.
///   hooks = Optional standalone/bridge hooks (`isExportedEntry`, `resolveBridgeHook`, etc.), or null.
///
/// Returns: Emission outcome (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.emission;
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import doir.core.regalloc;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitCore state;
/// doir.core.emission.Emission emission;
/// FunctionKey key;
/// doir.core.lowering.LoweredFunction lowered;
/// doir.core.regalloc.AllocationResult allocation;
/// doir.core.emission.Contribution contribution;
/// scope(exit) doir.core.emission.free(contribution);
/// assert(emitBoundFunction(state, evaluation, emission, key, lowered, allocation, contribution) == doir.core.lowering.Lowered.failed);
/// ---
doir.core.lowering.Lowered emitBoundFunction(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Emission emission, FunctionKey key, ref const doir.core.lowering.LoweredFunction lowered, ref const doir.core.regalloc.AllocationResult allocation, ref doir.core.emission.Contribution contribution, StandaloneHooks* hooks = null) {
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (rootBlock is null)
		return failEmit(evaluation, key.routine, "L-Lower: bound emission requires a lowered function block", "lower the function before emitting it");
	const statements = fp.dynarray.slice(rootBlock.related);
	if (key.routine == evaluation.program && statements.length == 0)
		return doir.core.lowering.Lowered.done;
	ActiveFunction active;
	scope(exit) fp.dynarray.free(active.localLabels);
	active.state = &state;
	active.store = evaluation.store;
	active.key = key;
	active.lowered = &lowered;
	active.allocation = &allocation;
	active.standalone = hooks;
	if (!resolveProfile(state, key.target, key.targetIndex, active.profile)) {
		evaluation.refused = true;
		return doir.core.lowering.Lowered.failed;
	}
	const slot = ensureSlot(state, evaluation, key);
	if (slot is null) {
		evaluation.refused = true;
		return doir.core.lowering.Lowered.failed;
	}
	active.funcSlot = slot.slot;
	active.symbolEntity = slot.symbol;
	resolveFrameLayout(active, evaluation);
	if (!collectLocalLabels(active, evaluation, statements)) return refuseEmit(evaluation);

	doir.core.emission.Contribution* savedContribution = null;
	savedContribution = emission.activeContribution;
	ActiveFunction* savedActive = null;
	savedActive = state.active;
	doir.core.emission.Emission* savedStateEmission = null;
	savedStateEmission = state.emission;
	emission.activeContribution = &contribution;
	state.active = &active;
	state.emission = &emission;
	scope(exit) {
		emission.activeContribution = savedContribution;
		state.active = savedActive;
		state.emission = savedStateEmission;
	}
	auto emitted = emitFunctionBody(active, evaluation, statements);
	if (emitted == doir.core.lowering.Lowered.done && !resolveLocalLabelRelocations(active, evaluation, contribution))
		emitted = doir.core.lowering.Lowered.failed;
	if (emitted == doir.core.lowering.Lowered.done)
		cast(void) doir.core.emission.finishContribution(evaluation, emission, contribution);
	return emitted;
}


// --- function emission pipeline ----------------------------------------------

private doir.core.lowering.Lowered emitFunctionPrologue(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	immutable exportedEntry = active.standalone !is null && active.standalone.isExportedEntry;
	ecrs.registry.EntityId prologue = ecrs.registry.invalidEntity;
	if (exportedEntry) {
		prologue = findTargetHook(evaluation, active.key.target, "export_entry");
	} else {
		if (active.frameAlignment > 8)
			prologue = findTargetHook(evaluation, active.key.target, "prologue_aligned");
		if (prologue == ecrs.registry.invalidEntity)
			prologue = findTargetHook(evaluation, active.key.target, "prologue");
	}
	if (prologue == ecrs.registry.invalidEntity)
		return failEmit(evaluation, active.key.routine,
			exportedEntry ? "T-Bridge: target has no `compiler_impl.export_entry`, so this cross-target entry cannot be emitted" : "T-Sig: the host target has no `compiler_impl.prologue`, so this function cannot be emitted",
			exportedEntry ? "give the target backend a `compiler_impl.export_entry` body" : "give the machine a `compiler_impl.prologue` body");
	doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
	active.currentStatement = active.key.routine;
	return runHook(active, evaluation, active.key.routine, prologue, frameArg[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitFunctionBody(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements) {
	immutable isStandalone = active.standaloneEntry;
	immutable isProgram = active.key.routine == evaluation.program;
	immutable needsPrologue = isStandalone || !isProgram || active.frameSize > 0
		|| active.calleeSavedCount > 0 || fp.dynarray.size(active.lowered.callees) > 0
		|| hasReturnStatement(evaluation, statements);
	if (!isProgram) {
		immutable labelHook = findTargetStd(evaluation, active.key.target, "place_label");
		if (labelHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `std.place_label`, so this function cannot be emitted", "give the machine a `std.place_label` body");
		active.currentStatement = active.key.routine;
		active.currentLabelNumber = cast(ulong) active.funcSlot << 16;
		immutable placed = runHook(active, evaluation, active.key.routine, labelHook, null, ecrs.registry.invalidEntity);
		if (placed != doir.core.lowering.Lowered.done) return placed;
	}
	if (needsPrologue) {
		immutable pro = emitFunctionPrologue(active, evaluation);
		if (pro != doir.core.lowering.Lowered.done) return pro;
	}
	if (!isProgram && active.allocation.hasVaRegSave) {
		immutable savedVa = emitVariadicPrologueSave(active, evaluation);
		if (savedVa != doir.core.lowering.Lowered.done) return savedVa;
	}
	if (!isProgram) {
		immutable moved = emitIncomingParameters(active, evaluation);
		if (moved != doir.core.lowering.Lowered.done) return moved;
	}
	immutable isComptime = active.standalone !is null && active.standalone.comptimeMode;
	immutable pollDeadline = active.standalone !is null && (active.standalone.comptimeMode || active.standalone.pollDeadline);
	if (isComptime && active.standalone.hasComptimeMemory) {
		immutable entered = emitComptimeHelper(active, evaluation, active.key.routine, "enter_frame");
		if (entered != doir.core.lowering.Lowered.done) return entered;
	}
	if (pollDeadline) {
		immutable polled = emitComptimeHelper(active, evaluation, active.key.routine, "poll");
		if (polled != doir.core.lowering.Lowered.done) return polled;
	}
	auto emission = active.state.emission;
	auto contribution = emission !is null ? emission.activeContribution : null;
	immutable codeSec = (emission !is null && contribution !is null)
		? findTargetCodeSection(evaluation, *emission, active.key.target) : fp.pointer.notFound;
	bool endedWithReturn;
	endedWithReturn = false;
	immutable bodyOutcome = emitFunctionStatements(active, evaluation, statements, contribution, codeSec, endedWithReturn);
	if (bodyOutcome != doir.core.lowering.Lowered.done) return bodyOutcome;
	if ((isStandalone || !isProgram) && !endedWithReturn) {
		immutable epi = emitFunctionEpilogue(active, evaluation, isComptime);
		if (epi != doir.core.lowering.Lowered.done) return epi;
	}
	if (codeSec != fp.pointer.notFound && !recordFunctionSpan(*contribution, active, codeSec))
		return refuseEmit(evaluation);
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitFunctionEpilogue(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, bool isComptime) {
	if (isComptime && active.standalone.hasComptimeMemory) {
		immutable exited = emitComptimeHelper(active, evaluation, active.key.routine, "exit_frame");
		if (exited != doir.core.lowering.Lowered.done) return exited;
	}
	immutable epilogue = findTargetHook(evaluation, active.key.target, "epilogue");
	if (epilogue == ecrs.registry.invalidEntity)
		return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `compiler_impl.epilogue`, so this function cannot return", "give the machine a `compiler_impl.epilogue` body");
	doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
	return runHook(active, evaluation, active.key.routine, epilogue, frameArg[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitFunctionStatements(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements, doir.core.emission.Contribution* contribution, size_t codeSec, ref bool endedWithReturn) {
	foreach (statement; statements) {
		immutable beforeOff = codeSec != fp.pointer.notFound ? contributionSectionSize(*contribution, codeSec) : 0UL;
		immutable emitted = emitStatement(active, evaluation, statement, endedWithReturn);
		if (emitted != doir.core.lowering.Lowered.done) return emitted;
		if (codeSec != fp.pointer.notFound && !recordStatementSpan(*contribution, evaluation, statement, codeSec, beforeOff))
			return refuseEmit(evaluation);
	}
	return doir.core.lowering.Lowered.done;
}

private bool recordStatementSpan(ref doir.core.emission.Contribution contribution, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, size_t codeSec, ulong beforeOff) {
	immutable afterOff = contributionSectionSize(contribution, codeSec);
	if (afterOff <= beforeOff) return true;
	if (!doir.core.emission.recordSpan(contribution, statement, codeSec, beforeOff, afterOff)) return false;
	const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*evaluation.store, statement);
	if (prov !is null && prov.source != ecrs.registry.invalidEntity && prov.source != statement)
		return doir.core.emission.recordSpan(contribution, prov.source, codeSec, beforeOff, afterOff);
	return true;
}

private bool recordFunctionSpan(ref doir.core.emission.Contribution contribution, ref const ActiveFunction active, size_t codeSec) {
	immutable totalOff = contributionSectionSize(contribution, codeSec);
	if (totalOff == 0) return true;
	if (!doir.core.emission.recordSpan(contribution, active.symbolEntity, codeSec, 0, totalOff)) return false;
	if (active.key.routine != active.symbolEntity)
		return doir.core.emission.recordSpan(contribution, active.key.routine, codeSec, 0, totalOff);
	return true;
}

private struct StackParam {
	ecrs.registry.EntityId type;
	doir.core.components.lowering.PhysicalReg target;
	size_t stackIndex;
	doir.core.regalloc.RegisterClass regClass;
}

private struct StackAggParam {
	uint frameOffset;
	size_t stackIndex;
	uint byteSize;
}

private doir.core.lowering.Lowered emitIncomingParameters(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	const parameters = fp.dynarray.slice(active.lowered.parameters);
	if (parameters.length == 0 && !active.allocation.hasSret) return doir.core.lowering.Lowered.done;
	CopyMove[maxMachineArguments] moves;
	size_t moveCount = 0;
	ArgSlotCounters counters;
	StackParam[maxMachineArguments] stackParams;
	size_t stackParamCount = 0;
	StackAggParam[maxMachineArguments] stackAggs;
	size_t stackAggCount = 0;
	size_t stackArgIndex = 0;
	immutable sysv64 = doir.core.regalloc.isSysV64Profile(active.profile);
	if (sysv64 && active.allocation.hasSret) {
		immutable saved = emitSysVFourWordHook(active, evaluation, active.key.routine, "store_frame_eightbyte", active.profile.generalArgRegs[0], active.allocation.sretSlotOffset, 0, 8);
		if (saved != doir.core.lowering.Lowered.done) return saved;
		counters.generalIndex = 1;
	}
	foreach (parameter; parameters) {
		const phys = findAssignment(active, parameter);
		immutable type = entityType(evaluation, parameter);
		if (sysv64 && doir.core.regalloc.isFrameBackedValueType(evaluation, type)) {
			immutable plan = doir.core.regalloc.classifySysV(evaluation, type);
			if (plan.byteSize == 0) continue;
			immutable placed = placeIncomingSysVAggregate(active, evaluation, plan, phys, counters, stackArgIndex, stackAggs, stackAggCount);
			if (placed != doir.core.lowering.Lowered.done) return placed;
			continue;
		}
		immutable regClass = doir.core.regalloc.registerClassOf(evaluation, type);
		uint argReg;
		argReg = 0;
		if (!nextArgumentReg(active.profile, regClass, counters, argReg)) {
			if (regClass == doir.core.regalloc.RegisterClass.vector && active.profile.vectorArgRegs.length != 0)
				stackArgIndex = cast(size_t) fp.algorithms.alignUp(stackArgIndex, 2);
			if (phys !is null && stackParamCount < stackParams.length)
				stackParams[stackParamCount++] = StackParam(type, *phys, stackArgIndex, regClass);
			stackArgIndex += (regClass == doir.core.regalloc.RegisterClass.vector && active.profile.vectorArgRegs.length != 0) ? 2 : 1;
			continue;
		}
		if (phys is null) continue;
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable stored = emitSpillOp(active, evaluation, active.key.routine, "store_spill", type, argReg, phys.value);
			if (stored != doir.core.lowering.Lowered.done) return stored;
		} else if (phys.value != argReg && moveCount < moves.length) {
			moves[moveCount++] = CopyMove(phys.value, argReg, type, regClass);
		}
	}
	immutable copied = emitParallelCopies(active, evaluation, active.key.routine, moves[0 .. moveCount]);
	if (copied != doir.core.lowering.Lowered.done) return copied;
	return loadIncomingStackParameters(active, evaluation, stackParams[0 .. stackParamCount], stackAggs[0 .. stackAggCount]);
}

private doir.core.lowering.Lowered loadIncomingStackParameters(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(StackParam)[] stackParams, const(StackAggParam)[] stackAggs) {
	foreach (ref item; stackParams) {
		immutable reg = item.target.kind == doir.core.components.lowering.PhysicalReg.Kind.register
			? item.target.value : scratchReg(active.profile, item.regClass, 0);
		immutable loaded = emitSpillOp(active, evaluation, active.key.routine, "load_stack_argument", item.type, reg, cast(uint) item.stackIndex);
		if (loaded != doir.core.lowering.Lowered.done) return loaded;
		if (item.target.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable stored = emitSpillOp(active, evaluation, active.key.routine, "store_spill", item.type, reg, item.target.value);
			if (stored != doir.core.lowering.Lowered.done) return stored;
		}
	}
	foreach (ref agg; stackAggs) {
		immutable copiedAgg = emitSysVThreeWordHook(active, evaluation, active.key.routine, "copy_stack_arg_to_frame", agg.frameOffset, agg.stackIndex, agg.byteSize);
		if (copiedAgg != doir.core.lowering.Lowered.done) return copiedAgg;
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref bool endedWithReturn) {
	endedWithReturn = false;
	resetStatementState(active, statement);
	auto store = evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, statement).callee);
	char[256] pathBuf;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	const builtin = doir.core.profile.builtinPath(evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register")
		return doir.core.lowering.Lowered.done;
	if (path == "place_label") {
		immutable labelHook = findTargetStd(evaluation, active.key.target, "place_label");
		if (labelHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `std.place_label`", "give the machine a `std.place_label` body");
		recordLocalLabelOffset(active, evaluation, statement);
		active.currentLabelNumber = localLabelNumber(active, statement);
		immutable placed = runHook(active, evaluation, statement, labelHook, null, ecrs.registry.invalidEntity);
		if (placed != doir.core.lowering.Lowered.done) return placed;
		if (active.standalone !is null && (active.standalone.comptimeMode || active.standalone.pollDeadline))
			return emitComptimeHelper(active, evaluation, statement, "poll");
		return doir.core.lowering.Lowered.done;
	}
	const inputsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputsComp is null ? null : fp.dynarray.slice(inputsComp.related);
	if (path == "return" || builtin == "return") {
		endedWithReturn = true;
		return emitReturnStatement(active, evaluation, statement, operands);
	}
	if (active.standalone !is null) {
		immutable hooked = tryEmitComptimeHookStatement(active, evaluation, statement, path, builtin, operands);
		if (hooked != ComptimeHookDispatch.notHandled)
			return hooked == ComptimeHookDispatch.done ? doir.core.lowering.Lowered.done : doir.core.lowering.Lowered.failed;
	}
	if (doir.core.lowering.isIndirectCall(*active.lowered, statement))
		return emitIndirectCallStatement(active, evaluation, statement, callee, operands, endedWithReturn);
	if (const calleeRef = findCalleeReference(*active.lowered, statement))
		return emitDirectCallStatement(active, evaluation, statement, *calleeRef, operands, endedWithReturn);
	if (active.standalone !is null && active.standalone.resolveExternalSymbol !is null && path.length == 0 && !doir.core.evaluation.hasBody(*store, callee)) {
		immutable extSym = active.standalone.resolveExternalSymbol(active.standalone.context, callee);
		if (extSym != ecrs.registry.invalidEntity)
			return emitCallToResolvedSymbol(active, evaluation, statement, extSym, 0, operands, ecrs.registry.invalidEntity, endedWithReturn);
	}
	return emitPrimitiveStatement(active, evaluation, statement, callee, path, operands);
}

private doir.core.lowering.Lowered emitReturnStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory) {
		immutable exited = emitComptimeHelper(active, evaluation, statement, "exit_frame");
		if (exited != doir.core.lowering.Lowered.done) return exited;
	}
	if (operands.length == 0) {
		immutable epilogue = findTargetHook(evaluation, active.key.target, "epilogue");
		if (epilogue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.epilogue`", "give the machine an `epilogue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		return runHook(active, evaluation, statement, epilogue, frameArg[], ecrs.registry.invalidEntity);
	}
	if (doir.core.regalloc.isSysV64Profile(active.profile) && doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, operands[0])))
		return emitSysVAggregateReturn(active, evaluation, statement, operands[0]);
	immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operands[0]);
	if (reloaded != doir.core.lowering.Lowered.done) return reloaded;
	immutable hook = findTargetHook(evaluation, active.key.target, "emit_return");
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.emit_return`", "give the machine an `emit_return` body");
	doir.core.components.semantics.Comptime[2] returnArguments = [
		doir.core.components.semantics.Comptime([operands[0]], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, statement, hook, returnArguments[], ecrs.registry.invalidEntity);
}

private bool isTailStatement(ref const ecrs.context.Context store, ecrs.registry.EntityId statement) {
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, statement);
	return flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0;
}

private bool needsCallPreCopy(ref const ActiveFunction active) {
	if (active.profile.unifiedArgSlots && sameRegisterBank(active.profile.generalArgRegs, active.profile.floatArgRegs))
		return true;
	return !active.profile.unifiedArgSlots && active.profile.generalArgRegs.length >= 8;
}

private bool canSiblingTailCall(ref const ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] operands, ecrs.registry.EntityId bridgeHook) {
	if (bridgeHook != ecrs.registry.invalidEntity || active.allocation.hasSret) return false;
	if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory)
		return false;
	if (active.currentStatement != ecrs.registry.invalidEntity && doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, active.currentStatement)))
		return false;
	if (active.currentStatement != ecrs.registry.invalidEntity && doir.core.regalloc.variadicCallInfoOf(evaluation, *active.lowered, active.currentStatement).isVariadic)
		return false;
	foreach (operand; operands)
		if (doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, operand)))
			return false;
	if (active.profile.generalArgRegs.length == 0) return operands.length == 0;
	if (active.profile.unifiedArgSlots) return operands.length <= active.profile.generalArgRegs.length;
	size_t generalCount = 0, floatCount = 0, vectorCount = 0;
	foreach (operand; operands) {
		immutable regClass = doir.core.regalloc.registerClassOf(evaluation, entityType(evaluation, operand));
		if (regClass == doir.core.regalloc.RegisterClass.vector) {
			if (active.profile.vectorSharesFloatBank) ++floatCount;
			else ++vectorCount;
		} else if (regClass == doir.core.regalloc.RegisterClass.floating && active.profile.floatArgRegs.length > 0) {
			++floatCount;
		} else {
			++generalCount;
		}
	}
	if (generalCount > active.profile.generalArgRegs.length) return false;
	if (floatCount > active.profile.floatArgRegs.length) return false;
	if (!active.profile.vectorSharesFloatBank && vectorCount > active.profile.vectorArgRegs.length) return false;
	return true;
}

private doir.core.lowering.Lowered emitTailReturnFallback(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	active.usedVectorScratch = 0;
	immutable retType = entityType(evaluation, statement);
	immutable voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	if (retType == ecrs.registry.invalidEntity || retType == voidType)
		return emitReturnStatement(active, evaluation, statement, null);
	ecrs.registry.EntityId[1] retOps = [statement];
	return emitReturnStatement(active, evaluation, statement, retOps[]);
}

private doir.core.lowering.Lowered emitCallToResolvedSymbol(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetSym, ulong targetLabel, const(ecrs.registry.EntityId)[] operands, ecrs.registry.EntityId bridgeHook, ref bool endedWithReturn) {
	immutable isTail = isTailStatement(*evaluation.store, statement);
	if (isTail) {
		endedWithReturn = true;
		immutable tailHook = findTargetHook(evaluation, active.key.target, "tail_call");
		if (tailHook != ecrs.registry.invalidEntity && canSiblingTailCall(active, evaluation, operands, bridgeHook)) {
			if (needsCallPreCopy(active)) {
				immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, operands);
				if (copied != doir.core.lowering.Lowered.done) return copied;
			}
			active.currentCall = statement;
			active.calleeTarget = targetSym;
			active.calleeLabelNumber = targetLabel;
			active.inCallMarshal = true;
			scope(exit) active.inCallMarshal = false;
			doir.core.components.semantics.Comptime[2] tailArgs = [
				doir.core.components.semantics.Comptime([targetSym], 0, doir.core.components.semantics.ComptimeKind.entity),
				doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
			];
			return runHook(active, evaluation, statement, tailHook, tailArgs[], entityType(evaluation, statement));
		}
	}
	immutable callHook = bridgeHook != ecrs.registry.invalidEntity ? bridgeHook : findTargetHook(evaluation, active.key.target, "call");
	if (callHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.call`", "give the machine a `compiler_impl.call` body");
	if (bridgeHook == ecrs.registry.invalidEntity && needsSysVCallPlan(active, evaluation, statement, operands)) {
		immutable ranAgg = emitSysVAggregateCall(active, evaluation, statement, SysVCallMode.direct, targetSym, 0, operands);
		if (ranAgg != doir.core.lowering.Lowered.done || !isTail) return ranAgg;
		return emitTailReturnFallback(active, evaluation, statement);
	}
	if (bridgeHook == ecrs.registry.invalidEntity && needsMizuVariadicCall(active, evaluation, statement)) {
		immutable ranVar = emitMizuVariadicCall(active, evaluation, statement, SysVCallMode.direct, targetSym, targetLabel, 0, operands);
		if (ranVar != doir.core.lowering.Lowered.done || !isTail) return ranVar;
		return emitTailReturnFallback(active, evaluation, statement);
	}
	if (needsCallPreCopy(active)) {
		immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, operands);
		if (copied != doir.core.lowering.Lowered.done) return copied;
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
	if (ran != doir.core.lowering.Lowered.done) return ran;
	immutable finalized = finalizeStatementDestination(active, evaluation, statement);
	if (finalized != doir.core.lowering.Lowered.done || !isTail) return finalized;
	return emitTailReturnFallback(active, evaluation, statement);
}

private doir.core.lowering.Lowered loadIndirectTargetRegister(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetEntity, ref uint resolvedReg) {
	immutable safeIdx = active.profile.generalScratchRegs.length > 1 ? 1 : 0;
	immutable safeScratch = scratchReg(active.profile, doir.core.regalloc.RegisterClass.general, safeIdx);
	const phys = findAssignment(active, targetEntity);
	if (phys is null)
		return failEmit(evaluation, statement, "FP-Call: indirect call target has no physical register or spill slot", "ensure the function pointer operand is a runtime value");
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
		immutable loaded = emitSpillOp(active, evaluation, statement, "load_spill", entityType(evaluation, targetEntity), safeScratch, phys.value);
		if (loaded != doir.core.lowering.Lowered.done) return loaded;
		resolvedReg = safeScratch;
		return doir.core.lowering.Lowered.done;
	}
	resolvedReg = phys.value;
	if (needsCallPreCopy(active) && isArgReg(active.profile, resolvedReg)) {
		immutable copyHook = findTargetStd(evaluation, active.key.target, "copy");
		if (copyHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `std.copy`", "give the machine a `std.copy` body");
		immutable moved = emitRegCopy(active, evaluation, statement, copyHook, entityType(evaluation, targetEntity), safeScratch, resolvedReg);
		if (moved != doir.core.lowering.Lowered.done) return moved;
		resolvedReg = safeScratch;
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitIndirectCallStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetEntity, const(ecrs.registry.EntityId)[] operands, ref bool endedWithReturn) {
	uint targetReg = 0;
	immutable resolved = loadIndirectTargetRegister(active, evaluation, statement, targetEntity, targetReg);
	if (resolved != doir.core.lowering.Lowered.done) return resolved;
	immutable isTail = isTailStatement(*evaluation.store, statement);
	if (isTail) {
		endedWithReturn = true;
		immutable tailHook = findTargetHook(evaluation, active.key.target, "tail_call_indirect");
		if (tailHook != ecrs.registry.invalidEntity && canSiblingTailCall(active, evaluation, operands, ecrs.registry.invalidEntity)) {
			if (needsCallPreCopy(active)) {
				immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, operands);
				if (copied != doir.core.lowering.Lowered.done) return copied;
			}
			active.currentCall = statement;
			active.inCallMarshal = true;
			scope(exit) active.inCallMarshal = false;
			doir.core.components.semantics.Comptime[2] tailArgs = [
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], targetReg, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
			];
			return runHook(active, evaluation, statement, tailHook, tailArgs[], entityType(evaluation, statement));
		}
	}
	immutable callHook = findTargetHook(evaluation, active.key.target, "call_indirect");
	if (callHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.call_indirect`", "give the machine a `compiler_impl.call_indirect` body");
	if (needsSysVCallPlan(active, evaluation, statement, operands)) {
		immutable ranAgg = emitSysVAggregateCall(active, evaluation, statement, SysVCallMode.indirect, ecrs.registry.invalidEntity, targetReg, operands);
		if (ranAgg != doir.core.lowering.Lowered.done || !isTail) return ranAgg;
		return emitTailReturnFallback(active, evaluation, statement);
	}
	if (needsMizuVariadicCall(active, evaluation, statement)) {
		immutable ranVar = emitMizuVariadicCall(active, evaluation, statement, SysVCallMode.indirect, ecrs.registry.invalidEntity, 0, targetReg, operands);
		if (ranVar != doir.core.lowering.Lowered.done || !isTail) return ranVar;
		return emitTailReturnFallback(active, evaluation, statement);
	}
	if (needsCallPreCopy(active)) {
		immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, operands);
		if (copied != doir.core.lowering.Lowered.done) return copied;
	}
	prepareStatementDestination(active, evaluation, statement);
	active.currentCall = statement;
	active.inCallMarshal = true;
	scope(exit) active.inCallMarshal = false;
	doir.core.components.semantics.Comptime[2] callArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], targetReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	immutable ran = runHook(active, evaluation, statement, callHook, callArgs[], entityType(evaluation, statement));
	if (ran != doir.core.lowering.Lowered.done) return ran;
	immutable finalized = finalizeStatementDestination(active, evaluation, statement);
	if (finalized != doir.core.lowering.Lowered.done || !isTail) return finalized;
	return emitTailReturnFallback(active, evaluation, statement);
}

private doir.core.lowering.Lowered emitDirectCallStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const doir.core.lowering.CalleeReference calleeRef, const(ecrs.registry.EntityId)[] operands, ref bool endedWithReturn) {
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
			return doir.core.lowering.Lowered.failed;
		}
		targetSym = calleeSlot.symbol;
		targetLabel = cast(ulong) calleeSlot.slot << 16;
	}
	ecrs.registry.EntityId bridgeHook = ecrs.registry.invalidEntity;
	if (active.standalone !is null && active.standalone.resolveBridgeHook !is null)
		bridgeHook = active.standalone.resolveBridgeHook(active.standalone.context, statement, calleeRef.routine);
	return emitCallToResolvedSymbol(active, evaluation, statement, targetSym, targetLabel, operands, bridgeHook, endedWithReturn);
}

private bool isCheckedArithPath(const(char)[] path) {
	return path == "halt" || path == "integer.divide" || path == "integer.remainder"
		|| path == "integer.shift_left" || path == "integer.shift_right" || path == "integer.arithmetic_shift_right"
		|| path == "integer.max" || path == "integer.min"
		|| path == "square_root" || path == "is_infinite" || path == "is_not_a_number"
		|| path == "float.remainder" || fp.string.startsWith(path, "would_overflow.");
}

private struct StaticAddressDispatch {
	ecrs.registry.EntityId hook = ecrs.registry.invalidEntity;
	bool required = false;
	const(char)[] errorMessage = null;
	const(char)[] errorHint = null;
}

private StaticAddressDispatch resolveStaticAddressDispatch(ref doir.core.evaluation.Evaluation evaluation, const(doir.core.emission.Emission)* emission, ecrs.registry.EntityId target, ecrs.registry.EntityId entity) {
	StaticAddressDispatch out_;
	auto store = evaluation.store;
	if (const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*store, entity)) {
		immutable bool isTls = slot.role == doir.core.components.types.StaticRole.threadLocal;
		if (isTls && emission !is null
			&& (emission.outputKind == doir.core.emission.OutputKind.sharedLibrary
				|| emission.outputKind == doir.core.emission.OutputKind.objectFile)) {
			immutable ieHook = findTargetHook(evaluation, target, "load_extern_thread_local_address");
			if (ieHook != ecrs.registry.invalidEntity) {
				out_.hook = ieHook;
				return out_;
			}
		}
		if (!isTls && emission !is null
			&& emission.outputKind == doir.core.emission.OutputKind.sharedLibrary
			&& doir.core.emission.isInterposableStaticSlot(evaluation, entity)) {
			immutable gotHook = findTargetHook(evaluation, target, "load_extern_address");
			if (gotHook != ecrs.registry.invalidEntity) {
				out_.hook = gotHook;
				return out_;
			}
		}
		out_.hook = findTargetHook(evaluation, target, isTls ? "load_thread_local_address" : "load_static_address");
		out_.required = isTls;
		out_.errorMessage = "MEM-TLS: target backend has no `compiler_impl.load_thread_local_address`";
		out_.errorHint = "implement `compiler_impl.load_thread_local_address` in the target architecture";
		return out_;
	}
	if (doir.core.types.isExternDataDeclaration(*store, entity)) {
		immutable bool isTls = (doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end) & doir.core.components.ast.Flags.ThreadLocal) != 0;
		out_.hook = findTargetHook(evaluation, target, isTls ? "load_extern_thread_local_address" : "load_extern_address");
		out_.required = true;
		out_.errorMessage = isTls
			? "MEM-TLS: target backend has no `compiler_impl.load_extern_thread_local_address`"
			: "I-Extern: target backend has no `compiler_impl.load_extern_address`";
		out_.errorHint = isTls
			? "implement `compiler_impl.load_extern_thread_local_address` in the target architecture"
			: "implement `compiler_impl.load_extern_address` in the target architecture";
		return out_;
	}
	if (doir.core.types.isExternFunctionPrototype(*store, entity)) {
		out_.hook = findTargetHook(evaluation, target, "load_extern_address");
		if (out_.hook != ecrs.registry.invalidEntity) return out_;
	}
	out_.hook = findTargetHook(evaluation, target, "load_static_address");
	return out_;
}

private doir.core.lowering.Lowered applyStaticAddressOffset(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, uint outReg, ulong byteOffset) {
	if (byteOffset == 0) return doir.core.lowering.Lowered.done;
	immutable offsetHook = findTargetHook(evaluation, active.key.target, "add_address_offset");
	if (offsetHook == ecrs.registry.invalidEntity) return doir.core.lowering.Lowered.done;
	doir.core.components.semantics.Comptime[2] offsetArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], outReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], byteOffset, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, offsetHook, offsetArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered tryEmitComptimeToRuntimeConstant(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId operand, ref bool handled) {
	const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand);
	if (constant is null) return doir.core.lowering.Lowered.done;
	if (active.standalone !is null && active.standalone.registerComptimeConstant !is null) {
		if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer || constant.kind == doir.core.components.semantics.ComptimeKind.bytes) {
			ulong address;
			address = 0;
			handled = true;
			if (!active.standalone.registerComptimeConstant(active.standalone.context, *constant, evaluation, address))
				return failEmit(evaluation, statement, "MEM-Comptime: failed to register static or string constant", "ensure JIT constant storage is active");
			return emitComptimeIntToRuntime(active, evaluation, statement, address);
		}
		if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) {
			handled = true;
			return emitComptimeIntToRuntime(active, evaluation, statement, constant.entity);
		}
		if (constant.kind == doir.core.components.semantics.ComptimeKind.coreAttribute) {
			handled = true;
			return emitComptimeIntToRuntime(active, evaluation, statement, cast(ulong) constant.entity | ((constant.bits & 0xFFFF_FFFFUL) << 32));
		}
	}
	if (constant.kind == doir.core.components.semantics.ComptimeKind.vector) {
		handled = true;
		return emitComptimeVectorToRuntime(active, evaluation, statement, *constant);
	}
	if (doir.core.components.semantics.isWideNumberKind(constant.kind)) {
		handled = true;
		return emitComptimeWideToRuntime(active, evaluation, statement, *constant);
	}
	if (constant.kind == doir.core.components.semantics.ComptimeKind.pointer) {
		handled = true;
		return emitComptimeIntToRuntime(active, evaluation, statement, constant.bits);
	}
	if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		handled = true;
		const dispatch = resolveStaticAddressDispatch(evaluation, active.state !is null ? active.state.emission : null, active.key.target, constant.entity);
		if (dispatch.hook == ecrs.registry.invalidEntity) {
			if (dispatch.required)
				return failEmit(evaluation, statement, dispatch.errorMessage, dispatch.errorHint);
			return emitComptimeIntToRuntime(active, evaluation, statement, constant.bits);
		}
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		doir.core.components.semantics.Comptime[2] hookArgs = [
			doir.core.components.semantics.Comptime([constant.entity], 0, doir.core.components.semantics.ComptimeKind.entity),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], outReg, doir.core.components.semantics.ComptimeKind.integer),
		];
		immutable ran = runHook(active, evaluation, statement, dispatch.hook, hookArgs[], ecrs.registry.invalidEntity);
		if (ran != doir.core.lowering.Lowered.done) return ran;
		immutable added = applyStaticAddressOffset(active, evaluation, statement, outReg, constant.bits);
		return added == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : added;
	}
	return doir.core.lowering.Lowered.done;
}

private ecrs.registry.EntityId resolvePrimitiveBody(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] path, bool useComptimeBody, const(ecrs.registry.EntityId)[] operands, ref const(ecrs.registry.EntityId)[] callOperands) {
	ecrs.registry.EntityId bodyEntity = useComptimeBody ? findTargetComptime(evaluation, active.key.target, path) : ecrs.registry.invalidEntity;
	if (bodyEntity == ecrs.registry.invalidEntity)
		bodyEntity = path.length != 0 ? findTargetStd(evaluation, active.key.target, path) : callee;
	// Backends need not define `std.stack.allocate_aligned`; `stack_offset()` already provides the aligned slot offset.
	if (!useComptimeBody && active.frameAlignment > 8 && (path == "stack.allocate" || path == "stack.allocate_aligned") && operands.length >= 1) {
		immutable alignedAlloc = findTargetHook(evaluation, active.key.target, "stack_allocate_aligned");
		if (alignedAlloc != ecrs.registry.invalidEntity) {
			callOperands = operands[0 .. 1];
			return alignedAlloc;
		}
	}
	if (bodyEntity == ecrs.registry.invalidEntity && path == "stack.allocate_aligned" && operands.length >= 1) {
		if (useComptimeBody) bodyEntity = findTargetComptime(evaluation, active.key.target, "stack.allocate");
		if (bodyEntity == ecrs.registry.invalidEntity) bodyEntity = findTargetStd(evaluation, active.key.target, "stack.allocate");
		callOperands = operands[0 .. 1];
	}
	return bodyEntity;
}

private doir.core.lowering.Lowered tryEmitSpecialPrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ref bool handled) {
	if (path == "comptime_to_runtime" && operands.length == 1)
		return tryEmitComptimeToRuntimeConstant(active, evaluation, statement, operands[0], handled);
	if (path == "jump_table") {
		handled = true;
		return emitJumpTablePrimitive(active, evaluation, statement, operands);
	}
	if (fp.string.startsWith(path, "variadic.") && path != "variadic.available") {
		handled = true;
		return emitVariadicPrimitive(active, evaluation, statement, path, operands);
	}
	if (doir.core.regalloc.isSysV64Profile(active.profile) && (path == "pointers.load" || path == "pointers.store" || path == "pointers.load_volatile" || path == "pointers.store_volatile" || path == "pointers.load_field" || path == "pointers.store_field" || path == "copy"))
		return tryEmitSysVAggregatePrimitive(active, evaluation, statement, path, operands, handled);
	return tryEmitWideScalarPrimitive(active, evaluation, statement, path, operands, handled);
}

private doir.core.lowering.Lowered emitPrimitiveStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	immutable comptimeMode = active.standalone !is null && active.standalone.comptimeMode;
	immutable hasCtMem = active.standalone !is null && active.standalone.hasComptimeMemory;
	immutable checkedArith = active.standalone !is null && (active.standalone.comptimeMode || active.standalone.checkedArith);
	bool handledSpecial;
	handledSpecial = false;
	immutable specialStatus = tryEmitSpecialPrimitive(active, evaluation, statement, path, operands, handledSpecial);
	if (handledSpecial) return specialStatus;
	immutable useComptimeBody = path.length != 0 && (
		(comptimeMode && (hasCtMem || (!fp.string.startsWith(path, "stack.") && !fp.string.startsWith(path, "pointers."))))
		|| (checkedArith && isCheckedArithPath(path))
	);
	const(ecrs.registry.EntityId)[] callOperands = operands;
	immutable bodyEntity = resolvePrimitiveBody(active, evaluation, callee, path, useComptimeBody, operands, callOperands);
	if (bodyEntity != ecrs.registry.invalidEntity && !doir.core.evaluation.ensureBodyHydrated(evaluation, bodyEntity))
		return doir.core.lowering.Lowered.failed;
	if (bodyEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, bodyEntity)) {
		doir.core.evaluation.pending(evaluation, sourceSite(evaluation, statement), "the host target gives this callee no body to lower it with yet");
		return doir.core.lowering.Lowered.pending;
	}
	if (callOperands.length > maxMachineArguments)
		return failEmit(evaluation, statement, "L-Lower: primitive call exceeds maximum argument count", "pass at most thirty-two arguments");

	doir.core.components.semantics.Comptime[maxMachineArguments] given;
	size_t givenCount = 0;
	if (checkedArith && path == "would_overflow.truncate" && callOperands.length == 1)
		given[givenCount++] = doir.core.components.semantics.Comptime([entityType(evaluation, statement)], 0, doir.core.components.semantics.ComptimeKind.entity);
	foreach (operand; callOperands) {
		const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand);
		if (constant !is null) {
			given[givenCount++] = *constant;
			continue;
		}
		immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operand);
		if (reloaded != doir.core.lowering.Lowered.done) return reloaded;
		given[givenCount++] = doir.core.components.semantics.Comptime([operand], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	prepareStatementDestination(active, evaluation, statement);
	immutable ran = runHook(active, evaluation, statement, bodyEntity, given[0 .. givenCount], entityType(evaluation, statement));
	if (ran != doir.core.lowering.Lowered.done) return ran;
	return finalizeStatementDestination(active, evaluation, statement);
}

private enum ComptimeHookDispatch { notHandled, done, failed }

private doir.core.lowering.Lowered emitComptimeIntToRuntime(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ulong bits) {
	immutable bodyEntity = findTargetStd(evaluation, active.key.target, "comptime_to_runtime");
	if (bodyEntity == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `std.comptime_to_runtime`", "give the machine a `std.comptime_to_runtime` body");
	immutable resType = entityType(evaluation, statement);
	doir.core.components.semantics.Comptime[1] given = [
		doir.core.components.semantics.Comptime([resType], bits, doir.core.components.semantics.ComptimeKind.integer),
	];
	prepareStatementDestination(active, evaluation, statement);
	immutable ran = runHook(active, evaluation, statement, bodyEntity, given[], resType);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.lowering.Lowered emitComptimeHelper(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string name) {
	immutable helper = findTargetComptime(evaluation, active.key.target, name);
	if (helper == ecrs.registry.invalidEntity) return doir.core.lowering.Lowered.done;
	return runHook(active, evaluation, site, helper, null, ecrs.registry.invalidEntity);
}

private ComptimeHookDispatch tryEmitComptimeHookStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin, const(ecrs.registry.EntityId)[] operands) {
	auto hooks = active.standalone;
	if (fp.string.startsWith(path, "os.") && hooks.registerOsCall !is null) {
		immutable hookIndex = hooks.registerOsCall(hooks.context, statement, path, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		return emitVarargHookCall(active, evaluation, statement, 17, hookIndex, operands, true) == doir.core.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	if (hooks.isStatementHook !is null && hooks.registerStatementHook !is null
		&& hooks.isStatementHook(hooks.context, statement, path, builtin)) {
		immutable hookIndex = hooks.registerStatementHook(hooks.context, statement, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		return emitVarargHookCall(active, evaluation, statement, 16, hookIndex, operands, true) == doir.core.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	if (path == "diagnostics.assert" && hooks.registerAssert !is null) {
		immutable hookIndex = hooks.registerAssert(hooks.context, statement, evaluation);
		if (hookIndex == ulong.max) return ComptimeHookDispatch.failed;
		const condSlice = operands.length >= 1 ? operands[0 .. 1] : null;
		return emitVarargHookCall(active, evaluation, statement, 15, hookIndex, condSlice, false) == doir.core.lowering.Lowered.done
			? ComptimeHookDispatch.done : ComptimeHookDispatch.failed;
	}
	return ComptimeHookDispatch.notHandled;
}

private doir.core.lowering.Lowered emitVarargHookCall(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ulong fnId, ulong hookIndex, const(ecrs.registry.EntityId)[] operands, bool mayProduceOutput) {
	immutable pushConst = findTargetComptime(evaluation, active.key.target, "push_const");
	immutable pushReg = findTargetComptime(evaluation, active.key.target, "push_reg");
	immutable invoke = findTargetComptime(evaluation, active.key.target, "invoke_vararg");
	if (pushConst == ecrs.registry.invalidEntity || pushReg == ecrs.registry.invalidEntity || invoke == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: comptime target lacks `comptime_impl.{push_const,push_reg,invoke_vararg}`", "paste `os/os.comptime.doir` into the comptime JIT backend");
	immutable paddedSlots = operands.length + (operands.length & 1);
	if (paddedSlots > operands.length) {
		doir.core.components.semantics.Comptime[1] padArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer)];
		immutable padded = runHook(active, evaluation, statement, pushConst, padArg[], ecrs.registry.invalidEntity);
		if (padded != doir.core.lowering.Lowered.done) return padded;
	}
	for (size_t rev = operands.length; rev > 0; --rev) {
		immutable pushed = pushComptimeHookOperand(active, evaluation, statement, operands[rev - 1], pushConst, pushReg);
		if (pushed != doir.core.lowering.Lowered.done) return pushed;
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
	if (ran != doir.core.lowering.Lowered.done) return ran;
	return finalizeStatementDestination(active, evaluation, statement);
}

private doir.core.lowering.Lowered pushComptimeHookOperand(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId operand, ecrs.registry.EntityId pushConst, ecrs.registry.EntityId pushReg) {
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	active.usedVectorScratch = 0;
	if (const phys = findAssignment(active, operand)) {
		uint reg = phys.value;
		if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.spill) {
			immutable loaded = reloadOperandIfSpilled(active, evaluation, statement, operand);
			if (loaded != doir.core.lowering.Lowered.done) return loaded;
			if (const over = findOverride(active, operand)) reg = over.register;
		}
		doir.core.components.semantics.Comptime[1] regArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], reg, doir.core.components.semantics.ComptimeKind.integer)];
		return runHook(active, evaluation, statement, pushReg, regArg[], ecrs.registry.invalidEntity);
	}
	ulong bits = 0;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand)) {
		if (constant.kind == doir.core.components.semantics.ComptimeKind.integer || constant.kind == doir.core.components.semantics.ComptimeKind.float_ || constant.kind == doir.core.components.semantics.ComptimeKind.pointer)
			bits = constant.bits;
		else if (constant.kind == doir.core.components.semantics.ComptimeKind.entity)
			bits = constant.entity;
		else if (constant.kind == doir.core.components.semantics.ComptimeKind.coreAttribute)
			bits = cast(ulong) constant.entity | ((constant.bits & 0xFFFF_FFFFUL) << 32);
		else if ((constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer || constant.kind == doir.core.components.semantics.ComptimeKind.bytes)
			&& active.standalone.registerComptimeConstant !is null) {
			if (!active.standalone.registerComptimeConstant(active.standalone.context, *constant, evaluation, bits))
				return failEmit(evaluation, statement, "MEM-Comptime: failed to register comptime hook constant", "ensure ComptimeMemory is active");
		}
	}
	doir.core.components.semantics.Comptime[1] valArg = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], bits, doir.core.components.semantics.ComptimeKind.integer)];
	return runHook(active, evaluation, statement, pushConst, valArg[], ecrs.registry.invalidEntity);
}


// --- System V AMD64 aggregate ABI helpers ------------------------------------

private enum SysVCallMode : ubyte {
	direct,
	indirect,
}

private struct SysVRegItem {
	enum Kind : ubyte { sretAddr, scalarOperand, aggEightbyte }
	Kind kind = Kind.scalarOperand;
	ecrs.registry.EntityId operand = ecrs.registry.invalidEntity;
	uint frameOffset = 0;
	uint chunkOffset = 0;
	uint chunkBytes = 8;
}

private struct SysVStackItem {
	enum Kind : ubyte { scalarOperand, aggSlot }
	Kind kind = Kind.scalarOperand;
	ecrs.registry.EntityId operand = ecrs.registry.invalidEntity;
	uint frameOffset = 0;
	uint copyBytes = 0;
	uint paddedBytes = 0;
	uint prePadBytes = 0;
	bool isVector = false;
}

private struct SysVCallPlan {
	SysVRegItem[6] gprItems;
	size_t gprCount = 0;
	SysVRegItem[8] xmmItems;
	size_t xmmCount = 0;
	fp.dynarray.DynamicArray!SysVStackItem stackItems;
	size_t totalStackSlots = 0;
	doir.core.regalloc.SysVAggregatePlan retPlan;
	bool hasSret = false;
	uint sretDestOffset = 0;
}

private doir.core.lowering.Lowered emitSysVOneWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: System V AMD64 target lacks required aggregate ABI hook", "update `abis/abi.x86_64.sysv.doir`");
	doir.core.components.semantics.Comptime[1] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitSysVTwoWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first, ulong second) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: System V AMD64 target lacks required aggregate ABI hook", "update `abis/abi.x86_64.sysv.doir`");
	doir.core.components.semantics.Comptime[2] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], second, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitSysVThreeWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first, ulong second, ulong third) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: System V AMD64 target lacks required aggregate ABI hook", "update `abis/abi.x86_64.sysv.doir`");
	doir.core.components.semantics.Comptime[3] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], second, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], third, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitSysVFourWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first, ulong second, ulong third, ulong fourth) {
	ecrs.registry.EntityId hook = ecrs.registry.invalidEntity;
	if (active.frameAlignment > 8) {
		if (hookName == "load_frame_eightbyte") hook = findTargetHook(evaluation, active.key.target, "load_frame_eightbyte_aligned");
		else if (hookName == "store_frame_eightbyte") hook = findTargetHook(evaluation, active.key.target, "store_frame_eightbyte_aligned");
	}
	if (hook == ecrs.registry.invalidEntity) hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: System V AMD64 target lacks required aggregate ABI hook", "update `abis/abi.x86_64.sysv.doir`");
	doir.core.components.semantics.Comptime[4] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], second, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], third, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fourth, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered placeIncomingSysVAggregate(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.regalloc.SysVAggregatePlan plan, const(doir.core.components.lowering.PhysicalReg)* phys, ref ArgSlotCounters counters, ref size_t stackArgIndex, ref StackAggParam[maxMachineArguments] stackAggs, ref size_t stackAggCount) {
	size_t needGpr = 0, needXmm = 0;
	foreach (i; 0 .. plan.eightbyteCount) {
		if (plan.eightbytes[i] == doir.core.regalloc.SysVClass.sse) ++needXmm;
		else if (plan.eightbytes[i] == doir.core.regalloc.SysVClass.integer) ++needGpr;
	}
	immutable fitsRegs = !plan.isMemory && plan.eightbyteCount > 0
		&& counters.generalIndex + needGpr <= active.profile.generalArgRegs.length
		&& counters.floatIndex + needXmm <= active.profile.floatArgRegs.length;
	if (!fitsRegs) {
		immutable slotAlignWords = plan.alignBytes > 8 ? cast(size_t) (plan.alignBytes / 8) : 1;
		stackArgIndex = cast(size_t) fp.algorithms.alignUp(stackArgIndex, slotAlignWords);
		if (phys !is null && stackAggCount < stackAggs.length)
			stackAggs[stackAggCount++] = StackAggParam(phys.value, stackArgIndex, plan.byteSize);
		stackArgIndex += cast(size_t) (fp.algorithms.alignUp(plan.byteSize, 8) / 8);
		return doir.core.lowering.Lowered.done;
	}
	foreach (chunk; 0 .. plan.eightbyteCount) {
		immutable isSse = plan.eightbytes[chunk] == doir.core.regalloc.SysVClass.sse;
		immutable incomingReg = isSse ? active.profile.floatArgRegs[counters.floatIndex++] : active.profile.generalArgRegs[counters.generalIndex++];
		if (phys is null) continue;
		immutable chunkOff = cast(uint) (chunk * 8);
		immutable remBytes = plan.byteSize > chunkOff ? plan.byteSize - chunkOff : 0;
		immutable chunkBytes = remBytes > 8 ? 8 : remBytes;
		immutable stored = emitSysVFourWordHook(active, evaluation, active.key.routine, "store_frame_eightbyte", incomingReg, phys.value, chunkOff, chunkBytes);
		if (stored != doir.core.lowering.Lowered.done) return stored;
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitSysVAggregateReturn(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId valueEntity) {
	immutable plan = doir.core.regalloc.classifySysV(evaluation, entityType(evaluation, valueEntity));
	const phys = findAssignment(active, valueEntity);
	if (phys is null || plan.byteSize == 0) {
		immutable epilogue = findTargetHook(evaluation, active.key.target, "epilogue");
		if (epilogue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.epilogue`", "give the machine an `epilogue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		return runHook(active, evaluation, statement, epilogue, frameArg[], ecrs.registry.invalidEntity);
	}
	if (plan.returnKind == doir.core.regalloc.SysVReturnKind.x87 || plan.returnKind == doir.core.regalloc.SysVReturnKind.complexX87) {
		immutable hookName = plan.returnKind == doir.core.regalloc.SysVReturnKind.x87 ? "return_x87" : "return_complex_x87";
		immutable hook = findTargetHook(evaluation, active.key.target, hookName);
		if (hook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Optional: target backend lacks x87 return ABI hook", "provide `return_x87` and `return_complex_x87` in the target ABI");
		doir.core.components.semantics.Comptime[2] retArgs = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], phys.value, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity),
		];
		return runHook(active, evaluation, statement, hook, retArgs[], ecrs.registry.invalidEntity);
	}
	if (active.allocation.hasSret) {
		immutable hook = findTargetHook(evaluation, active.key.target, "return_aggregate_sret");
		if (hook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: System V AMD64 target lacks `return_aggregate_sret`", "update `abis/abi.x86_64.sysv.doir`");
		doir.core.components.semantics.Comptime[4] retArgs = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], phys.value, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.sretSlotOffset, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity),
		];
		return runHook(active, evaluation, statement, hook, retArgs[], ecrs.registry.invalidEntity);
	}
	immutable hook = findTargetHook(evaluation, active.key.target, "return_aggregate_regs");
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: System V AMD64 target lacks `return_aggregate_regs`", "update `abis/abi.x86_64.sysv.doir`");
	immutable eb0 = plan.eightbyteCount >= 1 ? cast(ulong) plan.eightbytes[0] : 0;
	immutable eb1 = plan.eightbyteCount >= 2 ? cast(ulong) plan.eightbytes[1] : 0;
	doir.core.components.semantics.Comptime[5] retArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], phys.value, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], eb0, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], eb1, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, statement, hook, retArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered resolveScalarOperandReg(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId operand, ref uint outReg) {
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	active.usedVectorScratch = 0;
	const phys = findAssignment(active, operand);
	if (phys is null) {
		if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand)) {
			doir.core.components.semantics.Comptime regRes;
			if (materializeConstantInScratch(active, evaluation, site, entityType(evaluation, operand), *constant, regRes) == doir.core.host.HookResult.done) {
				outReg = cast(uint) regRes.bits;
				return doir.core.lowering.Lowered.done;
			}
		}
		return failEmit(evaluation, site, "REG-Phys: runtime operand has no register or spill assignment", "ensure the operand is converted to runtime");
	}
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
		outReg = phys.value;
		return doir.core.lowering.Lowered.done;
	}
	immutable loaded = reloadOperandIfSpilled(active, evaluation, site, operand);
	if (loaded != doir.core.lowering.Lowered.done) return loaded;
	const over = findOverride(active, operand);
	outReg = over !is null ? over.register : scratchReg(active.profile, doir.core.regalloc.registerClassOf(evaluation, entityType(evaluation, operand)), 0);
	return doir.core.lowering.Lowered.done;
}

private ulong resolveFieldByteOffset(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId ptrOperand, ecrs.registry.EntityId fieldOperand) {
	immutable ptrType = entityType(evaluation, ptrOperand);
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, doir.core.types.demandThrough(evaluation, ptrType));
	const fieldConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, fieldOperand);
	if (ptrInfo is null || fieldConst is null || fieldConst.kind != doir.core.components.semantics.ComptimeKind.entity)
		return 0;
	immutable bitOffset = doir.core.types.fieldOffsetOf(evaluation, doir.core.types.demandThrough(evaluation, ptrInfo.pointee), fieldConst.entity, doir.core.positions.end);
	return bitOffset.isNull ? 0 : bitOffset.get / 8;
}

private doir.core.lowering.Lowered tryEmitSysVAggregatePrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ref bool handled) {
	immutable isStore = path == "pointers.store" || path == "pointers.store_volatile" || path == "pointers.store_field";
	immutable isField = path == "pointers.load_field" || path == "pointers.store_field";
	immutable valEntity = path == "copy" ? (operands.length >= 2 ? operands[1] : ecrs.registry.invalidEntity)
		: (isStore ? (operands.length > (isField ? 2 : 1) ? operands[isField ? 2 : 1] : ecrs.registry.invalidEntity) : statement);
	immutable valType = entityType(evaluation, valEntity);
	if (!doir.core.regalloc.isFrameBackedValueType(evaluation, valType)) return doir.core.lowering.Lowered.done;
	handled = true;
	immutable plan = doir.core.regalloc.classifySysV(evaluation, valType);
	if (plan.byteSize == 0) return doir.core.lowering.Lowered.done;
	const dstPhys = findAssignment(active, statement);
	if (path == "copy") {
		const srcPhys = findAssignment(active, valEntity);
		if (dstPhys is null || srcPhys is null || dstPhys.value == srcPhys.value) return doir.core.lowering.Lowered.done;
		return emitSysVThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, plan.byteSize);
	}
	uint ptrReg;
	ptrReg = 0;
	immutable gotPtr = resolveScalarOperandReg(active, evaluation, statement, operands[0], ptrReg);
	if (gotPtr != doir.core.lowering.Lowered.done) return gotPtr;
	immutable fieldBytes = isField ? resolveFieldByteOffset(evaluation, operands[0], operands[1]) : 0;
	if (!isStore) {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		return emitSysVFourWordHook(active, evaluation, statement, "load_aggregate_mem", dstPhys.value, ptrReg, fieldBytes, plan.byteSize);
	}
	const valPhys = findAssignment(active, valEntity);
	if (valPhys is null) return failEmit(evaluation, statement, "REG-Phys: aggregate store source has no frame slot", "ensure the aggregate operand is initialized");
	immutable stored = emitSysVFourWordHook(active, evaluation, statement, "store_aggregate_mem", valPhys.value, ptrReg, fieldBytes, plan.byteSize);
	if (stored != doir.core.lowering.Lowered.done) return stored;
	if (dstPhys !is null && dstPhys.value != valPhys.value)
		return emitSysVThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, valPhys.value, plan.byteSize);
	return doir.core.lowering.Lowered.done;
}

private bool needsSysVCallPlan(ref const ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	if (!doir.core.regalloc.isSysV64Profile(active.profile)) return false;
	if (doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, statement))) return true;
	foreach (operand; operands)
		if (doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, operand))) return true;
	if (operands.length > 6 || doir.core.regalloc.variadicCallInfoOf(evaluation, *active.lowered, statement).isVariadic)
		return findTargetHook(evaluation, active.key.target, "sysv_emit_call_direct") != ecrs.registry.invalidEntity;
	return false;
}

private bool needsMizuVariadicCall(ref const ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	if (doir.core.regalloc.isSysV64Profile(active.profile)) return false;
	return doir.core.regalloc.variadicCallInfoOf(evaluation, *active.lowered, statement).isVariadic;
}

private bool appendSysVStackItem(ref doir.core.evaluation.Evaluation evaluation, ref SysVCallPlan plan, SysVStackItem item, uint alignBytes, uint itemBytes) {
	immutable slotAlign = alignBytes > 8 ? alignBytes : 8;
	immutable curBytes = plan.totalStackSlots * 8;
	immutable alignedBytes = fp.algorithms.alignUp(curBytes, slotAlign);
	item.prePadBytes = cast(uint) (alignedBytes - curBytes);
	if (!fp.dynarray.pushBack(plan.stackItems, item)) {
		evaluation.refused = true;
		return false;
	}
	plan.totalStackSlots = cast(size_t) ((alignedBytes + itemBytes) / 8);
	return true;
}

private bool buildSysVCallPlan(ref const ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands, ref SysVCallPlan plan) {
	plan.retPlan = doir.core.regalloc.classifySysV(evaluation, entityType(evaluation, statement));
	plan.hasSret = plan.retPlan.usesSret;
	if (plan.hasSret) {
		const dstPhys = findAssignment(active, statement);
		if (dstPhys is null) return false;
		plan.sretDestOffset = dstPhys.value;
		plan.gprItems[plan.gprCount++] = SysVRegItem(SysVRegItem.Kind.sretAddr, ecrs.registry.invalidEntity, dstPhys.value, 0, 8);
	}
	foreach (operand; operands) {
		immutable opType = entityType(evaluation, operand);
		if (doir.core.regalloc.isFrameBackedValueType(evaluation, opType)) {
			immutable aggPlan = doir.core.regalloc.classifySysV(evaluation, opType);
			if (aggPlan.byteSize == 0) continue;
			const opPhys = findAssignment(active, operand);
			if (opPhys is null) return false;
			size_t needGpr = 0, needXmm = 0;
			foreach (i; 0 .. aggPlan.eightbyteCount) {
				if (aggPlan.eightbytes[i] == doir.core.regalloc.SysVClass.sse) ++needXmm;
				else if (aggPlan.eightbytes[i] == doir.core.regalloc.SysVClass.integer) ++needGpr;
			}
			immutable fitsRegs = !aggPlan.isMemory && aggPlan.eightbyteCount > 0 && plan.gprCount + needGpr <= 6 && plan.xmmCount + needXmm <= 8;
			if (fitsRegs) {
				foreach (chunk; 0 .. aggPlan.eightbyteCount) {
					immutable chunkOff = cast(uint) (chunk * 8);
					immutable rem = aggPlan.byteSize > chunkOff ? aggPlan.byteSize - chunkOff : 0;
					immutable item = SysVRegItem(SysVRegItem.Kind.aggEightbyte, operand, opPhys.value, chunkOff, rem > 8 ? 8 : rem);
					if (aggPlan.eightbytes[chunk] == doir.core.regalloc.SysVClass.sse) plan.xmmItems[plan.xmmCount++] = item;
					else plan.gprItems[plan.gprCount++] = item;
				}
			} else {
				immutable padded = cast(uint) fp.algorithms.alignUp(aggPlan.byteSize, 8);
				if (!appendSysVStackItem(evaluation, plan, SysVStackItem(SysVStackItem.Kind.aggSlot, operand, opPhys.value, aggPlan.byteSize, padded, 0, false), aggPlan.alignBytes, padded))
					return false;
			}
			continue;
		}
		immutable regClass = doir.core.regalloc.registerClassOf(evaluation, opType);
		immutable isXmm = regClass == doir.core.regalloc.RegisterClass.floating || regClass == doir.core.regalloc.RegisterClass.vector;
		if (isXmm && plan.xmmCount < 8) {
			plan.xmmItems[plan.xmmCount++] = SysVRegItem(SysVRegItem.Kind.scalarOperand, operand);
		} else if (!isXmm && plan.gprCount < 6) {
			plan.gprItems[plan.gprCount++] = SysVRegItem(SysVRegItem.Kind.scalarOperand, operand);
		} else {
			immutable isVec = regClass == doir.core.regalloc.RegisterClass.vector;
			if (!appendSysVStackItem(evaluation, plan, SysVStackItem(SysVStackItem.Kind.scalarOperand, operand, 0, 0, 0, 0, isVec), isVec ? 16 : 8, isVec ? 16 : 8))
				return false;
		}
	}
	return true;
}

private doir.core.lowering.Lowered pushSysVStackItems(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const SysVCallPlan plan) {
	foreach_reverse (ref item; fp.dynarray.slice(plan.stackItems)) {
		if (item.kind == SysVStackItem.Kind.aggSlot) {
			immutable pushed = emitSysVThreeWordHook(active, evaluation, statement, "sysv_push_stack_aggregate", item.frameOffset, item.copyBytes, item.paddedBytes);
			if (pushed != doir.core.lowering.Lowered.done) return pushed;
		} else {
			uint reg;
			reg = 0;
			immutable got = resolveScalarOperandReg(active, evaluation, statement, item.operand, reg);
			if (got != doir.core.lowering.Lowered.done) return got;
			immutable pushed = emitSysVTwoWordHook(active, evaluation, statement, "sysv_push_stack_scalar", reg, item.isVector ? 1 : 0);
			if (pushed != doir.core.lowering.Lowered.done) return pushed;
		}
		if (item.prePadBytes > 0) {
			immutable padded = emitSysVOneWordHook(active, evaluation, statement, "sysv_sub_rsp", item.prePadBytes);
			if (padded != doir.core.lowering.Lowered.done) return padded;
		}
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered marshalSysVRegisterItems(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const SysVCallPlan plan) {
	foreach (ref item; plan.gprItems[0 .. plan.gprCount]) {
		doir.core.lowering.Lowered pushed;
		final switch (item.kind) {
			case SysVRegItem.Kind.sretAddr:
				pushed = emitSysVOneWordHook(active, evaluation, statement, "sysv_push_frame_address", item.frameOffset);
				break;
			case SysVRegItem.Kind.scalarOperand:
				uint reg;
				reg = 0;
				immutable got = resolveScalarOperandReg(active, evaluation, statement, item.operand, reg);
				if (got != doir.core.lowering.Lowered.done) return got;
				pushed = emitSysVOneWordHook(active, evaluation, statement, "sysv_push_gpr", reg);
				break;
			case SysVRegItem.Kind.aggEightbyte:
				pushed = emitSysVFourWordHook(active, evaluation, statement, "sysv_push_frame_eightbyte", item.frameOffset, item.chunkOffset, item.chunkBytes, 0);
				break;
		}
		if (pushed != doir.core.lowering.Lowered.done) return pushed;
	}
	foreach_reverse (slot; 0 .. plan.gprCount) {
		immutable popped = emitSysVOneWordHook(active, evaluation, statement, "sysv_pop_gpr", active.profile.generalArgRegs[slot]);
		if (popped != doir.core.lowering.Lowered.done) return popped;
	}
	foreach (ref item; plan.xmmItems[0 .. plan.xmmCount]) {
		doir.core.lowering.Lowered pushed;
		if (item.kind == SysVRegItem.Kind.aggEightbyte) {
			pushed = emitSysVFourWordHook(active, evaluation, statement, "sysv_push_frame_eightbyte", item.frameOffset, item.chunkOffset, item.chunkBytes, 1);
		} else {
			uint reg;
			reg = 0;
			immutable got = resolveScalarOperandReg(active, evaluation, statement, item.operand, reg);
			if (got != doir.core.lowering.Lowered.done) return got;
			pushed = emitSysVOneWordHook(active, evaluation, statement, "sysv_push_xmm", reg);
		}
		if (pushed != doir.core.lowering.Lowered.done) return pushed;
	}
	foreach_reverse (slot; 0 .. plan.xmmCount) {
		immutable popped = emitSysVOneWordHook(active, evaluation, statement, "sysv_pop_xmm", active.profile.floatArgRegs[slot]);
		if (popped != doir.core.lowering.Lowered.done) return popped;
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered captureSysVAggregateResult(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const SysVCallPlan plan) {
	if (plan.hasSret) return doir.core.lowering.Lowered.done;
	if (plan.retPlan.isFrameBacked) {
		const dstPhys = findAssignment(active, statement);
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		if (plan.retPlan.returnKind == doir.core.regalloc.SysVReturnKind.x87 || plan.retPlan.returnKind == doir.core.regalloc.SysVReturnKind.complexX87) {
			immutable hookName = plan.retPlan.returnKind == doir.core.regalloc.SysVReturnKind.x87 ? "capture_x87" : "capture_complex_x87";
			immutable ulong[1] words = [dstPhys.value];
			return emitOptionalWideHook(active, evaluation, statement, hookName, words[]);
		}
		if (plan.retPlan.eightbyteCount == 0) return doir.core.lowering.Lowered.done;
		size_t intIndex = 0, sseIndex = 0;
		foreach (chunk; 0 .. plan.retPlan.eightbyteCount) {
			immutable chunkOff = cast(uint) (chunk * 8);
			immutable rem = plan.retPlan.byteSize > chunkOff ? plan.retPlan.byteSize - chunkOff : 0;
			immutable chunkBytes = rem > 8 ? 8 : rem;
			immutable isSse = plan.retPlan.eightbytes[chunk] == doir.core.regalloc.SysVClass.sse;
			immutable srcReg = isSse ? (sseIndex++ == 0 ? 16UL : 17UL) : (intIndex++ == 0 ? 0UL : 2UL);
			immutable stored = emitSysVFourWordHook(active, evaluation, statement, "store_frame_eightbyte", srcReg, dstPhys.value, chunkOff, chunkBytes);
			if (stored != doir.core.lowering.Lowered.done) return stored;
		}
		return doir.core.lowering.Lowered.done;
	}
	prepareStatementDestination(active, evaluation, statement);
	if (!active.hasResultReg) return doir.core.lowering.Lowered.done;
	immutable captureHook = findTargetHook(evaluation, active.key.target, "capture_result");
	if (captureHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: System V AMD64 target lacks `capture_result`", "update `abis/abi.x86_64.sysv.doir`");
	doir.core.components.semantics.Comptime[1] capArg = [doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity)];
	immutable captured = runHook(active, evaluation, statement, captureHook, capArg[], entityType(evaluation, statement));
	return captured == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : captured;
}

private doir.core.lowering.Lowered emitSysVAggregateCall(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, SysVCallMode mode, ecrs.registry.EntityId targetSym, uint targetReg, const(ecrs.registry.EntityId)[] operands) {
	SysVCallPlan plan;
	scope(exit) fp.dynarray.free(plan.stackItems);
	if (!buildSysVCallPlan(active, evaluation, statement, operands, plan)) {
		if (evaluation.refused) return doir.core.lowering.Lowered.failed;
		return failEmit(evaluation, statement, "REG-Phys: aggregate call operand or destination has no frame slot", "ensure aggregate values are allocated in frame slots");
	}
	if (mode == SysVCallMode.indirect) {
		immutable saved = emitSysVOneWordHook(active, evaluation, statement, "sysv_save_indirect_target", targetReg);
		if (saved != doir.core.lowering.Lowered.done) return saved;
	}
	immutable padBytes = (plan.totalStackSlots & 1) * 8;
	immutable totalStackBytes = (plan.totalStackSlots + (plan.totalStackSlots & 1)) * 8;
	if (padBytes > 0) {
		immutable padded = emitSysVOneWordHook(active, evaluation, statement, "sysv_sub_rsp", padBytes);
		if (padded != doir.core.lowering.Lowered.done) return padded;
	}
	immutable pushedStack = pushSysVStackItems(active, evaluation, statement, plan);
	if (pushedStack != doir.core.lowering.Lowered.done) return pushedStack;
	immutable marshaled = marshalSysVRegisterItems(active, evaluation, statement, plan);
	if (marshaled != doir.core.lowering.Lowered.done) return marshaled;
	active.currentCall = statement;
	active.calleeTarget = targetSym;
	if (mode == SysVCallMode.direct) {
		immutable hook = findTargetHook(evaluation, active.key.target, "sysv_emit_call_direct");
		if (hook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: System V AMD64 target lacks `sysv_emit_call_direct`", "update `abis/abi.x86_64.sysv.doir`");
		doir.core.components.semantics.Comptime[2] callArgs = [
			doir.core.components.semantics.Comptime([targetSym], 0, doir.core.components.semantics.ComptimeKind.entity),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.xmmCount, doir.core.components.semantics.ComptimeKind.integer),
		];
		immutable invoked = runHook(active, evaluation, statement, hook, callArgs[], ecrs.registry.invalidEntity);
		if (invoked != doir.core.lowering.Lowered.done) return invoked;
	} else {
		immutable invoked = emitSysVOneWordHook(active, evaluation, statement, "sysv_emit_call_indirect", plan.xmmCount);
		if (invoked != doir.core.lowering.Lowered.done) return invoked;
	}
	if (totalStackBytes > 0) {
		immutable restored = emitSysVOneWordHook(active, evaluation, statement, "sysv_add_rsp", totalStackBytes);
		if (restored != doir.core.lowering.Lowered.done) return restored;
	}
	return captureSysVAggregateResult(active, evaluation, statement, plan);
}


// --- runtime variadic (`F-Pack`, `T-Optional`) helpers -----------------------

private doir.core.lowering.Lowered emitOptionalVariadicHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, const(doir.core.components.semantics.Comptime)[] hookArgs, ecrs.registry.EntityId returnType = ecrs.registry.invalidEntity) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Optional: target backend lacks required variadic ABI hook", "provide `machine.va_list` and variadic ABI hooks in the target ABI");
	return runHook(active, evaluation, site, hook, hookArgs, returnType);
}

private doir.core.lowering.Lowered emitVariadicPrologueSave(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	immutable hookName = doir.core.regalloc.isSysV64Profile(active.profile) ? "sysv_save_va_regs" : "mizu_save_va_args";
	doir.core.components.semantics.Comptime[1] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaRegSaveOffset, doir.core.components.semantics.ComptimeKind.integer),
	];
	return emitOptionalVariadicHook(active, evaluation, active.key.routine, hookName, hookArgs[]);
}

private doir.core.lowering.Lowered resolveScalarOperandWithActiveScratch(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId operand, ref uint outReg) {
	const phys = findAssignment(active, operand);
	if (phys is null) {
		if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operand)) {
			doir.core.components.semantics.Comptime regRes;
			if (materializeConstantInScratch(active, evaluation, site, entityType(evaluation, operand), *constant, regRes) == doir.core.host.HookResult.done) {
				outReg = cast(uint) regRes.bits;
				return doir.core.lowering.Lowered.done;
			}
		}
		return failEmit(evaluation, site, "REG-Phys: runtime operand has no register or spill assignment", "ensure the operand is converted to runtime");
	}
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
		outReg = phys.value;
		return doir.core.lowering.Lowered.done;
	}
	immutable loaded = reloadOperandIfSpilled(active, evaluation, site, operand);
	if (loaded != doir.core.lowering.Lowered.done) return loaded;
	const over = findOverride(active, operand);
	outReg = over !is null ? over.register : scratchReg(active.profile, doir.core.regalloc.registerClassOf(evaluation, entityType(evaluation, operand)), 0);
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitVariadicArg(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, uint apReg, bool sysv64) {
	immutable valType = entityType(evaluation, statement);
	if (doir.core.regalloc.isFrameBackedValueType(evaluation, valType)) {
		immutable plan = doir.core.regalloc.classifySysV(evaluation, valType);
		const dstPhys = findAssignment(active, statement);
		if (plan.byteSize == 0 || dstPhys is null) return doir.core.lowering.Lowered.done;
		if (!sysv64) {
			doir.core.components.semantics.Comptime[3] mizuArgs = [
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], dstPhys.value, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
			];
			return emitOptionalVariadicHook(active, evaluation, statement, "mizu_va_arg_aggregate", mizuArgs[]);
		}
		if (plan.isMemory) {
			doir.core.components.semantics.Comptime[4] memArgs = [
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], dstPhys.value, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.alignBytes, doir.core.components.semantics.ComptimeKind.integer),
			];
			return emitOptionalVariadicHook(active, evaluation, statement, "sysv_va_arg_memory", memArgs[]);
		}
		immutable eb0 = plan.eightbyteCount >= 1 ? cast(ulong) plan.eightbytes[0] : 0;
		immutable eb1 = plan.eightbyteCount >= 2 ? cast(ulong) plan.eightbytes[1] : 0;
		doir.core.components.semantics.Comptime[6] regArgs = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], dstPhys.value, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.alignBytes, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], eb0, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], eb1, doir.core.components.semantics.ComptimeKind.integer),
		];
		return emitOptionalVariadicHook(active, evaluation, statement, "sysv_va_arg_reg_agg", regArgs[]);
	}
	prepareStatementDestination(active, evaluation, statement);
	immutable outReg = active.hasResultReg ? active.resultReg : assignReturnReg(active);
	doir.core.components.semantics.Comptime[3] scalarArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], outReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([valType], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	immutable ran = emitOptionalVariadicHook(active, evaluation, statement, sysv64 ? "sysv_va_arg_scalar" : "mizu_va_arg_scalar", scalarArgs[], valType);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.lowering.Lowered emitJumpTablePrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	if (operands.length < 2)
		return failEmit(evaluation, statement, "B-Label: `std.jump_table` requires an index and default label", "pass index and default target label");
	immutable bodyEntity = findTargetStd(evaluation, active.key.target, "jump_table");
	if (bodyEntity != ecrs.registry.invalidEntity && !doir.core.evaluation.ensureBodyHydrated(evaluation, bodyEntity))
		return doir.core.lowering.Lowered.failed;
	if (bodyEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, bodyEntity)) {
		doir.core.evaluation.pending(evaluation, sourceSite(evaluation, statement), "the host target gives `std.jump_table` no emitter body");
		return doir.core.lowering.Lowered.pending;
	}
	immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operands[0]);
	if (reloaded != doir.core.lowering.Lowered.done) return reloaded;
	ecrs.registry.EntityId defaultLabel = operands[1];
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operands[1]))
		if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) defaultLabel = constant.entity;
	doir.core.components.semantics.Comptime[3] given = [
		doir.core.components.semantics.Comptime([operands[0]], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([defaultLabel], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, statement, bodyEntity, given[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitVariadicPrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	if (path == "variadic.end") return doir.core.lowering.Lowered.done;
	immutable sysv64 = doir.core.regalloc.isSysV64Profile(active.profile);
	if (path == "variadic.copy") {
		if (operands.length < 2) return failEmit(evaluation, statement, "F-Pack: `std.variadic.copy` requires two `va_list` pointers", "pass destination and source `va_list` pointers");
		active.overrideCount = 0;
		active.usedGenScratch = 0;
		active.usedFloatScratch = 0;
		active.usedVectorScratch = 0;
		uint dstReg;
		dstReg = 0;
		uint srcReg;
		srcReg = 0;
		immutable gotDst = resolveScalarOperandWithActiveScratch(active, evaluation, statement, operands[0], dstReg);
		if (gotDst != doir.core.lowering.Lowered.done) return gotDst;
		immutable gotSrc = resolveScalarOperandWithActiveScratch(active, evaluation, statement, operands[1], srcReg);
		if (gotSrc != doir.core.lowering.Lowered.done) return gotSrc;
		doir.core.components.semantics.Comptime[2] copyArgs = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], dstReg, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], srcReg, doir.core.components.semantics.ComptimeKind.integer),
		];
		return emitOptionalVariadicHook(active, evaluation, statement, sysv64 ? "sysv_va_copy" : "mizu_va_copy", copyArgs[]);
	}
	if (operands.length < 1) return failEmit(evaluation, statement, "F-Pack: `std.variadic` requires a `va_list` pointer", "pass a pointer to `std.variadic.list`");
	uint apReg;
	apReg = 0;
	immutable gotAp = resolveScalarOperandReg(active, evaluation, statement, operands[0], apReg);
	if (gotAp != doir.core.lowering.Lowered.done) return gotAp;
	if (path == "variadic.start") {
		if (!sysv64) {
			doir.core.components.semantics.Comptime[2] mizuArgs = [
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaRegSaveOffset, doir.core.components.semantics.ComptimeKind.integer),
			];
			return emitOptionalVariadicHook(active, evaluation, statement, "mizu_va_start", mizuArgs[]);
		}
		doir.core.components.semantics.Comptime[5] startArgs = [
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], apReg, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaInitGpOffset, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaInitFpOffset, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaInitOverflowBytes, doir.core.components.semantics.ComptimeKind.integer),
			doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], active.allocation.vaRegSaveOffset, doir.core.components.semantics.ComptimeKind.integer),
		];
		return emitOptionalVariadicHook(active, evaluation, statement, "sysv_va_start", startArgs[]);
	}
	return emitVariadicArg(active, evaluation, statement, apReg, sysv64);
}

private doir.core.lowering.Lowered emitMizuVariadicCall(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, SysVCallMode mode, ecrs.registry.EntityId targetSym, ulong targetLabel, uint targetReg, const(ecrs.registry.EntityId)[] operands) {
	immutable info = doir.core.regalloc.variadicCallInfoOf(evaluation, *active.lowered, statement);
	immutable fixedCount = info.fixedCount <= operands.length ? info.fixedCount : operands.length;
	const fixedOperands = operands[0 .. fixedCount];
	const extraOperands = operands[fixedCount .. $];
	uint totalBytes = 0;
	if (extraOperands.length > 0) {
		uint cursor = active.allocation.vaCallBufOffset;
		foreach (operand; extraOperands) {
			immutable opType = entityType(evaluation, operand);
			immutable strideBytes = doir.core.regalloc.mizuVariadicArgBytes(evaluation, opType);
			if (doir.core.regalloc.isFrameBackedValueType(evaluation, opType)) {
				immutable plan = doir.core.regalloc.classifySysV(evaluation, opType);
				const opPhys = findAssignment(active, operand);
				if (opPhys is null) return failEmit(evaluation, statement, "REG-Phys: aggregate variadic argument has no frame slot", "ensure aggregate values are allocated in frame slots");
				doir.core.components.semantics.Comptime[3] stageAgg = [
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cursor, doir.core.components.semantics.ComptimeKind.integer),
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], opPhys.value, doir.core.components.semantics.ComptimeKind.integer),
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], plan.byteSize, doir.core.components.semantics.ComptimeKind.integer),
				];
				immutable staged = emitOptionalVariadicHook(active, evaluation, statement, "mizu_va_stage_aggregate", stageAgg[]);
				if (staged != doir.core.lowering.Lowered.done) return staged;
			} else {
				uint argReg;
				argReg = 0;
				immutable gotArg = resolveScalarOperandReg(active, evaluation, statement, operand, argReg);
				if (gotArg != doir.core.lowering.Lowered.done) return gotArg;
				immutable isVec = doir.core.regalloc.registerClassOf(evaluation, opType) == doir.core.regalloc.RegisterClass.vector;
				doir.core.components.semantics.Comptime[3] stageScalar = [
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cursor, doir.core.components.semantics.ComptimeKind.integer),
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], argReg, doir.core.components.semantics.ComptimeKind.integer),
					doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], isVec ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer),
				];
				immutable staged = emitOptionalVariadicHook(active, evaluation, statement, "mizu_va_stage_scalar", stageScalar[]);
				if (staged != doir.core.lowering.Lowered.done) return staged;
			}
			cursor += strideBytes;
		}
		totalBytes = cursor - active.allocation.vaCallBufOffset;
	}
	active.overrideCount = 0;
	active.usedGenScratch = 0;
	active.usedFloatScratch = 0;
	active.usedVectorScratch = 0;
	if (needsCallPreCopy(active)) {
		immutable copied = preCopyConflictingCallArgs(active, evaluation, statement, fixedOperands);
		if (copied != doir.core.lowering.Lowered.done) return copied;
	}
	prepareStatementDestination(active, evaluation, statement);
	active.currentCall = statement;
	active.calleeTarget = targetSym;
	active.calleeLabelNumber = targetLabel;
	active.inCallMarshal = true;
	scope(exit) active.inCallMarshal = false;
	immutable bufOffset = totalBytes > 0 ? active.allocation.vaCallBufOffset : 0UL;
	doir.core.components.semantics.Comptime[5] callArgs = [
		mode == SysVCallMode.direct
			? doir.core.components.semantics.Comptime([targetSym], 0, doir.core.components.semantics.ComptimeKind.entity)
			: doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], targetReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([statement], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fixedCount, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], bufOffset, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], totalBytes, doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = emitOptionalVariadicHook(active, evaluation, statement, mode == SysVCallMode.direct ? "mizu_call_variadic_direct" : "mizu_call_variadic_indirect", callArgs[], entityType(evaluation, statement));
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}


// --- optional wide scalar (`u128`, `i128`, `f80`, `T-Optional`) helpers ------

private doir.core.lowering.Lowered emitOptionalWideHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, const(ulong)[] words) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Optional: target backend lacks required wide-number hook", "provide optional wide-number hooks in the target architecture");
	doir.core.components.semantics.Comptime[6] hookArgs;
	immutable count = words.length <= hookArgs.length ? words.length : hookArgs.length;
	foreach (i; 0 .. count)
		hookArgs[i] = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], words[i], doir.core.components.semantics.ComptimeKind.integer);
	return runHook(active, evaluation, site, hook, hookArgs[0 .. count], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitComptimeWideToRuntime(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const doir.core.components.semantics.Comptime constant) {
	const dstPhys = findAssignment(active, statement);
	if (dstPhys is null) return doir.core.lowering.Lowered.done;
	ubyte[16] rawBytes = 0;
	if (evaluation.strings !is null)
		cast(void) doir.core.wide_numbers.readWideBytes(*evaluation.strings, constant.bits, rawBytes);
	immutable pair = doir.core.wide_numbers.u128FromBytes(rawBytes);
	immutable ulong[3] words = [dstPhys.value, pair.low, pair.high];
	return emitOptionalWideHook(active, evaluation, statement, "wide_store_const", words[]);
}

private bool involvesWideScalar(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	if (doir.core.regalloc.isWideScalarType(evaluation, entityType(evaluation, statement))) return true;
	foreach (operand; operands)
		if (doir.core.regalloc.isWideScalarType(evaluation, entityType(evaluation, operand))) return true;
	return false;
}

private ulong wideFloatTypeCode(doir.core.primitives.Number number) {
	if (number.float_) {
		if (number.extendedFloat) return 2;
		if (number.bfloat) return 4;
		if (number.width == 16) return 3;
		if (number.width == 32) return 0;
		return 1;
	}
	if (number.width == 1) return 15;
	immutable ulong base = number.signed ? 20 : 10;
	if (number.width == 8) return base;
	if (number.width == 16) return base + 1;
	if (number.width == 32) return base + 2;
	if (number.width == 64) return base + 3;
	return base + 4;
}

private ulong wideIntBinaryCode(doir.core.primitives.Operation operation, ref bool matched) {
	alias Op = doir.core.primitives.Operation;
	matched = true;
	switch (operation) {
		case Op.add: return 0;
		case Op.subtract: return 1;
		case Op.multiply: return 2;
		case Op.divide: return 3;
		case Op.remainder: return 4;
		case Op.max: return 5;
		case Op.min: return 6;
		case Op.bitwiseAnd: return 7;
		case Op.bitwiseOr: return 8;
		case Op.bitwiseXor: return 9;
		case Op.shiftLeft: return 10;
		case Op.shiftRight: return 11;
		default: matched = false; return 0;
	}
}

private ulong wideCompareCode(doir.core.primitives.Operation operation, ref bool matched) {
	alias Op = doir.core.primitives.Operation;
	matched = true;
	switch (operation) {
		case Op.isEqual: return 0;
		case Op.isNotEqual: return 1;
		case Op.isLess: return 2;
		case Op.isLessEqual: return 3;
		case Op.isGreater: return 4;
		case Op.isGreaterEqual: return 5;
		case Op.isNegative: return 6;
		case Op.isPositive: return 7;
		default: matched = false; return 0;
	}
}

private ulong wideOverflowCode(doir.core.primitives.Operation operation, ref bool matched) {
	alias Op = doir.core.primitives.Operation;
	matched = true;
	switch (operation) {
		case Op.add: return 8;
		case Op.subtract: return 9;
		case Op.multiply: return 10;
		case Op.divide: return 11;
		case Op.remainder: return 12;
		case Op.shiftLeft: return 13;
		case Op.negate: return 14;
		default: matched = false; return 0;
	}
}

private doir.core.lowering.Lowered emitWideReinterpretOrStack(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	if (path == "reinterpret_bits" && operands.length >= 1) {
		immutable srcType = entityType(evaluation, operands[0]);
		immutable dstType = entityType(evaluation, statement);
		const srcPhys = findAssignment(active, operands[0]);
		const dstPhys = findAssignment(active, statement);
		if (doir.core.regalloc.isFrameBackedValueType(evaluation, srcType) && doir.core.regalloc.isFrameBackedValueType(evaluation, dstType)) {
			if (srcPhys is null || dstPhys is null || srcPhys.value == dstPhys.value) return doir.core.lowering.Lowered.done;
			return emitSysVThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
		}
		if (doir.core.regalloc.isWideScalarType(evaluation, dstType)) {
			if (dstPhys is null) return doir.core.lowering.Lowered.done;
			uint vecReg;
			vecReg = 0;
			immutable got = resolveScalarOperandReg(active, evaluation, statement, operands[0], vecReg);
			if (got != doir.core.lowering.Lowered.done) return got;
			immutable ulong[2] words = [dstPhys.value, vecReg];
			return emitOptionalWideHook(active, evaluation, statement, "wide_from_vector", words[]);
		}
		if (srcPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide reinterpret source has no frame slot", "ensure wide values live in frame slots");
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		immutable ulong[2] words = [outReg, srcPhys.value];
		immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_to_vector", words[]);
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	if (path == "stack.load" && operands.length >= 1) {
		const dstPhys = findAssignment(active, statement);
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		uint offReg;
		offReg = 0;
		immutable got = resolveScalarOperandReg(active, evaluation, statement, operands[0], offReg);
		if (got != doir.core.lowering.Lowered.done) return got;
		immutable ulong[2] words = [dstPhys.value, offReg];
		return emitOptionalWideHook(active, evaluation, statement, "wide_stack_load", words[]);
	}
	if (path == "stack.store" && operands.length >= 2) {
		const srcPhys = findAssignment(active, operands[0]);
		if (srcPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide stack.store value has no frame slot", "ensure wide values live in frame slots");
		uint offReg;
		offReg = 0;
		immutable got = resolveScalarOperandReg(active, evaluation, statement, operands[1], offReg);
		if (got != doir.core.lowering.Lowered.done) return got;
		immutable ulong[2] words = [srcPhys.value, offReg];
		immutable stored = emitOptionalWideHook(active, evaluation, statement, "wide_stack_store", words[]);
		if (stored != doir.core.lowering.Lowered.done) return stored;
		const dstPhys = findAssignment(active, statement);
		if (dstPhys !is null && dstPhys.value != srcPhys.value)
			return emitSysVThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
		return doir.core.lowering.Lowered.done;
	}
	return failEmit(evaluation, statement, "T-Optional: unsupported wide-scalar operation", "use standard wide arithmetic, comparison, conversion, or memory operations");
}

private doir.core.lowering.Lowered emitWideTruncateOverflow(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands) {
	immutable hasTypeArg = operands.length >= 2;
	immutable valueEntity = hasTypeArg ? operands[1] : operands[0];
	const srcPhys = findAssignment(active, valueEntity);
	if (srcPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide truncate operand has no frame slot", "ensure wide values live in frame slots");
	immutable srcNum = doir.core.regalloc.numberOf(evaluation, entityType(evaluation, valueEntity));
	ecrs.registry.EntityId targetType = entityType(evaluation, statement);
	if (hasTypeArg) {
		const typeConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, operands[0]);
		targetType = (typeConst !is null && typeConst.kind == doir.core.components.semantics.ComptimeKind.entity) ? typeConst.entity : operands[0];
	}
	immutable dstNum = doir.core.regalloc.numberOf(evaluation, targetType);
	prepareStatementDestination(active, evaluation, statement);
	immutable outReg = assignReturnReg(active);
	immutable ulong[6] words = [2, dstNum.width, dstNum.signed ? 1UL : 0UL, srcNum.signed ? 1UL : 0UL, outReg, srcPhys.value];
	immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_int_convert", words[]);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.lowering.Lowered emitWideFloatConvert(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId sourceEntity, doir.core.primitives.Number srcNum, doir.core.primitives.Number dstNum) {
	const srcPhys = findAssignment(active, sourceEntity);
	const dstPhys = findAssignment(active, statement);
	immutable fromCode = wideFloatTypeCode(srcNum);
	immutable toCode = wideFloatTypeCode(dstNum);
	if (srcNum.width > 64 && dstNum.width > 64) {
		if (srcPhys is null || dstPhys is null) return doir.core.lowering.Lowered.done;
		immutable ulong[5] words = [fromCode, toCode, 0, srcPhys.value, dstPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_float_convert", words[]);
	}
	if (dstNum.width > 64) {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		uint inReg;
		inReg = 0;
		immutable got = resolveScalarOperandReg(active, evaluation, statement, sourceEntity, inReg);
		if (got != doir.core.lowering.Lowered.done) return got;
		immutable ulong[5] words = [fromCode, toCode, inReg, 0, dstPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_float_convert", words[]);
	}
	if (srcPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide conversion source has no frame slot", "ensure wide values live in frame slots");
	prepareStatementDestination(active, evaluation, statement);
	immutable outReg = assignReturnReg(active);
	immutable ulong[5] words = [fromCode, toCode, outReg, srcPhys.value, 0];
	immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_float_convert", words[]);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.lowering.Lowered emitWideConvert(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	if (path == "would_overflow.truncate")
		return emitWideTruncateOverflow(active, evaluation, statement, operands);
	immutable srcNum = doir.core.regalloc.numberOf(evaluation, entityType(evaluation, operands[0]));
	immutable dstNum = doir.core.regalloc.numberOf(evaluation, entityType(evaluation, statement));
	if (path == "numbers.float_convert")
		return emitWideFloatConvert(active, evaluation, statement, operands[0], srcNum, dstNum);
	const srcPhys = findAssignment(active, operands[0]);
	const dstPhys = findAssignment(active, statement);
	if (srcNum.width > 64 && dstNum.width > 64) {
		if (srcPhys is null || dstPhys is null || srcPhys.value == dstPhys.value) return doir.core.lowering.Lowered.done;
		return emitSysVThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
	}
	if (path == "numbers.widen") {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		uint inReg;
		inReg = 0;
		immutable got = resolveScalarOperandReg(active, evaluation, statement, operands[0], inReg);
		if (got != doir.core.lowering.Lowered.done) return got;
		immutable ulong[6] words = [0, srcNum.width, srcNum.signed ? 1UL : 0UL, dstNum.signed ? 1UL : 0UL, inReg, dstPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_int_convert", words[]);
	}
	if (srcPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide truncate operand has no frame slot", "ensure wide values live in frame slots");
	prepareStatementDestination(active, evaluation, statement);
	immutable outReg = assignReturnReg(active);
	immutable ulong[6] words = [1, dstNum.width, dstNum.signed ? 1UL : 0UL, srcNum.signed ? 1UL : 0UL, outReg, srcPhys.value];
	immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_int_convert", words[]);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.lowering.Lowered emitWideF80Op(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(doir.core.components.lowering.PhysicalReg)* leftPhys, const(doir.core.components.lowering.PhysicalReg)* rightPhys, const(doir.core.components.lowering.PhysicalReg)* dstPhys, ulong rightOff) {
	if (path == "square_root") {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		immutable ulong[3] words = [1, dstPhys.value, leftPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_f80_unary", words[]);
	}
	if (path == "is_infinite" || path == "is_not_a_number") {
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		immutable ulong[4] words = [path == "is_infinite" ? 8UL : 9UL, outReg, leftPhys.value, 0];
		immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_f80_compare", words[]);
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	immutable maybeOp = doir.core.regalloc.operationOf(path);
	if (maybeOp.isNull) return failEmit(evaluation, statement, "T-Optional: unsupported f80 operation", "use standard float operations on f80");
	if (maybeOp.get == doir.core.primitives.Operation.negate) {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		immutable ulong[3] words = [0, dstPhys.value, leftPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_f80_unary", words[]);
	}
	bool isCmp;
	isCmp = false;
	immutable cmpCode = wideCompareCode(maybeOp.get, isCmp);
	if (isCmp) {
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		immutable ulong[4] words = [cmpCode, outReg, leftPhys.value, rightOff];
		immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_f80_compare", words[]);
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	bool isBin;
	isBin = false;
	immutable binCode = wideIntBinaryCode(maybeOp.get, isBin);
	if (!isBin || binCode > 6 || rightPhys is null) return failEmit(evaluation, statement, "T-Optional: unsupported f80 binary operation", "use standard float operations on f80");
	if (dstPhys is null) return doir.core.lowering.Lowered.done;
	immutable ulong[4] words = [binCode, dstPhys.value, leftPhys.value, rightPhys.value];
	return emitOptionalWideHook(active, evaluation, statement, "wide_f80_binary", words[]);
}

private doir.core.lowering.Lowered emitWideArithmeticOrQuery(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	immutable firstNum = doir.core.regalloc.numberOf(evaluation, entityType(evaluation, operands[0]));
	const leftPhys = findAssignment(active, operands[0]);
	const rightPhys = operands.length >= 2 ? findAssignment(active, operands[1]) : null;
	const dstPhys = findAssignment(active, statement);
	if (leftPhys is null) return failEmit(evaluation, statement, "REG-Phys: wide operand has no frame slot", "ensure wide values live in frame slots");
	immutable rightOff = rightPhys !is null ? rightPhys.value : 0UL;
	if (firstNum.extendedFloat)
		return emitWideF80Op(active, evaluation, statement, path, leftPhys, rightPhys, dstPhys, rightOff);
	immutable signedFlag = firstNum.signed ? 1UL : 0UL;
	if (fp.string.startsWith(path, "would_overflow.")) {
		immutable ovOp = doir.core.regalloc.wouldOverflowOf(path);
		bool isOv;
		isOv = false;
		immutable ovCode = ovOp.isNull ? 0UL : wideOverflowCode(ovOp.get, isOv);
		if (!isOv) return failEmit(evaluation, statement, "T-Optional: unsupported wide would_overflow operation", "use standard integer would_overflow primitives");
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		immutable ulong[5] words = [ovCode, signedFlag, outReg, leftPhys.value, rightOff];
		immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_int_compare", words[]);
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	immutable maybeOp = doir.core.regalloc.operationOf(path);
	if (maybeOp.isNull) return failEmit(evaluation, statement, "T-Optional: unsupported 128-bit integer operation", "use standard integer or bitwise operations");
	if (maybeOp.get == doir.core.primitives.Operation.negate || maybeOp.get == doir.core.primitives.Operation.bitwiseNot) {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		immutable ulong[3] words = [maybeOp.get == doir.core.primitives.Operation.negate ? 0UL : 1UL, dstPhys.value, leftPhys.value];
		return emitOptionalWideHook(active, evaluation, statement, "wide_int_unary", words[]);
	}
	bool isCmp;
	isCmp = false;
	immutable cmpCode = wideCompareCode(maybeOp.get, isCmp);
	if (isCmp) {
		prepareStatementDestination(active, evaluation, statement);
		immutable outReg = assignReturnReg(active);
		immutable ulong[5] words = [cmpCode, signedFlag, outReg, leftPhys.value, rightOff];
		immutable ran = emitOptionalWideHook(active, evaluation, statement, "wide_int_compare", words[]);
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	bool isBin;
	isBin = false;
	immutable binCode = wideIntBinaryCode(maybeOp.get, isBin);
	if (!isBin || rightPhys is null) return failEmit(evaluation, statement, "T-Optional: unsupported 128-bit binary operation", "use standard integer or bitwise operations");
	if (dstPhys is null) return doir.core.lowering.Lowered.done;
	immutable ulong[5] words = [binCode, signedFlag, dstPhys.value, leftPhys.value, rightPhys.value];
	return emitOptionalWideHook(active, evaluation, statement, "wide_int_binary", words[]);
}

private doir.core.lowering.Lowered tryEmitWideScalarPrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ref bool handled) {
	if (operands.length == 0 || !involvesWideScalar(evaluation, statement, operands)) return doir.core.lowering.Lowered.done;
	handled = true;
	if (path == "reinterpret_bits" || path == "stack.load" || path == "stack.store")
		return emitWideReinterpretOrStack(active, evaluation, statement, path, operands);
	if (path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert" || path == "would_overflow.truncate")
		return emitWideConvert(active, evaluation, statement, path, operands);
	return emitWideArithmeticOrQuery(active, evaluation, statement, path, operands);
}


// --- spills and parallel copies ----------------------------------------------

private doir.core.lowering.Lowered reloadOperandIfSpilled(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId operand) {
	if (findOverride(active, operand) !is null) return doir.core.lowering.Lowered.done;
	const phys = findAssignment(active, operand);
	if (phys is null || phys.kind != doir.core.components.lowering.PhysicalReg.Kind.spill)
		return doir.core.lowering.Lowered.done;
	immutable type = entityType(evaluation, operand);
	immutable regClass = doir.core.regalloc.registerClassOf(evaluation, type);
	immutable reg = takeScratch(active, regClass);
	immutable loaded = emitSpillOp(active, evaluation, site, "load_spill", type, reg, phys.value);
	if (loaded != doir.core.lowering.Lowered.done) return loaded;
	if (active.overrideCount < active.overrides.length)
		active.overrides[active.overrideCount++] = OperandOverride(operand, reg);
	return doir.core.lowering.Lowered.done;
}

private void prepareStatementDestination(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	immutable type = entityType(evaluation, statement);
	active.resultClass = doir.core.regalloc.registerClassOf(evaluation, type);
	const phys = findAssignment(active, statement);
	if (phys is null) return;
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register) {
		active.resultReg = phys.value;
		active.hasResultReg = true;
		return;
	}
	active.resultReg = pickOutputScratch(active, active.resultClass);
	active.resultSpillOffset = phys.value;
	active.hasResultReg = true;
	active.resultSpill = true;
}

private doir.core.lowering.Lowered finalizeStatementDestination(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement) {
	if (!active.resultSpill) return doir.core.lowering.Lowered.done;
	immutable type = entityType(evaluation, statement);
	return emitSpillOp(active, evaluation, statement, "store_spill", type, active.resultReg, active.resultSpillOffset);
}

private doir.core.lowering.Lowered emitSpillOp(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ecrs.registry.EntityId type, uint reg, uint offset) {
	ecrs.registry.EntityId hook = ecrs.registry.invalidEntity;
	if (active.frameAlignment > 8) {
		if (hookName == "load_spill") hook = findTargetHook(evaluation, active.key.target, "load_spill_aligned");
		else if (hookName == "store_spill") hook = findTargetHook(evaluation, active.key.target, "store_spill_aligned");
	}
	if (hook == ecrs.registry.invalidEntity) hook = findTargetHook(evaluation, active.key.target, hookName);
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

private doir.core.lowering.Lowered preCopyConflictingCallArgs(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] operands) {
	if (operands.length == 0) return doir.core.lowering.Lowered.done;
	CopyMove[maxMachineArguments] moves;
	ecrs.registry.EntityId[maxMachineArguments] moveEntities;
	size_t moveCount = 0;
	ArgSlotCounters counters;
	bool anyConflict = false;

	foreach (operand; operands) {
		const phys = findAssignment(active, operand);
		immutable type = entityType(evaluation, operand);
		immutable regClass = doir.core.regalloc.registerClassOf(evaluation, type);
		uint dstReg;
		dstReg = 0;
		if (!nextArgumentReg(active.profile, regClass, counters, dstReg)
			|| phys is null || phys.kind != doir.core.components.lowering.PhysicalReg.Kind.register)
			continue;
		if (isArgReg(active.profile, phys.value)) anyConflict = true;
		if (moveCount < moves.length) {
			moves[moveCount] = CopyMove(dstReg, phys.value, type, regClass);
			moveEntities[moveCount] = operand;
			++moveCount;
		}
	}
	if (!anyConflict || moveCount == 0) return doir.core.lowering.Lowered.done;
	immutable copied = emitParallelCopies(active, evaluation, site, moves[0 .. moveCount]);
	if (copied != doir.core.lowering.Lowered.done) return copied;
	foreach (i; 0 .. moveCount)
		if (active.overrideCount < active.overrides.length)
			active.overrides[active.overrideCount++] = OperandOverride(moveEntities[i], moves[i].targetReg);
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitParallelCopies(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, CopyMove[] pending) {
	CopyMove[maxMachineArguments] work;
	size_t count = 0;
	foreach (ref move; pending)
		if (move.targetReg != move.sourceReg && count < work.length) work[count++] = move;
	if (count == 0) return doir.core.lowering.Lowered.done;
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
			if (emitted != doir.core.lowering.Lowered.done) return emitted;
			continue;
		}
		immutable broken = work[0];
		immutable scratch = scratchReg(active.profile, broken.regClass, 0);
		immutable saved = emitRegCopy(active, evaluation, site, copyHook, broken.type, scratch, broken.sourceReg);
		if (saved != doir.core.lowering.Lowered.done) return saved;
		foreach (i; 0 .. count)
			if (work[i].sourceReg == broken.sourceReg) work[i].sourceReg = scratch;
	}
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitRegCopy(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId copyHook, ecrs.registry.EntityId type, uint targetReg, uint sourceReg) {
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

private doir.core.lowering.Lowered runHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType) {
	BodyRunner runner;
	runner.state = active.state;
	runner.evaluation = &evaluation;
	runner.target = active.key.target;
	scope(exit) fp.dynarray.free(runner.bindings);
	doir.core.components.semantics.Comptime ignored;
	return executeBody(runner, site, bodyEntity, arguments, resultType, 0, ignored);
}

// bounded: `maxMachineDepth`
private doir.core.lowering.Lowered executeBody(ref BodyRunner runner, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType, size_t depth, ref doir.core.components.semantics.Comptime outValue) {
	if (depth >= maxMachineDepth) {
		doir.core.evaluation.pending(*runner.evaluation, site, "machine emitter body exceeded maximum comptime call depth");
		return doir.core.lowering.Lowered.pending;
	}
	immutable mark = fp.dynarray.size(runner.bindings);
	scope(exit) cast(void) fp.dynarray.resize(runner.bindings, mark);
	immutable bound = bindMachineParams(runner, site, bodyEntity, arguments, resultType);
	if (bound != doir.core.lowering.Lowered.done) return bound;
	BodyYield yield;
	immutable ran = executeBlock(runner, bodyEntity, depth + 1, yield);
	if (ran != doir.core.lowering.Lowered.done) return ran;
	if (yield.yielded) outValue = yield.value;
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered bindMachineParams(ref BodyRunner runner, ecrs.registry.EntityId site, ecrs.registry.EntityId bodyEntity, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId resultType) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, bodyEntity);
	if (declared is null) return arguments.length == 0 ? doir.core.lowering.Lowered.done : failEmit(*evaluation, site, "L-Lower: emitter body has no function type", "declare the emitter with a function type");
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
				if (found.type != ecrs.registry.invalidEntity && found.type != parameter) solved = found.type;
			}
			break;
		}
		if (solved != ecrs.registry.invalidEntity) {
			if (!fp.dynarray.pushBack(runner.bindings, MachineBinding(parameter, typeBuiltin, doir.core.components.semantics.Comptime([solved], 0, doir.core.components.semantics.ComptimeKind.entity))))
				return refuseEmit(*evaluation);
		}
	}
	return doir.core.lowering.Lowered.done;
}

// bounded: `maxMachineDepth`
private doir.core.lowering.Lowered executeBlock(ref BodyRunner runner, ecrs.registry.EntityId blockEntity, size_t depth, ref BodyYield yield) {
	auto evaluation = runner.evaluation;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, blockEntity)) return doir.core.lowering.Lowered.failed;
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
		if (ran != doir.core.lowering.Lowered.done || yield.yielded) return ran;
	}
	return doir.core.lowering.Lowered.done;
}

// bounded: `maxMachineDepth`
private doir.core.lowering.Lowered executeLine(ref BodyRunner runner, ecrs.registry.EntityId line, size_t depth, ref BodyYield yield) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, line)) {
		immutable type = inferArgType(*evaluation, *folded, runnerLineType(runner, line));
		return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, *folded)) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
	}
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
	const inputsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	const rawArgs = inputsComp is null ? null : fp.dynarray.slice(inputsComp.related);
	if (rawArgs.length > maxMachineArguments)
		return failEmit(*evaluation, line, "L-Lower: machine body call passes more arguments than supported", "pass at most thirty-two arguments");

	char[256] pathBuf;
	const path = doir.core.folding.stdPath(*evaluation, callee, pathBuf);
	char[128] builtinBuf;
	const builtinName = path.length == 0 ? doir.core.profile.builtinPath(*evaluation, callee, builtinBuf) : null;
	if ((path == "meta.entity_of" || builtinName == "entity_of") && rawArgs.length == 1) {
		ecrs.registry.EntityId reflected = doir.core.types.through(*store, rawArgs[0]);
		if (const found = findRunnerBinding(runner, rawArgs[0])) {
			if (found.value.kind == doir.core.components.semantics.ComptimeKind.entity && found.value.entity != ecrs.registry.invalidEntity)
				reflected = found.value.entity;
		}
		return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, runnerLineType(runner, line), doir.core.components.semantics.Comptime([reflected], 0, doir.core.components.semantics.ComptimeKind.entity))) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
	}
	if (path == "meta.type_of" && rawArgs.length == 1) {
		const found = lookUpMachineOperand(runner, rawArgs[0]);
		if (!found.isNull && found.get.value.kind == doir.core.components.semantics.ComptimeKind.entity) {
			immutable resolved = entityType(*evaluation, found.get.value.entity);
			if (resolved != ecrs.registry.invalidEntity)
				return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, runnerLineType(runner, line), doir.core.components.semantics.Comptime([resolved], 0, doir.core.components.semantics.ComptimeKind.entity))) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
		}
	}
	if (fp.string.startsWith(path, "meta.types.") || fp.string.startsWith(path, "meta.numbers.")) {
		doir.core.components.semantics.Comptime fastResult;
		if (tryFastMetaQuery(runner, line, path, rawArgs, fastResult)) {
			immutable type = inferArgType(*evaluation, fastResult, runnerLineType(runner, line));
			return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, fastResult)) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
		}
	}

	doir.core.components.semantics.Comptime[maxMachineArguments] values;
	foreach (i, argument; rawArgs) {
		const found = lookUpMachineOperand(runner, argument);
		if (found.isNull) {
			doir.core.evaluation.pending(*evaluation, line, "machine body argument has no comptime binding");
			return doir.core.lowering.Lowered.pending;
		}
		values[i] = found.get.value;
	}
	immutable isReturnOp = path == "return" || (path.length == 0 && builtinName == "return");
	immutable isBlockResultOp = path == "block_result" || (path.length == 0 && builtinName == "block_result");
	if (isReturnOp || isBlockResultOp) {
		yield.yielded = true;
		yield.returned = isReturnOp;
		if (rawArgs.length == 1) yield.value = values[0];
		yield.type = runnerLineType(runner, line);
		return doir.core.lowering.Lowered.done;
	}
	if (path == "run_block" && rawArgs.length == 1) return spliceMachineBlock(runner, line, values[0].entity, depth, yield);
	if (path == "if" && rawArgs.length == 3 && values[0].kind == doir.core.components.semantics.ComptimeKind.integer)
		return spliceMachineBlock(runner, line, values[0].bits != 0 ? values[1].entity : values[2].entity, depth, yield);
	return executeMachineCall(runner, line, callee, path, values[0 .. rawArgs.length], depth);
}

// bounded: `maxMachineDepth`
private doir.core.lowering.Lowered spliceMachineBlock(ref BodyRunner runner, ecrs.registry.EntityId line, ecrs.registry.EntityId blockEntity, size_t depth, ref BodyYield outerYield) {
	if (depth >= maxMachineDepth) {
		doir.core.evaluation.pending(*runner.evaluation, line, "machine emitter block splicing exceeded maximum depth");
		return doir.core.lowering.Lowered.pending;
	}
	immutable mark = fp.dynarray.size(runner.bindings);
	BodyYield inner;
	immutable ran = executeBlock(runner, blockEntity, depth + 1, inner);
	cast(void) fp.dynarray.resize(runner.bindings, mark);
	if (ran != doir.core.lowering.Lowered.done || !inner.yielded) return ran;
	if (inner.returned) {
		outerYield = inner;
		return doir.core.lowering.Lowered.done;
	}
	immutable type = inferArgType(*runner.evaluation, inner.value, runnerLineType(runner, line));
	return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, inner.value)) ? doir.core.lowering.Lowered.done : refuseEmit(*runner.evaluation);
}

// bounded: `maxMachineDepth`
private doir.core.lowering.Lowered executeMachineCall(ref BodyRunner runner, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] stdName, const(doir.core.components.semantics.Comptime)[] values, size_t depth) {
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
				return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, foldedValue)) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
			case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed:
				return doir.core.lowering.Lowered.failed;
			case doir.core.folding.Folding.pending:
				if (!doir.core.evaluation.hasBody(*store, callee)) return doir.core.lowering.Lowered.pending;
				if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, callee)) return doir.core.lowering.Lowered.failed;
				evaluation.pendingAt = ecrs.registry.invalidEntity;
				break;
		}
	}
	doir.core.components.semantics.Comptime calledValue;
	immutable ran = executeBody(runner, line, callee, values, runnerLineType(runner, line), depth, calledValue);
	if (ran != doir.core.lowering.Lowered.done) return ran;
	immutable type = inferArgType(*evaluation, calledValue, runnerLineType(runner, line));
	return fp.dynarray.pushBack(runner.bindings, MachineBinding(line, type, calledValue)) ? doir.core.lowering.Lowered.done : refuseEmit(*evaluation);
}

// Fast-path direct ECRS read inside `BodyRunner` for pure Level-1 `meta.types.*` and `meta.numbers.*` queries (`AT-Core`).
private bool tryFastMetaQuery(ref BodyRunner runner, ecrs.registry.EntityId line, const(char)[] path, const(ecrs.registry.EntityId)[] rawArgs, ref doir.core.components.semantics.Comptime outValue) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (rawArgs.length == 0) return false;
	const first = lookUpMachineOperand(runner, rawArgs[0]);
	if (first.isNull || first.get.value.kind != doir.core.components.semantics.ComptimeKind.entity) return false;
	immutable target = doir.core.types.demandThrough(*evaluation, first.get.value.entity);
	if (target == ecrs.registry.invalidEntity) return false;
	immutable resultType = runnerLineType(runner, line);
	if (path == "meta.types.size_bits" || path == "meta.types.align_bits" || path == "meta.types.stride_bits") {
		immutable layout = doir.core.types.layoutOf(*evaluation, target, doir.core.positions.end);
		if (layout.isNull) return false;
		ulong bits = doir.core.types.stride(layout.get);
		if (path == "meta.types.size_bits") bits = layout.get.size;
		else if (path == "meta.types.align_bits") bits = layout.get.alignment;
		outValue = doir.core.components.semantics.Comptime([resultType], bits, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	if (path == "meta.types.pointed_to_type" || path == "meta.types.is_vector" || path == "meta.types.vector_lane_count") {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, target);
		if (path == "meta.types.is_vector") {
			immutable matched = pointer !is null && pointer.kind == doir.core.components.types.PointerKind.vector;
			outValue = doir.core.components.semantics.Comptime([resultType], matched ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
			return true;
		}
		if (pointer is null) return false;
		if (path == "meta.types.pointed_to_type")
			outValue = doir.core.components.semantics.Comptime([pointer.pointee], 0, doir.core.components.semantics.ComptimeKind.entity);
		else
			outValue = doir.core.components.semantics.Comptime([resultType], pointer.elementCount, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	if (path == "meta.types.field_offset_bits" && rawArgs.length == 2) {
		const second = lookUpMachineOperand(runner, rawArgs[1]);
		if (second.isNull || second.get.value.kind != doir.core.components.semantics.ComptimeKind.entity) return false;
		immutable offset = doir.core.types.fieldOffsetOf(*evaluation, target, second.get.value.entity, doir.core.positions.end);
		if (offset.isNull) return false;
		outValue = doir.core.components.semantics.Comptime([resultType], offset.get, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	if (path == "meta.numbers.is_float" || path == "meta.numbers.is_bfloat" || path == "meta.numbers.is_extended_float" || path == "meta.numbers.is_signed" || path == "meta.types.is_complex") {
		immutable flags = doir.core.types.flagsAt(*evaluation, target, doir.core.positions.end);
		ulong bit = doir.core.components.ast.Flags.Signed;
		if (path == "meta.numbers.is_float") bit = doir.core.components.ast.Flags.Float;
		else if (path == "meta.numbers.is_bfloat") bit = doir.core.components.ast.Flags.BFloat;
		else if (path == "meta.numbers.is_extended_float") bit = doir.core.components.ast.Flags.ExtendedFloat;
		else if (path == "meta.types.is_complex") bit = doir.core.components.ast.Flags.Complex;
		outValue = doir.core.components.semantics.Comptime([resultType], (flags & bit) != 0 ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	return false;
}


// --- assembler fold helpers --------------------------------------------------

private doir.core.host.HookResult foldReturnRegister(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length == 1 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity && !active.hasResultReg)
		active.resultClass = doir.core.regalloc.registerClassOf(evaluation, given[0].entity);
	immutable reg = assignReturnReg(active);
	return numberResult(evaluation, call, reg, result);
}

private doir.core.host.HookResult foldRegisterFor(ref EmitCore, ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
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
	const phys = findAssignment(active, target);
	if (phys is null) {
		immutable through = doir.core.types.through(*evaluation.store, target);
		if (const overThrough = findOverride(active, through))
			return numberResult(evaluation, call, overThrough.register, result);
		const physThrough = findAssignment(active, through);
		if (physThrough is null) {
			if (active.standalone !is null) {
				const constant = doir.core.folding.valueOf(evaluation, target);
				if (!constant.isNull)
					return materializeConstantInScratch(active, evaluation, call, typeEntity, constant.get, result);
				immutable isAlwaysComptime = typeEntity != ecrs.registry.invalidEntity
					&& (doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
				if (target == ecrs.registry.invalidEntity || isAlwaysComptime)
					return materializeConstantInScratch(active, evaluation, call, typeEntity, given[1], result);
			}
			return failHook(evaluation, call, "REG-Phys: `register_for` found no physical register for this value", "ensure the value has a runtime definition in this function");
		}
		return resolvePhysicalForRead(active, evaluation, call, through, *physThrough, result);
	}
	return resolvePhysicalForRead(active, evaluation, call, target, *phys, result);
}

private doir.core.host.HookResult materializeConstantInScratch(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId typeEntity, doir.core.components.semantics.Comptime constant, ref doir.core.components.semantics.Comptime result) {
	if (constant.kind == doir.core.components.semantics.ComptimeKind.vector)
		return materializeVectorInScratch(active, evaluation, call, constant, result);
	ulong bits = constant.bits;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.entity) {
		bits = constant.entity;
	} else if (constant.kind == doir.core.components.semantics.ComptimeKind.coreAttribute) {
		bits = cast(ulong) constant.entity | ((constant.bits & 0xFFFF_FFFFUL) << 32);
	} else if (constant.kind == doir.core.components.semantics.ComptimeKind.staticPointer && active.standalone is null) {
		const dispatch = resolveStaticAddressDispatch(evaluation, active.state !is null ? active.state.emission : null, active.key.target, constant.entity);
		if (dispatch.hook == ecrs.registry.invalidEntity && dispatch.required)
			return failHook(evaluation, call, dispatch.errorMessage, dispatch.errorHint);
		if (dispatch.hook != ecrs.registry.invalidEntity) {
			immutable scratch = takeScratchClamped(active, doir.core.regalloc.RegisterClass.general);
			doir.core.components.semantics.Comptime[2] hookArgs = [
				doir.core.components.semantics.Comptime([constant.entity], 0, doir.core.components.semantics.ComptimeKind.entity),
				doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], scratch, doir.core.components.semantics.ComptimeKind.integer),
			];
			immutable ran = runHook(active, evaluation, call, dispatch.hook, hookArgs[], ecrs.registry.invalidEntity);
			if (ran != doir.core.lowering.Lowered.done) return doir.core.host.HookResult.failed;
			if (applyStaticAddressOffset(active, evaluation, call, scratch, constant.bits) != doir.core.lowering.Lowered.done)
				return doir.core.host.HookResult.failed;
			result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], scratch, doir.core.components.semantics.ComptimeKind.integer);
			return doir.core.host.HookResult.done;
		}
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
	immutable regClass = doir.core.regalloc.registerClassOf(evaluation, resolvedType);
	immutable scratch = takeScratchClamped(active, regClass);
	immutable savedHas = active.hasResultReg;
	immutable savedReg = active.resultReg;
	immutable savedClass = active.resultClass;
	active.hasResultReg = true;
	active.resultReg = scratch;
	active.resultClass = regClass;
	scope(exit) {
		active.hasResultReg = savedHas;
		active.resultReg = savedReg;
		active.resultClass = savedClass;
	}
	immutable isFloat = regClass == doir.core.regalloc.RegisterClass.floating;
	doir.core.components.semantics.Comptime[1] valueArguments = [
		doir.core.components.semantics.Comptime([resolvedType], bits, isFloat ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = runHook(active, evaluation, call, bodyEntity, valueArguments[], resolvedType);
	if (ran != doir.core.lowering.Lowered.done) return doir.core.host.HookResult.failed;
	return numberResult(evaluation, call, scratch, result);
}

private doir.core.host.HookResult resolvePhysicalForRead(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId entity, doir.core.components.lowering.PhysicalReg phys, ref doir.core.components.semantics.Comptime result) {
	if (phys.kind == doir.core.components.lowering.PhysicalReg.Kind.register)
		return numberResult(evaluation, call, phys.value, result);
	if (!active.inCallMarshal)
		return failHook(evaluation, call, "REG-Phys: spilled value was not materialized into a scratch register before `register_for`", "ensure the machine declares scratch registers and spill hooks");
	immutable type = entityType(evaluation, entity);
	immutable regClass = doir.core.regalloc.registerClassOf(evaluation, type);
	immutable scratch = scratchReg(active.profile, regClass, 0);
	immutable loaded = emitSpillOp(active, evaluation, call, "load_spill", type, scratch, phys.value);
	if (loaded != doir.core.lowering.Lowered.done) return doir.core.host.HookResult.failed;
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
	if (active.state !is null && doir.core.evaluation.hasBody(*evaluation.store, entity)) {
		FunctionKey addrKey;
		addrKey.routine = entity;
		addrKey.target = active.key.target;
		addrKey.targetIndex = active.key.targetIndex;
		if (const slot = ensureSlot(*active.state, evaluation, addrKey))
			return numberResult(evaluation, call, cast(ulong) slot.slot << 16, result);
	}
	return failHook(evaluation, call, "B-Label: this entity names no label or function in the active emission unit", "pass a label from `std.place_label()` or a direct callee");
}

private doir.core.host.HookResult foldCalleeSavedAt(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].bits >= active.calleeSavedCount)
		return failHook(evaluation, call, "REG-Phys: `callee_saved_at` index is out of range", "pass an index below `compiler.assembler.callee_saved_count(function)`");
	return numberResult(evaluation, call, active.calleeSavedRegs[cast(size_t) given[1].bits], result);
}

private doir.core.host.HookResult foldStackOffset(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ref doir.core.components.semantics.Comptime result) {
	if (const stackOff = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.StackOffset)(*evaluation.store, active.currentStatement, active.key.targetIndex))
		return numberResult(evaluation, call, cast(ulong) stackOff.offset, result);
	if (active.allocation !is null) {
		foreach (ref slot; fp.dynarray.slice(active.allocation.stackAllocations))
			if (slot.statement == active.currentStatement)
				return numberResult(evaluation, call, slot.offset, result);
	}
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

private const(doir.core.lowering.CalleeReference)* findCalleeReference(ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	foreach (ref item; fp.dynarray.slice(lowered.callees))
		if (item.callSite == statement) return &item;
	return null;
}


/// Builds a `FunctionKey` for direct callee reference `calleeRef` on `target`.
///
/// Params:
///   lowered = Caller lowered function owning `calleeKeys`.
///   calleeRef = Direct callee reference inside `lowered.callees`.
///   target = Target backend root entity.
///   targetIndex = Per-target component index.
///   key = Output `FunctionKey`.
///
/// Returns: True if the specialization fits within `maxSpecializationKeys`.
/// Examples:
/// ---
/// static import doir.core.lowering;
/// doir.core.lowering.LoweredFunction lowered;
/// doir.core.lowering.CalleeReference calleeRef;
/// FunctionKey key;
/// assert(buildCalleeKey(lowered, calleeRef, 0, 0, key));
/// ---
bool buildCalleeKey(ref const doir.core.lowering.LoweredFunction lowered, ref const doir.core.lowering.CalleeReference calleeRef, ecrs.registry.EntityId target, size_t targetIndex, ref FunctionKey key) {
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

/// Returns or allocates the stable 1-based `LabelSlot` and entry symbol entity for `key`.
///
/// Params:
///   state = Standalone emit state owning `labelSlots`.
///   evaluation = Active evaluation owning the store.
///   key = Function specialization key.
///
/// Returns: Pointer to the `LabelSlot`, or null on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitCore state;
/// scope(exit) free(state);
/// FunctionKey key;
/// key.routine = ecrs.context.addEntity(store);
/// assert(ensureSlot(state, evaluation, key) !is null);
/// ---
const(LabelSlot)* ensureSlot(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation, ref const FunctionKey key) {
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
	uint perTargetCount = 0;
	foreach (ref item; fp.dynarray.slice(state.labelSlots))
		if (item.key.target == key.target) ++perTargetCount;
	immutable nextSlot = perTargetCount + 1;
	if (!fp.dynarray.pushBack(state.labelSlots, LabelSlot([sym], key, nextSlot))) return null;
	return &state.labelSlots[fp.dynarray.size(state.labelSlots) - 1];
}

private void resolveFrameLayout(ref ActiveFunction active, ref const doir.core.evaluation.Evaluation evaluation) {
	active.calleeSavedCount = 0;
	active.frameSize = active.allocation !is null ? active.allocation.stackFrameBytes : 0;
	active.frameAlignment = (active.allocation !is null && active.allocation.stackFrameAlignment != 0) ? active.allocation.stackFrameAlignment : 16;
	const layout = active.lowered !is null
		? doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(*evaluation.store, active.lowered.root, active.key.targetIndex)
		: null;
	const effective = layout !is null ? layout
		: doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(*evaluation.store, active.key.routine, active.key.targetIndex);
	if (effective !is null) {
		active.frameSize = effective.frameSize;
		active.frameAlignment = effective.frameAlignment != 0 ? effective.frameAlignment : 16;
		if (effective.calleeSavedCount <= doir.core.components.lowering.maxCalleeSavedRegisters) {
			foreach (i; 0 .. effective.calleeSavedCount)
				active.calleeSavedRegs[active.calleeSavedCount++] = effective.calleeSaved[i];
			return;
		}
	}
	if (active.allocation is null) return;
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

private ulong contributionSectionSize(ref const doir.core.emission.Contribution contribution, size_t section) {
	foreach (ref part; fp.dynarray.slice(contribution.sections))
		if (part.section == section) return fp.dynarray.size(part.bytes);
	return 0;
}

private size_t findTargetCodeSection(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.emission.Emission emission, ecrs.registry.EntityId target) {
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

private ulong targetByteOrderInBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockRoot, ref bool found) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, blockRoot);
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
			if (!foundValue.isNull && foundValue.get.kind == doir.core.components.semantics.ComptimeKind.integer) {
				found = true;
				return foundValue.get.bits;
			}
		}
	}
	return 0;
}

private ulong targetByteOrder(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	if (target == ecrs.registry.invalidEntity || evaluation.strings is null) return 0;
	bool found = false;
	immutable direct = targetByteOrderInBlock(evaluation, target, found);
	if (found) return direct;
	immutable targetLvl = doir.core.evaluation.levelOf(evaluation, target);
	if (targetLvl == fp.pointer.notFound) return 0;
	foreach (i, root; fp.dynarray.slice(evaluation.levels)) {
		if (i == targetLvl || root == target || !doir.core.evaluation.sees(evaluation, targetLvl, i)) continue;
		immutable below = targetByteOrderInBlock(evaluation, root, found);
		if (found) return below;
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

private bool resolveLocalLabelRelocations(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Contribution contribution) {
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
		if (!label.placed) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: intra-function jump targets an unplaced label", "place the label with `std.place_label`");
			return false;
		}
		if (label.section != reloc.section) {
			if (!doir.core.emission.recordLocalLabel(contribution, reloc.target, label.section, label.byteOffset)) {
				evaluation.refused = true;
				return false;
			}
			relocs[kept++] = reloc;
			continue;
		}
		if (cast(ulong) reloc.kind >= doir.core.emission.firstTargetRelocationKind) {
			if (!patchLocalTargetReloc(active, evaluation, contribution, reloc, label.byteOffset))
				return false;
			continue;
		}
		if (reloc.kind != doir.core.emission.RelocationKind.pcRelative32) {
			cast(void) failEmit(evaluation, reloc.site, "O-Reloc: intra-function label relocation must use `pc_relative_32` or a target kind >= 64", "use `compiler.relocations.pc_relative_32` or define `compiler_impl.apply_relocation`");
			return false;
		}
		if (!patchLocalDisp32(evaluation, contribution, reloc, label.byteOffset, bigEndian)) return false;
	}
	cast(void) fp.dynarray.resize(contribution.relocations, kept);
	return true;
}

private bool patchLocalTargetReloc(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Contribution contribution, ref const doir.core.emission.Relocation reloc, ulong targetOffset) @trusted {
	if (active.state is null || active.state.emission is null) return false;
	foreach (ref part; fp.dynarray.slice(contribution.sections)) {
		if (part.section != reloc.section) continue;
		auto buffer = fp.dynarray.slice(part.bytes);
		immutable outcome = applyTargetRelocation(*active.state, evaluation, *active.state.emission, active.key.target, reloc.site, reloc.section, reloc.offset, cast(ulong) reloc.kind, targetOffset, reloc.offset, reloc.addend, buffer.ptr, buffer.length);
		if (outcome == doir.core.emission.TargetRelocationOutcome.resolved) return true;
		if (outcome == doir.core.emission.TargetRelocationOutcome.failed) return false;
		cast(void) failEmit(evaluation, reloc.site, "O-Reloc: intra-function target relocation was not resolved by `compiler_impl.apply_relocation`", "implement `compiler_impl.apply_relocation` returning `1` for local target relocation kinds >= 64");
		return false;
	}
	cast(void) failEmit(evaluation, reloc.site, "O-Reloc: local label relocation section has no contribution bytes", "emit placeholder bytes before calling `compiler.relocate`");
	return false;
}

private bool patchLocalDisp32(ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Contribution contribution, ref const doir.core.emission.Relocation reloc, ulong targetOffset, bool bigEndian) {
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
	active.usedVectorScratch = 0;
	active.resultReg = 0;
	active.resultSpillOffset = 0;
	active.resultClass = doir.core.regalloc.RegisterClass.general;
	active.hasResultReg = false;
	active.resultSpill = false;
}

private const(OperandOverride)* findOverride(ref const ActiveFunction active, ecrs.registry.EntityId entity) {
	foreach (i; 0 .. active.overrideCount)
		if (active.overrides[i].entity == entity) return &active.overrides[i];
	return null;
}

private const(doir.core.components.lowering.PhysicalReg)* findAssignment(ref const ActiveFunction active, ecrs.registry.EntityId entity) {
	if (active.store !is null) {
		if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*active.store, entity, active.key.targetIndex))
			return phys;
	}
	if (active.allocation !is null) {
		foreach (ref item; fp.dynarray.slice(active.allocation.assignments))
			if (item.entity == entity) return &item.physicalReg;
	}
	return null;
}

private const(uint)[] argBank(ref const doir.core.regalloc.RegisterProfile profile, doir.core.regalloc.RegisterClass regClass) {
	final switch (regClass) {
		case doir.core.regalloc.RegisterClass.general: return profile.generalArgRegs;
		case doir.core.regalloc.RegisterClass.floating: return profile.floatArgRegs.length != 0 ? profile.floatArgRegs : profile.generalArgRegs;
		case doir.core.regalloc.RegisterClass.vector:
			if (profile.vectorArgRegs.length != 0) return profile.vectorArgRegs;
			return profile.floatArgRegs.length != 0 ? profile.floatArgRegs : profile.generalArgRegs;
	}
}

private bool nextArgumentReg(ref const doir.core.regalloc.RegisterProfile profile, doir.core.regalloc.RegisterClass regClass, ref ArgSlotCounters counters, ref uint argReg) {
	if (regClass == doir.core.regalloc.RegisterClass.vector && !profile.vectorSharesFloatBank) {
		const bank = argBank(profile, doir.core.regalloc.RegisterClass.vector);
		if (counters.vectorIndex >= bank.length) return false;
		argReg = bank[counters.vectorIndex++];
		return true;
	}
	if (profile.unifiedArgSlots) {
		const bank = argBank(profile, regClass);
		immutable slot = counters.unifiedIndex++;
		if (slot >= bank.length) return false;
		argReg = bank[slot];
		return true;
	}
	if (regClass == doir.core.regalloc.RegisterClass.floating || regClass == doir.core.regalloc.RegisterClass.vector) {
		const bank = argBank(profile, regClass);
		immutable slot = counters.floatIndex++;
		if (slot >= bank.length) return false;
		argReg = bank[slot];
		return true;
	}
	immutable slot = counters.generalIndex++;
	if (slot >= profile.generalArgRegs.length) return false;
	argReg = profile.generalArgRegs[slot];
	return true;
}

private const(uint)[] scratchBank(ref const doir.core.regalloc.RegisterProfile profile, doir.core.regalloc.RegisterClass regClass) {
	final switch (regClass) {
		case doir.core.regalloc.RegisterClass.general: return profile.generalScratchRegs;
		case doir.core.regalloc.RegisterClass.floating:
			return profile.floatScratchRegs.length != 0 ? profile.floatScratchRegs : profile.generalScratchRegs;
		case doir.core.regalloc.RegisterClass.vector:
			if (profile.vectorScratchRegs.length != 0) return profile.vectorScratchRegs;
			return profile.floatScratchRegs.length != 0 ? profile.floatScratchRegs : profile.generalScratchRegs;
	}
}

private uint scratchReg(ref const doir.core.regalloc.RegisterProfile profile, doir.core.regalloc.RegisterClass regClass, size_t index) {
	const bank = scratchBank(profile, regClass);
	if (bank.length != 0) return bank[index < bank.length ? index : 0];
	final switch (regClass) {
		case doir.core.regalloc.RegisterClass.general:
			return profile.generalRegs.length != 0 ? profile.generalRegs[$ - 1] : 0;
		case doir.core.regalloc.RegisterClass.floating:
			const fpool = profile.floatRegs.length != 0 ? profile.floatRegs : profile.generalRegs;
			return fpool.length != 0 ? fpool[$ - 1] : 0;
		case doir.core.regalloc.RegisterClass.vector:
			const vpool = profile.vectorRegs.length != 0 ? profile.vectorRegs : (profile.floatRegs.length != 0 ? profile.floatRegs : profile.generalRegs);
			return vpool.length != 0 ? vpool[$ - 1] : 0;
	}
}

private uint takeScratch(ref ActiveFunction active, doir.core.regalloc.RegisterClass regClass) {
	if (regClass == doir.core.regalloc.RegisterClass.vector && !active.profile.vectorSharesFloatBank && active.profile.vectorScratchRegs.length != 0)
		return scratchReg(active.profile, regClass, active.usedVectorScratch++);
	if ((regClass == doir.core.regalloc.RegisterClass.floating || regClass == doir.core.regalloc.RegisterClass.vector) && active.profile.floatScratchRegs.length != 0)
		return scratchReg(active.profile, regClass, active.usedFloatScratch++);
	return scratchReg(active.profile, doir.core.regalloc.RegisterClass.general, active.usedGenScratch++);
}

private uint takeScratchClamped(ref ActiveFunction active, doir.core.regalloc.RegisterClass regClass) {
	if (regClass == doir.core.regalloc.RegisterClass.vector && !active.profile.vectorSharesFloatBank && active.profile.vectorScratchRegs.length != 0) {
		immutable reg = scratchReg(active.profile, regClass, active.usedVectorScratch);
		if (active.usedVectorScratch + 1 < active.profile.vectorScratchRegs.length) ++active.usedVectorScratch;
		return reg;
	}
	if ((regClass == doir.core.regalloc.RegisterClass.floating || regClass == doir.core.regalloc.RegisterClass.vector) && active.profile.floatScratchRegs.length != 0) {
		immutable reg = scratchReg(active.profile, regClass, active.usedFloatScratch);
		if (active.usedFloatScratch + 1 < active.profile.floatScratchRegs.length) ++active.usedFloatScratch;
		return reg;
	}
	immutable reg = scratchReg(active.profile, doir.core.regalloc.RegisterClass.general, active.usedGenScratch);
	if (active.usedGenScratch + 1 < active.profile.generalScratchRegs.length) ++active.usedGenScratch;
	return reg;
}

private uint pickOutputScratch(ref ActiveFunction active, doir.core.regalloc.RegisterClass regClass) {
	const bank = scratchBank(active.profile, regClass);
	size_t used = active.usedGenScratch;
	if (regClass == doir.core.regalloc.RegisterClass.vector && !active.profile.vectorSharesFloatBank && active.profile.vectorScratchRegs.length != 0)
		used = active.usedVectorScratch;
	else if ((regClass == doir.core.regalloc.RegisterClass.floating || regClass == doir.core.regalloc.RegisterClass.vector) && active.profile.floatScratchRegs.length != 0)
		used = active.usedFloatScratch;
	if (bank.length == 0) return scratchReg(active.profile, regClass, 0);
	return used < bank.length ? bank[used] : bank[0];
}

private uint assignReturnReg(ref ActiveFunction active) {
	if (active.hasResultReg) return active.resultReg;
	active.resultReg = pickOutputScratch(active, active.resultClass);
	active.hasResultReg = true;
	active.resultSpill = false;
	return active.resultReg;
}

private void unpackVectorConstantHalves(ref const doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime constant, ref ulong lowWord, ref ulong highWord) {
	lowWord = 0;
	highWord = 0;
	if (constant.kind != doir.core.components.semantics.ComptimeKind.vector || evaluation.strings is null) return;
	const raw = cast(const(ubyte)[]) doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) constant.bits));
	immutable lowLimit = raw.length < 8 ? raw.length : 8;
	foreach (i; 0 .. lowLimit)
		lowWord |= cast(ulong) raw[i] << (i * 8);
	immutable highLimit = raw.length < 16 ? raw.length : 16;
	foreach (i; 8 .. highLimit)
		highWord |= cast(ulong) raw[i] << ((i - 8) * 8);
}

private doir.core.lowering.Lowered emitComptimeVectorToRuntime(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref const doir.core.components.semantics.Comptime constant) {
	immutable hook = findTargetHook(evaluation, active.key.target, "load_vector_constant");
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "SIMD-Vector: target has no `compiler_impl.load_vector_constant` hook", "implement `compiler_impl.load_vector_constant` on the target architecture");
	ulong lowWord, highWord;
	lowWord = 0;
	highWord = 0;
	unpackVectorConstantHalves(evaluation, constant, lowWord, highWord);
	prepareStatementDestination(active, evaluation, statement);
	immutable outReg = assignReturnReg(active);
	doir.core.components.semantics.Comptime[3] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], outReg, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], lowWord, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], highWord, doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = runHook(active, evaluation, statement, hook, hookArgs[], ecrs.registry.invalidEntity);
	return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
}

private doir.core.host.HookResult materializeVectorInScratch(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ref const doir.core.components.semantics.Comptime constant, ref doir.core.components.semantics.Comptime result) {
	immutable hook = findTargetHook(evaluation, active.key.target, "load_vector_constant");
	if (hook == ecrs.registry.invalidEntity)
		return failHook(evaluation, call, "SIMD-Vector: target has no `compiler_impl.load_vector_constant` hook", "implement `compiler_impl.load_vector_constant` on the target architecture");
	ulong lowWord, highWord;
	lowWord = 0;
	highWord = 0;
	unpackVectorConstantHalves(evaluation, constant, lowWord, highWord);
	immutable scratch = takeScratchClamped(active, doir.core.regalloc.RegisterClass.vector);
	doir.core.components.semantics.Comptime[3] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], scratch, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], lowWord, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], highWord, doir.core.components.semantics.ComptimeKind.integer),
	];
	immutable ran = runHook(active, evaluation, call, hook, hookArgs[], ecrs.registry.invalidEntity);
	if (ran != doir.core.lowering.Lowered.done) return doir.core.host.HookResult.failed;
	return numberResult(evaluation, call, scratch, result);
}

private bool sameRegisterBank(const(uint)[] left, const(uint)[] right) {
	if (left.length != right.length) return false;
	foreach (i, value; left)
		if (right[i] != value) return false;
	return true;
}

private bool isArgReg(ref const doir.core.regalloc.RegisterProfile profile, uint reg) {
	foreach (candidate; profile.generalArgRegs) {
		if (candidate == reg) return true;
	}
	foreach (candidate; profile.floatArgRegs) {
		if (candidate == reg) return true;
	}
	foreach (candidate; profile.vectorArgRegs) {
		if (candidate == reg) return true;
	}
	return false;
}

private ecrs.registry.EntityId entityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	return declared is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, declared.type);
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
	immutable isTypedValue = value.kind == doir.core.components.semantics.ComptimeKind.integer
		|| value.kind == doir.core.components.semantics.ComptimeKind.float_
		|| value.kind == doir.core.components.semantics.ComptimeKind.vector;
	if (isTypedValue && value.entity != ecrs.registry.invalidEntity) return doir.core.types.through(*evaluation.store, value.entity);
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
	return findTargetPathWithBelow(evaluation, target, segments[0 .. count]);
}

// Searches `target` first, then any lower helper/architecture level visible beneath `target` (`T-Device`).
private ecrs.registry.EntityId findTargetPathWithBelow(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char[])[] segments) {
	immutable direct = findTargetPath(evaluation, target, segments);
	if (direct != ecrs.registry.invalidEntity) return direct;
	immutable targetLvl = doir.core.evaluation.levelOf(evaluation, target);
	if (targetLvl == fp.pointer.notFound) return ecrs.registry.invalidEntity;
	const levels = fp.dynarray.slice(evaluation.levels);
	foreach (i, root; levels) {
		if (i == targetLvl || root == target) continue;
		if (!doir.core.evaluation.sees(evaluation, targetLvl, i)) continue;
		immutable found = findTargetPath(evaluation, root, segments);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

/// Looks up `compiler_impl.<name>` inside backend namespace `target` (or a shared `T-Device` level below it), or returns `invalidEntity`.
///
/// Params:
///   evaluation = Active evaluation holding the store and strings.
///   target = Backend namespace root entity.
///   name = Hook name below `compiler_impl`.
///
/// Returns: Hook entity id, or `ecrs.registry.invalidEntity`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(findTargetHook(evaluation, ecrs.registry.invalidEntity, "prologue") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findTargetHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, string name) {
	const(char[])[2] path = ["compiler_impl", name];
	return findTargetPathWithBelow(evaluation, target, path[]);
}

/// Looks up `compiler_impl.bridges.<peerName>.call` inside backend namespace `target` (or a shared level below it) (`T-Bridge`).
///
/// Params:
///   evaluation = Active evaluation holding the store and strings.
///   target = Caller backend namespace root entity.
///   peerName = Declaration name of the callee's target (e.g. `"b"`, `"spirv"`).
///
/// Returns: Bridge call hook entity id, or `ecrs.registry.invalidEntity`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(findTargetBridgeCall(evaluation, ecrs.registry.invalidEntity, "b") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findTargetBridgeCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] peerName) {
	const(char[])[4] path = ["compiler_impl", "bridges", peerName, "call"];
	return findTargetPathWithBelow(evaluation, target, path[]);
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

private doir.core.lowering.Lowered failEmit(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, sourceSite(evaluation, site), diagnose.Kind.error, message, hint);
	return doir.core.lowering.Lowered.failed;
}

private doir.core.lowering.Lowered refuseEmit(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return doir.core.lowering.Lowered.failed;
}


// --- tests -------------------------------------------------------------------

@system unittest { // standalone emission keys satisfy E-Remap
	static assert(ecrs.registry.hasRemapEntities!SpecializationEntry, "SpecializationEntry implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!FunctionKey, "FunctionKey implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!LabelSlot, "LabelSlot implements remapEntities");
}
