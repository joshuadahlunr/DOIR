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
static import doir.core.attributes;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.emission;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.jit;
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
enum size_t maxSpecializationKeys = 32;

/// High bit set on 32-bit local label numbers so function entry slots (`1 .. 0x7FFF_FFFF`) and local labels (`0x8000_0001 .. 0xFFFF_FFFF`) stay disjoint and fit in 32-bit Mizu immediates.
private enum ulong localLabelFlag = 0x8000_0000UL;

/// Maximum nesting depth of machine emitter bodies and helper calls (`REC-Bound`).
enum size_t maxMachineDepth = 512;

/// Maximum runtime arguments bound in one machine emitter call or parallel-copy group.
enum size_t maxMachineArguments = 64;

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
	fp.dynarray.DynamicArray!(doir.core.regalloc.RegisterAlias) aliases; /// Declared physical register alias pairs.
	doir.core.regalloc.OwnedRegisterProfile profile; /// Built register profile for this target.
	bool unifiedArgSlots = false; /// True when the ABI declares shared positional GPR/float argument slots.
	bool built = false; /// True once `profile` reflects `ranges` and `aliases`.
}

/// Stable 1-based slot number and symbol entity assigned to a `FunctionKey` so label numbers and relocation targets stay deterministic across edits.
struct LabelSlot {
	mixin ecrs.relation.Relates!"symbol" SymbolRel;
	FunctionKey key; /// Function specialization key.
	uint slot = 0; /// Stable 1-based slot id; entry label is `slot` (bit 31 clear, up to 2^31 - 1 functions).
	uint localLabelBase = 0; /// Base offset inside the 31-bit local-label space for deterministic incremental re-emission.
	uint localLabelCapacity = 0; /// Reserved contiguous local-label slots starting at `localLabelBase`.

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
	EncoderRuntime* encoder = null; /// Lazy baked-in Mizu JIT compiling monomorphic `.doir` machine encoders; owned.
	uint nextLocalLabel = 0; /// Monotonic allocator cursor inside the 31-bit local-label space.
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
		fp.dynarray.free(item.aliases);
		doir.core.regalloc.free(item.profile);
	}
	fp.dynarray.free(state.targets);
	fp.dynarray.free(state.labelSlots);
	invalidateEncoders(state);
	state.active = null;
	state.emission = null;
	state.nextLocalLabel = 0;
}

/// Drops any cached Mizu-compiled machine encoder functions held by `state`, forcing subsequent emissions to recompile edited backend bodies cleanly.
///
/// Params:
///   state = Standalone emit state whose encoder cache should be cleared.
/// Examples:
/// ---
/// EmitCore state;
/// invalidateEncoders(state);
/// assert(state.encoder is null);
/// ---
void invalidateEncoders(ref EmitCore state) @trusted {
	if (state.encoder is null) return;
	state.encoder.jit.evaluation = null;
	doir.core.jit.free(state.encoder.jit);
	fp.dynarray.free(state.encoder.table);
	cast(void) fp.pointer.allocator(state.encoder, 0);
	state.encoder = null;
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
	if (!fp.dynarray.pushBack(state.targets, created)) return false;
	return true;
}

/// Records one physical hardware register alias pair (`first` overlaps `second`) for backend level root `target` (`REG-Phys`).
///
/// Params:
///   state = Build emit state.
///   target = Backend level root entity that declared the alias.
///   first = First physical register id.
///   second = Overlapping physical register id.
///
/// Returns: False on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// EmitCore state;
/// scope(exit) free(state);
/// assert(addRegisterAlias(state, ecrs.registry.EntityId(5), 0, 32));
/// assert(targetProfile(state, ecrs.registry.EntityId(5)) !is null);
/// ---
bool addRegisterAlias(ref EmitCore state, ecrs.registry.EntityId target, uint first, uint second) {
	if (first == second) return true;
	foreach (ref item; fp.dynarray.slice(state.targets)) {
		if (item.target != target) continue;
		item.built = false;
		return fp.dynarray.pushBack(item.aliases, doir.core.regalloc.RegisterAlias(first, second));
	}
	TargetProfile created;
	created.target = target;
	if (!fp.dynarray.pushBack(created.aliases, doir.core.regalloc.RegisterAlias(first, second)))
		return false;
	if (!fp.dynarray.pushBack(state.targets, created)) return false;
	return true;
}

/// Marks `target` as using shared positional integer/float argument slots (`compiler.assembler.unified_argument_slots`).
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

/// Resolves `abiNamespace`'s registered `RegisterProfile` if present, otherwise falling back to `target`'s default profile (`ABI-Override`).
///
/// Params:
///   state = Standalone emit core holding target and ABI namespace register-range tables.
///   target = Host target backend root entity.
///   abiNamespace = Effective ABI namespace entity, or `ecrs.registry.invalidEntity` for the target default ABI.
///   targetIndex = Per-target component index (`0` for the primary target).
///   profile = Output profile populated on success.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.regalloc;
/// static import ecrs.registry;
/// EmitCore state;
/// scope(exit) free(state);
/// assert(addRegisterRange(state, ecrs.registry.EntityId(5), doir.core.regalloc.RegisterRangeKind.argument, 1, 4));
/// doir.core.regalloc.RegisterProfile profile;
/// assert(resolveAbiProfile(state, ecrs.registry.EntityId(2), ecrs.registry.EntityId(5), 0, profile));
/// assert(profile.generalArgRegs.length == 4);
/// ---
bool resolveAbiProfile(ref EmitCore state, ecrs.registry.EntityId target, ecrs.registry.EntityId abiNamespace, size_t targetIndex, ref doir.core.regalloc.RegisterProfile profile) {
	if (abiNamespace != ecrs.registry.invalidEntity && targetProfile(state, abiNamespace) !is null)
		return resolveProfile(state, abiNamespace, targetIndex, profile);
	return resolveProfile(state, target, targetIndex, profile);
}

/// Resolves the effective ABI namespace of the callee invoked by lowered call `statement` (`ABI-Override`, `ABI-Ptr`).
///
/// Params:
///   store = ECRS context containing AST, type, and `AbiOverride` components.
///   lowered = Lowered function containing `statement`.
///   statement = Lowered call statement entity.
///
/// Returns: Callee's effective ABI namespace entity, or `ecrs.registry.invalidEntity` for the target default ABI.
/// Examples:
/// ---
/// static import doir.core.lowering;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.lowering.LoweredFunction lowered;
/// assert(effectiveAbiOfCall(store, lowered, ecrs.registry.invalidEntity) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId effectiveAbiOfCall(ref const ecrs.context.Context store, ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	if (statement == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (const calleeRef = findCalleeReference(lowered, statement))
		return doir.core.attributes.effectiveAbiOf(store, calleeRef.routine);
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(store, statement);
	if (call is null) return ecrs.registry.invalidEntity;
	immutable callee = doir.core.types.through(store, call.callee);
	if (doir.core.lowering.isIndirectCall(lowered, statement)) {
		if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, callee)) {
			immutable ptrType = doir.core.types.through(store, declared.type);
			if (const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(store, ptrType))
				if (ptr.kind == doir.core.components.types.PointerKind.functionPointer)
					return doir.core.attributes.effectiveAbiOf(store, ptr.pointee);
		}
		return ecrs.registry.invalidEntity;
	}
	return doir.core.attributes.effectiveAbiOf(store, callee);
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
		if (!doir.core.regalloc.buildRegisterProfile(fp.dynarray.slice(entry.ranges), entry.profile, targetIndex, 8, 8, doir.core.regalloc.CallClobber.callerSaved, fp.dynarray.slice(entry.aliases)))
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
	if (path == "indicate_return" || path == "assembler.clobber_registers") {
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

/// Resolves any fixed physical register clobbers declared via `compiler.assembler.clobber_registers` on the machine emitter handling lowered `statement` for `target` (`REG-Phys`).
///
/// Params:
///   evaluation = Core evaluation holding `target` and the lowered function.
///   lowered = Enclosing lowered function (used to skip regular direct/indirect function calls).
///   target = Host target backend root entity.
///   statement = Lowered call statement entity.
///   outMask = Output register bitmask populated with any fixed clobbers.
///
/// Returns: `true` if `statement`'s machine emitter declared at least one register clobber.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import doir.core.regalloc;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.lowering.LoweredFunction lowered;
/// ulong[doir.core.regalloc.maskWordCount] mask = 0;
/// assert(!resolveStatementEmitterClobbers(evaluation, lowered, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, mask));
/// ---
bool resolveStatementEmitterClobbers(
	ref doir.core.evaluation.Evaluation evaluation,
	ref const doir.core.lowering.LoweredFunction lowered,
	ecrs.registry.EntityId target,
	ecrs.registry.EntityId statement,
	ref ulong[doir.core.regalloc.maskWordCount] outMask,
) {
	if (target == ecrs.registry.invalidEntity || statement == ecrs.registry.invalidEntity || evaluation.store is null)
		return false;
	if (doir.core.lowering.isIndirectCall(lowered, statement) || findCalleeReference(lowered, statement) !is null)
		return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
	if (call is null) return false;
	immutable callee = doir.core.types.through(*evaluation.store, call.callee);
	char[256] pathBuf;
	const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	ecrs.registry.EntityId bodyEntity = ecrs.registry.invalidEntity;
	if (path.length != 0)
		bodyEntity = findTargetStd(evaluation, target, path);
	else if (doir.core.evaluation.hasBody(*evaluation.store, callee))
		bodyEntity = callee;
	if (bodyEntity == ecrs.registry.invalidEntity) return false;
	return doir.core.regalloc.collectBodyClobbers(evaluation, bodyEntity, outMask);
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
	doir.core.emission.Emission* savedStateEmission = null;
	savedStateEmission = state.emission;
	immutable savedBuiltinHook = evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = evaluation.builtinContext;
	StandaloneFoldContext foldContext;
	foldContext = StandaloneFoldContext(&state, &emission);
	state.emission = &emission;
	emission.patchOverlay = doir.core.emission.PatchOverlay(sectionHandle, sectionBytes, sectionSize, true);
	if (evaluation.builtinHook is null) {
		evaluation.builtinHook = &standaloneFoldBuiltin;
		evaluation.builtinContext = &foldContext;
	}
	scope(exit) {
		state.emission = savedStateEmission;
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
	active.abiNamespace = doir.core.attributes.effectiveAbiOf(*evaluation.store, routine);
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
	ecrs.registry.EntityId abiNamespace = ecrs.registry.invalidEntity;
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
	bool hasDynamicStack = false;
	bool isNaked = false;
	bool isNoRedZone = false;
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
	active.abiNamespace = doir.core.attributes.effectiveAbiOf(*evaluation.store, key.routine);
	if (!resolveAbiProfile(state, key.target, active.abiNamespace, key.targetIndex, active.profile)) {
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
	immutable alignMode = active.frameAlignment > 8 ? HookAlignment.aligned : HookAlignment.standard;
	immutable prologue = exportedEntry
		? findAbiHook(evaluation, active.key.target, active.abiNamespace, "export_entry")
		: findAbiHookPair(evaluation, active.key.target, active.abiNamespace, "prologue_aligned", "prologue", alignMode);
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
	immutable needsPrologue = !active.isNaked && (isStandalone || !isProgram || active.frameSize > 0
		|| active.calleeSavedCount > 0 || active.hasDynamicStack || fp.dynarray.size(active.lowered.callees) > 0
		|| hasReturnStatement(evaluation, statements));
	if (!isProgram) {
		immutable labelHook = findTargetStd(evaluation, active.key.target, "place_label");
		if (labelHook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, active.key.routine, "T-Sig: the host target has no `std.place_label`, so this function cannot be emitted", "give the machine a `std.place_label` body");
		active.currentStatement = active.key.routine;
		active.currentLabelNumber = cast(ulong) active.funcSlot;
		immutable placed = runHook(active, evaluation, active.key.routine, labelHook, null, ecrs.registry.invalidEntity);
		if (placed != doir.core.lowering.Lowered.done) return placed;
	}
	if (needsPrologue) {
		immutable pro = emitFunctionPrologue(active, evaluation);
		if (pro != doir.core.lowering.Lowered.done) return pro;
	}
	if (!isProgram && !active.isNaked) {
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
	if (!active.isNaked && (isStandalone || !isProgram) && !endedWithReturn) {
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
	immutable epilogue = findAbiHook(evaluation, active.key.target, active.abiNamespace, "epilogue");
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

private struct IncomingNorm {
	ecrs.registry.EntityId type;
	uint reg;
}

private doir.core.lowering.Lowered emitIncomingParameters(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	const parameters = doir.core.regalloc.loweredParametersOf(*evaluation.store, *active.lowered);
	if (parameters.length == 0) return doir.core.lowering.Lowered.done;
	immutable hasNorm = findAbiHook(evaluation, active.key.target, active.abiNamespace, "normalize_incoming") != ecrs.registry.invalidEntity;
	CopyMove[maxMachineArguments] moves;
	size_t moveCount = 0;
	IncomingNorm[maxMachineArguments] norms;
	size_t normCount = 0;
	ArgSlotCounters counters;
	StackParam[maxMachineArguments] stackParams;
	size_t stackParamCount = 0;
	size_t stackArgIndex = 0;
	foreach (parameter; parameters) {
		const phys = findAssignment(active, parameter);
		immutable type = entityType(evaluation, parameter);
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
			if (hasNorm && regClass == doir.core.regalloc.RegisterClass.general) {
				immutable normed = emitSpillOp(active, evaluation, active.key.routine, "normalize_incoming", type, argReg, 0);
				if (normed != doir.core.lowering.Lowered.done) return normed;
			}
			immutable stored = emitSpillOp(active, evaluation, active.key.routine, "store_spill", type, argReg, phys.value);
			if (stored != doir.core.lowering.Lowered.done) return stored;
		} else {
			if (phys.value != argReg && moveCount < moves.length)
				moves[moveCount++] = CopyMove(phys.value, argReg, type, regClass);
			if (hasNorm && regClass == doir.core.regalloc.RegisterClass.general && normCount < norms.length)
				norms[normCount++] = IncomingNorm(type, phys.value);
		}
	}
	immutable copied = emitParallelCopies(active, evaluation, active.key.routine, moves[0 .. moveCount]);
	if (copied != doir.core.lowering.Lowered.done) return copied;
	foreach (ref item; norms[0 .. normCount]) {
		immutable normed = emitSpillOp(active, evaluation, active.key.routine, "normalize_incoming", item.type, item.reg, 0);
		if (normed != doir.core.lowering.Lowered.done) return normed;
	}
	return loadIncomingStackParameters(active, evaluation, stackParams[0 .. stackParamCount]);
}

private doir.core.lowering.Lowered loadIncomingStackParameters(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(StackParam)[] stackParams) {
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
	return doir.core.lowering.Lowered.done;
}

private doir.core.lowering.Lowered emitStatement(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref bool endedWithReturn) {
	endedWithReturn = false;
	resetStatementState(active, statement);
	auto store = evaluation.store;
	const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (callComp is null) return doir.core.lowering.Lowered.done;
	immutable callee = doir.core.types.through(*store, callComp.callee);
	char[256] pathBuf;
	char[128] builtinBuf;
	const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	const builtin = doir.core.profile.builtinPath(evaluation, callee, builtinBuf);
	if (builtin == "assembler.share_register" || builtin == "assembler.pin_register" || builtin == "assembler.clobber_registers")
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
		if (hooked == ComptimeHookDispatch.done) return doir.core.lowering.Lowered.done;
		if (hooked == ComptimeHookDispatch.pending) return doir.core.lowering.Lowered.pending;
		if (hooked == ComptimeHookDispatch.failed) return doir.core.lowering.Lowered.failed;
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
	if (active.isNaked)
		return failEmit(evaluation, statement, "B-Naked: naked function has no compiler-generated epilogue for `std.return`", "emit an explicit return instruction (such as `x64.ret()` or `x64.ret_u64(value)`) followed by `std.unreachable()`");
	if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory) {
		immutable exited = emitComptimeHelper(active, evaluation, statement, "exit_frame");
		if (exited != doir.core.lowering.Lowered.done) return exited;
	}
	if (operands.length == 0) {
		immutable epilogue = findAbiHook(evaluation, active.key.target, active.abiNamespace, "epilogue");
		if (epilogue == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.epilogue`", "give the machine an `epilogue` body");
		doir.core.components.semantics.Comptime[1] frameArg = [doir.core.components.semantics.Comptime([active.key.routine], 0, doir.core.components.semantics.ComptimeKind.entity)];
		return runHook(active, evaluation, statement, epilogue, frameArg[], ecrs.registry.invalidEntity);
	}
	immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operands[0]);
	if (reloaded != doir.core.lowering.Lowered.done) return reloaded;
	immutable hook = findAbiHook(evaluation, active.key.target, active.abiNamespace, "emit_return");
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

private bool needsCallPreCopy(ref const doir.core.regalloc.RegisterProfile calleeProfile) {
	if (calleeProfile.unifiedArgSlots && sameRegisterBank(calleeProfile.generalArgRegs, calleeProfile.floatArgRegs))
		return true;
	return !calleeProfile.unifiedArgSlots && calleeProfile.generalArgRegs.length >= 8;
}

private bool tailArgsFitInRegisters(ref const doir.core.regalloc.RegisterProfile calleeProfile, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] operands) {
	if (calleeProfile.generalArgRegs.length == 0) return operands.length == 0;
	if (calleeProfile.unifiedArgSlots) return operands.length <= calleeProfile.generalArgRegs.length;
	size_t generalCount = 0, floatCount = 0, vectorCount = 0;
	foreach (operand; operands) {
		immutable regClass = doir.core.regalloc.registerClassOf(evaluation, entityType(evaluation, operand));
		if (regClass == doir.core.regalloc.RegisterClass.vector) {
			if (calleeProfile.vectorSharesFloatBank) ++floatCount;
			else ++vectorCount;
		} else if (regClass == doir.core.regalloc.RegisterClass.floating && calleeProfile.floatArgRegs.length > 0) {
			++floatCount;
		} else {
			++generalCount;
		}
	}
	if (generalCount > calleeProfile.generalArgRegs.length) return false;
	if (floatCount > calleeProfile.floatArgRegs.length) return false;
	return calleeProfile.vectorSharesFloatBank || vectorCount <= calleeProfile.vectorArgRegs.length;
}

private doir.core.lowering.Lowered validateSiblingTailCall(ref const ActiveFunction active, ecrs.registry.EntityId calleeAbi, ref const doir.core.regalloc.RegisterProfile calleeProfile, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] operands, ecrs.registry.EntityId bridgeHook, ecrs.registry.EntityId tailHook) {
	if (calleeAbi != active.abiNamespace)
		return failEmit(evaluation, statement, "ABI-Override: sibling tail call requires matching caller and callee ABIs", "remove `tail` or give caller and callee the same ABI");
	if (active.isNaked)
		return failEmit(evaluation, statement, "B-Tail: cannot emit compiler-managed sibling tail jump inside a `naked` function", "emit an explicit jump instruction or remove `std.functions.mark_naked`");
	if (bridgeHook != ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "B-Tail: cannot emit O(1) sibling tail jump across a cross-target bridge (`T-Bridge`)", "remove `tail` on cross-target bridge calls");
	if (tailHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "B-Tail: active target ABI does not define a sibling tail-call jump hook", "define `compiler_impl.tail_call`/`tail_call_indirect` on the ABI or remove `tail`");
	if (doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, statement)))
		return failEmit(evaluation, statement, "B-Tail: cannot emit O(1) sibling tail jump for a frame-backed aggregate return value", "remove `tail` when returning a frame-backed aggregate");
	foreach (operand; operands)
		if (doir.core.regalloc.isFrameBackedValueType(evaluation, entityType(evaluation, operand)))
			return failEmit(evaluation, statement, "B-Tail: cannot emit O(1) sibling tail jump passing a frame-backed aggregate argument", "pass the aggregate by pointer or remove `tail`");
	if (!tailArgsFitInRegisters(calleeProfile, evaluation, operands))
		return failEmit(evaluation, statement, "B-Tail: sibling tail call arguments exceed ABI register slots; O(1) tail jump cannot pass stack arguments", "reduce arguments to fit in ABI argument registers or remove `tail`");
	return doir.core.lowering.Lowered.done;
}

private bool resolveCallAbi(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref ecrs.registry.EntityId calleeAbi, ref doir.core.regalloc.RegisterProfile calleeProfile) {
	calleeAbi = effectiveAbiOfCall(*evaluation.store, *active.lowered, statement);
	if (calleeAbi == active.abiNamespace) {
		calleeProfile = active.profile;
		return true;
	}
	return resolveAbiProfile(*active.state, active.key.target, calleeAbi, active.key.targetIndex, calleeProfile);
}

private doir.core.lowering.Lowered emitCallToResolvedSymbol(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetSym, ulong targetLabel, const(ecrs.registry.EntityId)[] operands, ecrs.registry.EntityId bridgeHook, ref bool endedWithReturn) {
	ecrs.registry.EntityId calleeAbi = ecrs.registry.invalidEntity;
	doir.core.regalloc.RegisterProfile calleeProfile;
	if (!resolveCallAbi(active, evaluation, statement, calleeAbi, calleeProfile)) return refuseEmit(evaluation);
	if (isTailStatement(*evaluation.store, statement)) {
		endedWithReturn = true;
		immutable tailHook = findAbiHook(evaluation, active.key.target, calleeAbi, "tail_call");
		immutable eligible = validateSiblingTailCall(active, calleeAbi, calleeProfile, evaluation, statement, operands, bridgeHook, tailHook);
		if (eligible != doir.core.lowering.Lowered.done) return eligible;
		if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory) {
			immutable exited = emitComptimeHelper(active, evaluation, statement, "exit_frame");
			if (exited != doir.core.lowering.Lowered.done) return exited;
		}
		if (needsCallPreCopy(calleeProfile)) {
			immutable copied = preCopyConflictingCallArgs(active, calleeProfile, evaluation, statement, operands);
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
	immutable callHook = bridgeHook != ecrs.registry.invalidEntity ? bridgeHook : findAbiHook(evaluation, active.key.target, calleeAbi, "call");
	if (callHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.call`", "give the machine a `compiler_impl.call` body");
	if (needsCallPreCopy(calleeProfile)) {
		immutable copied = preCopyConflictingCallArgs(active, calleeProfile, evaluation, statement, operands);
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
	return finalizeStatementDestination(active, evaluation, statement);
}

private doir.core.lowering.Lowered loadIndirectTargetRegister(ref ActiveFunction active, ref const doir.core.regalloc.RegisterProfile calleeProfile, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ecrs.registry.EntityId targetEntity, ref uint resolvedReg) {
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
	if (needsCallPreCopy(calleeProfile) && isArgReg(calleeProfile, resolvedReg)) {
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
	ecrs.registry.EntityId calleeAbi = ecrs.registry.invalidEntity;
	doir.core.regalloc.RegisterProfile calleeProfile;
	if (!resolveCallAbi(active, evaluation, statement, calleeAbi, calleeProfile)) return refuseEmit(evaluation);
	uint targetReg = 0;
	immutable resolved = loadIndirectTargetRegister(active, calleeProfile, evaluation, statement, targetEntity, targetReg);
	if (resolved != doir.core.lowering.Lowered.done) return resolved;
	if (isTailStatement(*evaluation.store, statement)) {
		endedWithReturn = true;
		immutable tailHook = findAbiHook(evaluation, active.key.target, calleeAbi, "tail_call_indirect");
		immutable eligible = validateSiblingTailCall(active, calleeAbi, calleeProfile, evaluation, statement, operands, ecrs.registry.invalidEntity, tailHook);
		if (eligible != doir.core.lowering.Lowered.done) return eligible;
		if (active.standalone !is null && active.standalone.comptimeMode && active.standalone.hasComptimeMemory) {
			immutable exited = emitComptimeHelper(active, evaluation, statement, "exit_frame");
			if (exited != doir.core.lowering.Lowered.done) return exited;
		}
		if (needsCallPreCopy(calleeProfile)) {
			immutable copied = preCopyConflictingCallArgs(active, calleeProfile, evaluation, statement, operands);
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
	immutable callHook = findAbiHook(evaluation, active.key.target, calleeAbi, "call_indirect");
	if (callHook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Sig: the host target has no `compiler_impl.call_indirect`", "give the machine a `compiler_impl.call_indirect` body");
	if (needsCallPreCopy(calleeProfile)) {
		immutable copied = preCopyConflictingCallArgs(active, calleeProfile, evaluation, statement, operands);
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
	return finalizeStatementDestination(active, evaluation, statement);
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
		targetLabel = cast(ulong) calleeSlot.slot;
	}
	ecrs.registry.EntityId bridgeHook = ecrs.registry.invalidEntity;
	if (active.standalone !is null && active.standalone.resolveBridgeHook !is null)
		bridgeHook = active.standalone.resolveBridgeHook(active.standalone.context, statement, calleeRef.routine);
	return emitCallToResolvedSymbol(active, evaluation, statement, targetSym, targetLabel, operands, bridgeHook, endedWithReturn);
}

private bool isCheckedArithPath(const(char)[] path) {
	return path == "halt" || path == "integer.divide" || path == "integer.remainder"
		|| path == "integer.shift_left" || path == "integer.shift_right" || path == "integer.arithmetic_shift_right"
		|| path == "integer.maximum" || path == "integer.minimum"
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
	// Backends use `stack_offset()`, which already supplies the aligned slot offset for `std.stack.allocate(T, alignment)`.
	if (!useComptimeBody && path == "stack.allocate" && operands.length >= 1) {
		immutable alignMode = active.frameAlignment > 8 ? HookAlignment.aligned : HookAlignment.standard;
		immutable abiAlloc = findAbiHookPair(evaluation, active.key.target, active.abiNamespace, "stack_allocate_aligned", "stack_allocate", alignMode);
		if (abiAlloc != ecrs.registry.invalidEntity) {
			callOperands = operands[0 .. 1];
			return abiAlloc;
		}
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
		if (path == "variadic.end") return doir.core.lowering.Lowered.done;
		return failEmit(evaluation, statement, "T-Optional: target ABI does not lower `std.variadic`", "provide `machine.va_list` and variadic lowering in `compiler_impl.lower_abi`");
	}
	if (path == "unreachable" || path == "assume") {
		handled = true;
		return doir.core.lowering.Lowered.done;
	}
	if (path == "unwind.enter_landing_pad" || path == "unwind.resume") {
		handled = true;
		return emitUnwindPrimitive(active, evaluation, statement, path, operands);
	}
	if ((path == "pointers.load" || path == "pointers.store" || path == "pointers.load_volatile" || path == "pointers.store_volatile" || path == "pointers.load_field" || path == "pointers.store_field" || path == "copy")
		&& findAbiHook(evaluation, active.key.target, active.abiNamespace, "load_aggregate_mem") != ecrs.registry.invalidEntity)
		return tryEmitFrameBackedPrimitive(active, evaluation, statement, path, operands, handled);
	return tryEmitWideScalarPrimitive(active, evaluation, statement, path, operands, handled);
}

private doir.core.lowering.Lowered emitUnwindPrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands) {
	if (path == "unwind.enter_landing_pad") {
		immutable hook = findTargetHook(evaluation, active.key.target, "unwind_enter_landing_pad");
		if (hook == ecrs.registry.invalidEntity)
			return failEmit(evaluation, statement, "T-Optional: target has no `compiler_impl.unwind_enter_landing_pad`", "define `compiler_impl.unwind_enter_landing_pad` on targets supporting unwinding");
		prepareStatementDestination(active, evaluation, statement);
		immutable ran = runHook(active, evaluation, statement, hook, null, entityType(evaluation, statement));
		return ran == doir.core.lowering.Lowered.done ? finalizeStatementDestination(active, evaluation, statement) : ran;
	}
	if (operands.length < 1)
		return failEmit(evaluation, statement, "B-Defer: `std.unwind.resume` requires an exception pointer operand", "pass the pointer captured from `std.unwind.enter_landing_pad()`");
	immutable hook = findTargetHook(evaluation, active.key.target, "unwind_resume");
	immutable resumeSym = findTargetDecl(evaluation, active.key.target, "unwind_resume_symbol");
	if (hook == ecrs.registry.invalidEntity || resumeSym == ecrs.registry.invalidEntity)
		return failEmit(evaluation, statement, "T-Optional: target has no `compiler_impl.unwind_resume` or `unwind_resume_symbol`", "define unwind resume hooks on targets supporting unwinding");
	immutable reloaded = reloadOperandIfSpilled(active, evaluation, statement, operands[0]);
	if (reloaded != doir.core.lowering.Lowered.done) return reloaded;
	doir.core.components.semantics.Comptime[2] resumeArgs = [
		doir.core.components.semantics.Comptime([resumeSym], 0, doir.core.components.semantics.ComptimeKind.entity),
		doir.core.components.semantics.Comptime([operands[0]], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, statement, hook, resumeArgs[], ecrs.registry.invalidEntity);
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

private enum ComptimeHookDispatch { notHandled, done, pending, failed }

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
		if (doir.core.regalloc.isAggregateValueType(evaluation, entityType(evaluation, statement))) {
			doir.core.evaluation.pending(evaluation, statement, "native comptime JIT defers aggregate-returning statement hooks to Mizu");
			return ComptimeHookDispatch.pending;
		}
		foreach (operand; operands) {
			if (doir.core.regalloc.isAggregateValueType(evaluation, entityType(evaluation, operand))) {
				doir.core.evaluation.pending(evaluation, statement, "native comptime JIT defers aggregate-argument statement hooks to Mizu");
				return ComptimeHookDispatch.pending;
			}
		}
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


// --- target-agnostic frame-backed memory and jump-table helpers --------------

private doir.core.lowering.Lowered emitFrameThreeWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first, ulong second, ulong third) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: target lacks required frame-backed copy hook", "provide `copy_frame_to_frame` in the target ABI");
	doir.core.components.semantics.Comptime[3] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], second, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], third, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
}

private doir.core.lowering.Lowered emitFrameFourWordHook(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string hookName, ulong first, ulong second, ulong third, ulong fourth) {
	immutable hook = findTargetHook(evaluation, active.key.target, hookName);
	if (hook == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "T-Sig: target lacks required frame-backed memory hook", "provide `load_aggregate_mem` and `store_aggregate_mem` in the target ABI");
	doir.core.components.semantics.Comptime[4] hookArgs = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], first, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], second, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], third, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fourth, doir.core.components.semantics.ComptimeKind.integer),
	];
	return runHook(active, evaluation, site, hook, hookArgs[], ecrs.registry.invalidEntity);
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

private doir.core.lowering.Lowered tryEmitFrameBackedPrimitive(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, const(char)[] path, const(ecrs.registry.EntityId)[] operands, ref bool handled) {
	immutable isStore = path == "pointers.store" || path == "pointers.store_volatile" || path == "pointers.store_field";
	immutable isField = path == "pointers.load_field" || path == "pointers.store_field";
	immutable valEntity = path == "copy" ? (operands.length >= 1 ? operands[0] : ecrs.registry.invalidEntity)
		: (isStore ? (operands.length > (isField ? 2 : 1) ? operands[isField ? 2 : 1] : ecrs.registry.invalidEntity) : statement);
	immutable valType = entityType(evaluation, valEntity);
	immutable resolvedValType = doir.core.types.demandThrough(evaluation, valType);
	if (!doir.core.regalloc.isFrameBackedValueType(evaluation, resolvedValType)) {
		if (resolvedValType != ecrs.registry.invalidEntity
			&& doir.core.types.shapeOf(*evaluation.store, resolvedValType) == doir.core.types.Shape.aggregate) {
			immutable emptyLayout = doir.core.types.layoutOf(evaluation, resolvedValType, doir.core.positions.end);
			if (!emptyLayout.isNull && emptyLayout.get.size == 0) {
				handled = true;
				return doir.core.lowering.Lowered.done;
			}
		}
		return doir.core.lowering.Lowered.done;
	}
	handled = true;
	immutable layout = doir.core.types.layoutOf(evaluation, resolvedValType, doir.core.positions.end);
	immutable byteSize = layout.isNull ? 0 : (layout.get.size + 7) / 8;
	if (byteSize == 0) return doir.core.lowering.Lowered.done;
	const dstPhys = findAssignment(active, statement);
	if (path == "copy") {
		const srcPhys = findAssignment(active, valEntity);
		if (dstPhys is null || srcPhys is null || dstPhys.value == srcPhys.value) return doir.core.lowering.Lowered.done;
		return emitFrameThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, byteSize);
	}
	uint ptrReg;
	ptrReg = 0;
	immutable gotPtr = resolveScalarOperandReg(active, evaluation, statement, operands[0], ptrReg);
	if (gotPtr != doir.core.lowering.Lowered.done) return gotPtr;
	immutable fieldBytes = isField ? resolveFieldByteOffset(evaluation, operands[0], operands[1]) : 0;
	if (!isStore) {
		if (dstPhys is null) return doir.core.lowering.Lowered.done;
		return emitFrameFourWordHook(active, evaluation, statement, "load_aggregate_mem", dstPhys.value, ptrReg, fieldBytes, byteSize);
	}
	const valPhys = findAssignment(active, valEntity);
	if (valPhys is null) return failEmit(evaluation, statement, "REG-Phys: aggregate store source has no frame slot", "ensure the aggregate operand is initialized");
	immutable stored = emitFrameFourWordHook(active, evaluation, statement, "store_aggregate_mem", valPhys.value, ptrReg, fieldBytes, byteSize);
	if (stored != doir.core.lowering.Lowered.done) return stored;
	if (dstPhys !is null && dstPhys.value != valPhys.value)
		return emitFrameThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, valPhys.value, byteSize);
	return doir.core.lowering.Lowered.done;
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
			return emitFrameThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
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
			return emitFrameThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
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
		return emitFrameThreeWordHook(active, evaluation, statement, "copy_frame_to_frame", dstPhys.value, srcPhys.value, 16);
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
	immutable alignMode = active.frameAlignment > 8 ? HookAlignment.aligned : HookAlignment.standard;
	ecrs.registry.EntityId hook = ecrs.registry.invalidEntity;
	if (hookName == "load_spill")
		hook = findAbiHookPair(evaluation, active.key.target, active.abiNamespace, "load_spill_aligned", "load_spill", alignMode);
	else if (hookName == "store_spill")
		hook = findAbiHookPair(evaluation, active.key.target, active.abiNamespace, "store_spill_aligned", "store_spill", alignMode);
	else
		hook = findAbiHook(evaluation, active.key.target, active.abiNamespace, hookName);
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

private doir.core.lowering.Lowered preCopyConflictingCallArgs(ref ActiveFunction active, ref const doir.core.regalloc.RegisterProfile calleeProfile, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] operands) {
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
		if (!nextArgumentReg(calleeProfile, regClass, counters, dstReg)
			|| phys is null || phys.kind != doir.core.components.lowering.PhysicalReg.Kind.register)
			continue;
		if (isArgReg(calleeProfile, phys.value)) anyConflict = true;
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
	doir.core.components.semantics.Comptime[1] copyArguments = [
		doir.core.components.semantics.Comptime([fakeOperand], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	return runHook(active, evaluation, site, copyHook, copyArguments[], type);
}


// --- baked-in Mizu machine encoder JIT ---------------------------------------

private enum EncoderStatus : ubyte {
	empty,
	warming,
	compiled,
	fallback,
}

private enum ubyte encoderCompileThreshold = 2;

private enum EncoderValueKind : ubyte {
	void_,
	integer,
	floating,
	entity,
	bytesOrPointer,
	coreAttribute,
}

private struct EncoderCacheEntry {
	ecrs.registry.EntityId callee = ecrs.registry.invalidEntity;
	size_t backendSlot = fp.pointer.notFound;
	EncoderStatus status = EncoderStatus.empty;
	ubyte hits = 0;
	ubyte paramCount = 0;
	ubyte requiredCount = 0;
	EncoderValueKind retKind = EncoderValueKind.void_;
	ecrs.registry.EntityId retType = ecrs.registry.invalidEntity;
	ulong retMask = ulong.max;
	doir.core.regalloc.RegisterClass retClass = doir.core.regalloc.RegisterClass.general;
	EncoderValueKind[doir.core.lowering.maxArguments] paramKinds;
	doir.core.regalloc.RegisterClass[doir.core.lowering.maxArguments] paramClasses;
	doir.core.components.semantics.Comptime[doir.core.lowering.maxArguments] defaults;
}

private struct EncoderSession {
	EmitCore* state = null;
	doir.core.evaluation.Evaluation* evaluation = null;
	EncoderRuntime* runtime = null;
	ecrs.registry.EntityId rootSite = ecrs.registry.invalidEntity;
	bool hookFailed = false;
	bool hookPending = false;
}

private struct EncoderRuntime {
	doir.core.jit.Jit jit;
	const(ecrs.context.Context)* store = null;
	fp.dynarray.DynamicArray!EncoderCacheEntry table;
	size_t count = 0;
	ecrs.registry.EntityId emitEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId emitBitsEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId positionEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId patchEntity = ecrs.registry.invalidEntity;
	EncoderSession* activeSession = null;
	bool compiling = false;
}

private struct EncoderResultTypeContext {
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId resultType = ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findCompilerMember(ref doir.core.evaluation.Evaluation evaluation, const(char)[] name) {
	const levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0 || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, levels[$ - 1]);
	if (rootBlock is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(rootBlock.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "compiler") continue;
		const compBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (compBlock is null) return ecrs.registry.invalidEntity;
		foreach (member; fp.dynarray.slice(compBlock.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName !is null && doir.core.strings.text(*evaluation.strings, memberName.value) == name)
				return doir.core.types.through(*evaluation.store, member);
		}
		return ecrs.registry.invalidEntity;
	}
	return ecrs.registry.invalidEntity;
}

private EncoderRuntime* ensureEncoderRuntime(ref EmitCore state, ref doir.core.evaluation.Evaluation evaluation) @trusted {
	if (state.encoder !is null && state.encoder.store !is evaluation.store)
		invalidateEncoders(state);
	if (state.encoder is null) {
		auto created = cast(EncoderRuntime*) fp.pointer.allocator(null, EncoderRuntime.sizeof);
		if (created is null) return null;
		*created = EncoderRuntime.init;
		created.store = evaluation.store;
		created.jit = doir.core.jit.create(evaluation);
		created.jit.attachComponents = false;
		doir.core.jit.JitComptimeConfig config;
		config.comptimeMode = true;
		config.statementCallback = &dispatchEncoderStatement;
		config.statementContext = created;
		doir.core.jit.setComptimeConfig(created.jit, config);
		created.jit.evaluation = null;
		state.encoder = created;
	}
	if (state.encoder.emitEntity == ecrs.registry.invalidEntity) {
		state.encoder.emitEntity = findCompilerMember(evaluation, "emit");
		state.encoder.emitBitsEntity = findCompilerMember(evaluation, "emit_bits");
		state.encoder.positionEntity = findCompilerMember(evaluation, "position");
		state.encoder.patchEntity = findCompilerMember(evaluation, "patch");
	}
	return state.encoder;
}

private bool growEncoderTable(ref EncoderRuntime runtime) {
	immutable oldCap = fp.dynarray.size(runtime.table);
	immutable newCap = oldCap == 0 ? 128 : oldCap * 2;
	fp.dynarray.DynamicArray!EncoderCacheEntry grown;
	if (fp.dynarray.growToSize(grown, newCap) is null) return false;
	foreach (ref item; fp.dynarray.slice(grown)) item = EncoderCacheEntry.init;
	immutable mask = newCap - 1;
	foreach (ref item; fp.dynarray.slice(runtime.table)) {
		if (item.status == EncoderStatus.empty) continue;
		size_t slot = cast(size_t) (fp.lifecycle.contentHash(item.callee) & mask);
		while (grown[slot].status != EncoderStatus.empty) slot = (slot + 1) & mask;
		grown[slot] = item;
	}
	fp.dynarray.free(runtime.table);
	runtime.table = grown;
	return true;
}

private EncoderCacheEntry* findEncoderEntry(ref EncoderRuntime runtime, ecrs.registry.EntityId callee) {
	immutable cap = fp.dynarray.size(runtime.table);
	if (cap == 0) return null;
	immutable mask = cap - 1;
	size_t slot = cast(size_t) (fp.lifecycle.contentHash(callee) & mask);
	foreach (_; 0 .. cap) {
		auto entry = &runtime.table[slot];
		if (entry.status == EncoderStatus.empty) return null;
		if (entry.callee == callee) return entry;
		slot = (slot + 1) & mask;
	}
	return null;
}

private EncoderCacheEntry* insertEncoderEntry(ref EncoderRuntime runtime, EncoderCacheEntry value) {
	immutable cap = fp.dynarray.size(runtime.table);
	if (cap == 0 || (runtime.count + 1) * 10 >= cap * 7) {
		if (!growEncoderTable(runtime)) return null;
	}
	immutable mask = fp.dynarray.size(runtime.table) - 1;
	size_t slot = cast(size_t) (fp.lifecycle.contentHash(value.callee) & mask);
	while (runtime.table[slot].status != EncoderStatus.empty && runtime.table[slot].callee != value.callee)
		slot = (slot + 1) & mask;
	if (runtime.table[slot].status == EncoderStatus.empty) ++runtime.count;
	runtime.table[slot] = value;
	return &runtime.table[slot];
}

private bool isEncoderCoreAttrType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, type);
	const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, resolved);
	return attrId !is null && attrId.value >= doir.core.components.types.CoreAttributeId.location
		&& attrId.value <= doir.core.components.types.CoreAttributeId.mangler;
}

private bool isEncoderEntityType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	foreach (_; 0 .. 8) {
		if (type == ecrs.registry.invalidEntity) return false;
		char[128] builtinBuf;
		const bname = doir.core.profile.builtinPath(evaluation, type, builtinBuf);
		char[256] stdBuf;
		const sname = doir.core.folding.stdPath(evaluation, type, stdBuf);
		if (type == doir.core.resolution.builtinNamed(evaluation, "type")
			|| bname == "entity" || bname == "label"
			|| sname == "meta.entity" || sname == "meta.source_location.location")
			return true;
		const made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*evaluation.store, type);
		if (made is null || made.declaration == ecrs.registry.invalidEntity || made.declaration == type)
			return false;
		type = made.declaration;
	}
	return false;
}

private bool classifyEncoderScalarType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId rawType, bool allowVoid, ref EncoderValueKind kind, ref ulong mask, ref doir.core.regalloc.RegisterClass regClass) {
	if (rawType == ecrs.registry.invalidEntity || rawType == doir.core.resolution.builtinNamed(evaluation, "void")) {
		if (!allowVoid) return false;
		kind = EncoderValueKind.void_;
		mask = 0;
		regClass = doir.core.regalloc.RegisterClass.general;
		return true;
	}
	immutable type = doir.core.types.demandThrough(evaluation, rawType);
	if (type == ecrs.registry.invalidEntity
		|| type == doir.core.resolution.builtinNamed(evaluation, "type")
		|| type == doir.core.resolution.builtinNamed(evaluation, "deduced_type")
		|| type == doir.core.resolution.builtinNamed(evaluation, "block")
		|| type == doir.core.resolution.builtinNamed(evaluation, "namespace")
		|| type == doir.core.resolution.builtinNamed(evaluation, "pack")
		|| type == doir.core.resolution.builtinNamed(evaluation, "alias"))
		return false;
	if (isEncoderCoreAttrType(evaluation, type)) {
		kind = EncoderValueKind.coreAttribute;
		mask = ulong.max;
		regClass = doir.core.regalloc.RegisterClass.general;
		return true;
	}
	if (isEncoderEntityType(evaluation, type)) {
		kind = EncoderValueKind.entity;
		mask = ulong.max;
		regClass = doir.core.regalloc.RegisterClass.general;
		return true;
	}
	immutable shape = doir.core.types.shapeOf(*evaluation.store, type);
	if (shape == doir.core.types.Shape.pointer) {
		const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, type);
		if (ptr !is null && (ptr.kind == doir.core.components.types.PointerKind.array || ptr.kind == doir.core.components.types.PointerKind.vector))
			return false;
		kind = EncoderValueKind.bytesOrPointer;
		mask = ulong.max;
		regClass = doir.core.regalloc.RegisterClass.general;
		return true;
	}
	if (shape != doir.core.types.Shape.base) return false;
	const defn = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (defn is null || defn.size == 0 || defn.size > 64) return false;
	immutable number = doir.core.regalloc.numberOf(evaluation, type);
	immutable narrow = number.width > 0 && number.width < 64;
	kind = number.float_ ? EncoderValueKind.floating : EncoderValueKind.integer;
	mask = narrow ? doir.core.primitives.maskOf(number.width) : ulong.max;
	regClass = doir.core.regalloc.registerClassOf(evaluation, type);
	return true;
}

private bool analyzeEncoderSignature(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, ref EncoderCacheEntry entry) {
	auto store = evaluation.store;
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, callee)) return false;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, callee)) return false;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (declared is null) return false;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return false;
	if (doir.core.types.isRuntimeVariadicFunctionType(evaluation, fnType)) return false;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType);
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (formal.length > doir.core.lowering.maxArguments) return false;
	entry.paramCount = cast(ubyte) formal.length;
	entry.requiredCount = cast(ubyte) formal.length;
	bool sawDefault = false;
	foreach (i, parameter; formal) {
		const pDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (pDecl is null) return false;
		EncoderValueKind paramKind;
		paramKind = EncoderValueKind.void_;
		ulong paramMask;
		paramMask = 0;
		doir.core.regalloc.RegisterClass paramClass;
		paramClass = doir.core.regalloc.RegisterClass.general;
		if (!classifyEncoderScalarType(evaluation, pDecl.type, false, paramKind, paramMask, paramClass)) return false;
		entry.paramKinds[i] = paramKind;
		entry.paramClasses[i] = paramClass;
		const defVal = doir.core.folding.valueOf(evaluation, parameter);
		if (!defVal.isNull) {
			if (!sawDefault) {
				entry.requiredCount = cast(ubyte) i;
				sawDefault = true;
			}
			entry.defaults[i] = defVal.get;
		} else if (sawDefault) {
			return false;
		}
	}
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	entry.retType = returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type);
	return classifyEncoderScalarType(evaluation, entry.retType, true, entry.retKind, entry.retMask, entry.retClass);
}

private ulong encodeEncoderArgBits(ref const doir.core.components.semantics.Comptime value) {
	if (value.kind == doir.core.components.semantics.ComptimeKind.entity) return cast(ulong) value.entity;
	if (value.kind == doir.core.components.semantics.ComptimeKind.coreAttribute)
		return cast(ulong) value.entity | ((value.bits & 0xFFFF_FFFFUL) << 32);
	if (value.kind == doir.core.components.semantics.ComptimeKind.bytes)
		return doir.core.components.semantics.comptimeBytesTag | (value.bits & 0xFFFF_FFFFUL);
	return value.bits;
}

private bool canPassEncoderArg(ref const doir.core.components.semantics.Comptime value, EncoderValueKind expected) {
	final switch (expected) {
		case EncoderValueKind.void_:
			return false;
		case EncoderValueKind.integer:
			return value.kind == doir.core.components.semantics.ComptimeKind.integer;
		case EncoderValueKind.floating:
			return value.kind == doir.core.components.semantics.ComptimeKind.float_;
		case EncoderValueKind.entity:
			return value.kind == doir.core.components.semantics.ComptimeKind.entity;
		case EncoderValueKind.bytesOrPointer:
			return value.kind == doir.core.components.semantics.ComptimeKind.bytes
				|| value.kind == doir.core.components.semantics.ComptimeKind.pointer;
		case EncoderValueKind.coreAttribute:
			return value.kind == doir.core.components.semantics.ComptimeKind.coreAttribute
				|| value.kind == doir.core.components.semantics.ComptimeKind.entity;
	}
}

private doir.core.components.semantics.Comptime decodeEncoderReturn(ref const EncoderCacheEntry entry, ulong rawResult) {
	final switch (entry.retKind) {
		case EncoderValueKind.void_:
			return doir.core.components.semantics.Comptime.init;
		case EncoderValueKind.integer:
			return doir.core.components.semantics.Comptime([entry.retType], rawResult & entry.retMask, doir.core.components.semantics.ComptimeKind.integer);
		case EncoderValueKind.floating:
			return doir.core.components.semantics.Comptime([entry.retType], rawResult, doir.core.components.semantics.ComptimeKind.float_);
		case EncoderValueKind.entity:
			return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) rawResult], 0, doir.core.components.semantics.ComptimeKind.entity);
		case EncoderValueKind.bytesOrPointer:
			if ((rawResult & doir.core.components.semantics.comptimeBytesMask) == doir.core.components.semantics.comptimeBytesTag)
				return doir.core.components.semantics.Comptime([entry.retType], rawResult & 0xFFFF_FFFFUL, doir.core.components.semantics.ComptimeKind.bytes);
			return doir.core.components.semantics.Comptime([entry.retType], rawResult, doir.core.components.semantics.ComptimeKind.pointer);
		case EncoderValueKind.coreAttribute:
			immutable meta = rawResult >> 32;
			if (meta != 0)
				return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) (rawResult & 0xFFFF_FFFFUL)], meta, doir.core.components.semantics.ComptimeKind.coreAttribute);
			return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) rawResult], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
}

private ecrs.registry.EntityId resolveEncoderResultType(void* raw, ecrs.registry.EntityId type) {
	auto context = cast(EncoderResultTypeContext*) raw;
	if (type != context.resultType && doir.core.types.shapeOf(*context.evaluation.store, type) == doir.core.types.Shape.none)
		return context.resultType;
	return type;
}

private ecrs.registry.EntityId encoderSourceSiteOf(ref const ecrs.context.Context store, ecrs.registry.EntityId statement, ecrs.registry.EntityId fallback) {
	ecrs.registry.EntityId cursor = statement;
	foreach (_; 0 .. 16) {
		const lowered = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(store, cursor);
		if (lowered is null || lowered.source == ecrs.registry.invalidEntity || lowered.source == cursor) break;
		cursor = lowered.source;
	}
	return cursor != ecrs.registry.invalidEntity ? cursor : fallback;
}

private doir.core.components.semantics.Comptime reconstructEncoderOperand(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId operand, ulong bits) {
	auto store = evaluation.store;
	if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand))
		return *constant;
	immutable type = entityType(evaluation, operand);
	if (isEncoderCoreAttrType(evaluation, type)) {
		immutable meta = bits >> 32;
		if (meta != 0)
			return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) (bits & 0xFFFF_FFFFUL)], meta, doir.core.components.semantics.ComptimeKind.coreAttribute);
		return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	if (isEncoderEntityType(evaluation, type))
		return doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
	if (doir.core.types.shapeOf(*store, type) == doir.core.types.Shape.pointer) {
		if ((bits & doir.core.components.semantics.comptimeBytesMask) == doir.core.components.semantics.comptimeBytesTag)
			return doir.core.components.semantics.Comptime([type], bits & 0xFFFF_FFFFUL, doir.core.components.semantics.ComptimeKind.bytes);
		return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.pointer);
	}
	immutable number = doir.core.regalloc.numberOf(evaluation, type);
	if (number.float_)
		return doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.float_);
	immutable narrow = number.width > 0 && number.width < 64;
	immutable mask = narrow ? doir.core.primitives.maskOf(number.width) : ulong.max;
	return doir.core.components.semantics.Comptime([type], bits & mask, doir.core.components.semantics.ComptimeKind.integer);
}

private bool finishFastEncoderHook(ref EncoderSession session, doir.core.host.HookResult status, bool* isPending) {
	if (status == doir.core.host.HookResult.done) return true;
	if (status == doir.core.host.HookResult.pending) {
		*isPending = true;
		session.hookPending = true;
		return false;
	}
	session.hookFailed = true;
	return false;
}

private extern(C) bool dispatchEncoderStatement(
	void* rawRuntime,
	ecrs.registry.EntityId statement,
	const(ulong)* argBits,
	size_t argCount,
	ulong* resultBits,
	bool* isPending,
) @trusted {
	auto runtime = cast(EncoderRuntime*) rawRuntime;
	if (runtime is null || runtime.activeSession is null || resultBits is null || isPending is null)
		return false;
	auto session = runtime.activeSession;
	*resultBits = 0;
	*isPending = false;
	auto evaluation = session.evaluation;
	auto store = evaluation.store;
	const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (callComp is null) return false;
	immutable callee = doir.core.types.through(*store, callComp.callee);
	if (session.state.emission !is null) {
		if (callee == runtime.emitEntity && argCount == 2)
			return finishFastEncoderHook(*session, doir.core.emission.fastEmitByte(*evaluation, *session.state.emission, statement, argBits[0], argBits[1], *resultBits), isPending);
		if (callee == runtime.emitBitsEntity && argCount == 3)
			return finishFastEncoderHook(*session, doir.core.emission.fastEmitBits(*evaluation, *session.state.emission, statement, argBits[0], argBits[1], argBits[2], *resultBits), isPending);
		if (callee == runtime.positionEntity && argCount == 1)
			return finishFastEncoderHook(*session, doir.core.emission.fastPosition(*evaluation, *session.state.emission, statement, argBits[0], *resultBits), isPending);
		if (callee == runtime.patchEntity && argCount == 3)
			return finishFastEncoderHook(*session, doir.core.emission.fastPatch(*evaluation, *session.state.emission, statement, argBits[0], argBits[1], argBits[2], *resultBits), isPending);
	}
	return dispatchEncoderGeneralHook(*session, statement, argBits, argCount, resultBits, isPending);
}

private bool dispatchEncoderGeneralHook(
	ref EncoderSession session,
	ecrs.registry.EntityId statement,
	const(ulong)* argBits,
	size_t argCount,
	ulong* resultBits,
	bool* isPending,
) @trusted {
	auto evaluation = session.evaluation;
	auto store = evaluation.store;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const operands = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (operands.length != argCount || argCount > doir.core.lowering.maxArguments) {
		session.hookFailed = true;
		return false;
	}
	doir.core.components.semantics.Comptime[doir.core.lowering.maxArguments] arguments;
	foreach (i, operand; operands)
		arguments[i] = reconstructEncoderOperand(*evaluation, operand, argBits[i]);
	immutable realSite = encoderSourceSiteOf(*store, statement, session.rootSite);
	immutable resultType = entityType(*evaluation, statement);
	immutable savedTypeHook = evaluation.typeHook;
	void* savedTypeContext;
	savedTypeContext = evaluation.typeContext;
	auto typeContext = EncoderResultTypeContext(evaluation, resultType);
	if (resultType != ecrs.registry.invalidEntity) {
		evaluation.typeHook = &resolveEncoderResultType;
		evaluation.typeContext = &typeContext;
	}
	immutable savedBuiltinHook = evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = evaluation.builtinContext;
	StandaloneFoldContext foldContext;
	foldContext = StandaloneFoldContext(session.state, session.state.emission);
	if (evaluation.builtinHook is null && session.state.emission !is null) {
		evaluation.builtinHook = &standaloneFoldBuiltin;
		evaluation.builtinContext = &foldContext;
	}
	scope(exit) {
		evaluation.typeHook = savedTypeHook;
		evaluation.typeContext = savedTypeContext;
		evaluation.builtinHook = savedBuiltinHook;
		evaluation.builtinContext = savedBuiltinContext;
	}
	doir.core.components.semantics.Comptime folded;
	final switch (doir.core.folding.foldCallWith(*evaluation, realSite, statement, arguments[0 .. argCount], folded)) {
		case doir.core.folding.Folding.folded:
			*resultBits = encodeEncoderArgBits(folded);
			return true;
		case doir.core.folding.Folding.pending:
			*isPending = true;
			session.hookPending = true;
			return false;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed:
			session.hookFailed = true;
			return false;
	}
}

private EncoderCacheEntry* resolveEncoderEntry(ref EncoderRuntime runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto existing = findEncoderEntry(runtime, callee);
	if (existing !is null) {
		if (existing.status != EncoderStatus.warming) return existing;
		if (++existing.hits < encoderCompileThreshold) return existing;
		return compileEncoderEntry(runtime, evaluation, *existing);
	}
	EncoderCacheEntry entry;
	entry.callee = callee;
	if (!analyzeEncoderSignature(evaluation, callee, entry)) {
		entry.status = EncoderStatus.fallback;
		return insertEncoderEntry(runtime, entry);
	}
	entry.status = EncoderStatus.warming;
	entry.hits = 1;
	auto inserted = insertEncoderEntry(runtime, entry);
	if (inserted is null || encoderCompileThreshold > 1) return inserted;
	return compileEncoderEntry(runtime, evaluation, *inserted);
}

private EncoderCacheEntry* compileEncoderEntry(ref EncoderRuntime runtime, ref doir.core.evaluation.Evaluation evaluation, ref EncoderCacheEntry entry) {
	immutable savedDiags = fp.dynarray.size(evaluation.diagnostics);
	immutable savedPendingAt = evaluation.pendingAt;
	const savedPendingReason = evaluation.pendingReason;
	immutable savedBuiltinHook = evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = evaluation.builtinContext;
	evaluation.builtinHook = null;
	evaluation.builtinContext = null;
	runtime.compiling = true;
	immutable slot = doir.core.jit.compileSlotIndex(runtime.jit, entry.callee);
	runtime.compiling = false;
	evaluation.builtinHook = savedBuiltinHook;
	evaluation.builtinContext = savedBuiltinContext;
	if (slot == fp.pointer.notFound) {
		if (!evaluation.refused) {
			cast(void) fp.dynarray.resize(evaluation.diagnostics, savedDiags);
			evaluation.pendingAt = savedPendingAt;
			evaluation.pendingReason = savedPendingReason;
		}
		entry.status = EncoderStatus.fallback;
		return &entry;
	}
	entry.backendSlot = slot;
	entry.status = EncoderStatus.compiled;
	return &entry;
}

private doir.core.lowering.Lowered tryRunEncoderInMizu(
	ref EmitCore state,
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	ecrs.registry.EntityId bodyEntity,
	const(doir.core.components.semantics.Comptime)[] arguments,
	ref doir.core.components.semantics.Comptime outValue,
	ref bool handled,
) {
	auto runtime = ensureEncoderRuntime(state, evaluation);
	if (runtime is null || runtime.compiling) return doir.core.lowering.Lowered.done;
	doir.core.evaluation.Evaluation* savedEval = null;
	savedEval = runtime.jit.evaluation;
	immutable savedComptimeHook = evaluation.comptimeHook;
	void* savedComptimeContext;
	savedComptimeContext = evaluation.comptimeContext;
	runtime.jit.evaluation = &evaluation;
	evaluation.comptimeHook = null;
	evaluation.comptimeContext = null;
	scope(exit) {
		runtime.jit.evaluation = savedEval;
		evaluation.comptimeHook = savedComptimeHook;
		evaluation.comptimeContext = savedComptimeContext;
	}
	const entry = resolveEncoderEntry(*runtime, evaluation, bodyEntity);
	if (evaluation.refused) {
		handled = true;
		return doir.core.lowering.Lowered.failed;
	}
	if (entry is null || entry.status != EncoderStatus.compiled) return doir.core.lowering.Lowered.done;
	if (arguments.length < entry.requiredCount || arguments.length > entry.paramCount)
		return doir.core.lowering.Lowered.done;
	ulong[doir.core.lowering.maxArguments] argBits;
	foreach (i; 0 .. entry.paramCount) {
		const argVal = i < arguments.length ? arguments[i] : entry.defaults[i];
		if (!canPassEncoderArg(argVal, entry.paramKinds[i])) return doir.core.lowering.Lowered.done;
		argBits[i] = encodeEncoderArgBits(argVal);
	}
	handled = true;
	EncoderSession session;
	session = EncoderSession(&state, &evaluation, runtime, site);
	EncoderSession* savedSession = null;
	savedSession = runtime.activeSession;
	runtime.activeSession = &session;
	scope(exit) runtime.activeSession = savedSession;
	ulong rawResult;
	rawResult = 0;
	immutable ok = doir.core.jit.callSlotIndex(runtime.jit, entry.backendSlot, argBits[0 .. entry.paramCount], entry.paramClasses[0 .. entry.paramCount], entry.retClass, rawResult);
	if (ok) {
		outValue = decodeEncoderReturn(*entry, rawResult);
		return doir.core.lowering.Lowered.done;
	}
	if (session.hookPending || doir.core.jit.lastTrapCode(runtime.jit) == doir.core.jit.TrapCode.hookPending)
		return doir.core.lowering.Lowered.pending;
	if (!session.hookFailed && !evaluation.refused) {
		const message = doir.core.jit.lastFailure(runtime.jit);
		cast(void) failEmit(evaluation, site, message.length != 0 ? message : "L-Lower: machine encoder trapped during Mizu execution", "check the target backend encoder body");
	}
	return doir.core.lowering.Lowered.failed;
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
	if (runner.state !is null) {
		bool ranInMizu;
		ranInMizu = false;
		immutable mizuOutcome = tryRunEncoderInMizu(*runner.state, *runner.evaluation, site, bodyEntity, arguments, outValue, ranInMizu);
		if (ranInMizu) return mizuOutcome;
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
	const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, line);
	if (callComp is null) return doir.core.lowering.Lowered.done;
	immutable callee = doir.core.types.through(*store, callComp.callee);
	const inputsComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	const rawArgs = inputsComp is null ? null : fp.dynarray.slice(inputsComp.related);
	if (rawArgs.length > maxMachineArguments)
		return failEmit(*evaluation, line, "L-Lower: machine body call passes more arguments than supported", "pass at most sixty-four arguments");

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
	if (path == "meta.types.element_type" || path == "meta.types.is_vector" || path == "meta.types.element_count") {
		const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, target);
		if (path == "meta.types.is_vector") {
			immutable matched = pointer !is null && pointer.kind == doir.core.components.types.PointerKind.vector;
			outValue = doir.core.components.semantics.Comptime([resultType], matched ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer);
			return true;
		}
		if (pointer is null) return false;
		if (path == "meta.types.element_type")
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
		return numberResult(evaluation, call, cast(ulong) active.funcSlot, result);
	if (active.state !is null && doir.core.evaluation.hasBody(*evaluation.store, entity)) {
		FunctionKey addrKey;
		addrKey.routine = entity;
		addrKey.target = active.key.target;
		addrKey.targetIndex = active.key.targetIndex;
		if (const slot = ensureSlot(*active.state, evaluation, addrKey))
			return numberResult(evaluation, call, cast(ulong) slot.slot, result);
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
		if (const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Parent)(*evaluation.store, sym, *parent);
		if (const abiOv = ecrs.context.findComponent!(doir.core.components.types.AbiOverride)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.types.AbiOverride)(*evaluation.store, sym, *abiOv);
		if (const manglerOv = ecrs.context.findComponent!(doir.core.components.types.ManglerOverride)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.types.ManglerOverride)(*evaluation.store, sym, *manglerOv);
		if (const linker = ecrs.context.findComponent!(doir.core.components.types.LinkerMetadata)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.types.LinkerMetadata)(*evaluation.store, sym, *linker);
		if (const personality = ecrs.context.findComponent!(doir.core.components.types.ExceptionPersonality)(*evaluation.store, key.routine))
			cast(void) ecrs.context.setComponent!(doir.core.components.types.ExceptionPersonality)(*evaluation.store, sym, *personality);
	}
	uint perTargetCount = 0;
	foreach (ref item; fp.dynarray.slice(state.labelSlots))
		if (item.key.target == key.target) ++perTargetCount;
	immutable nextSlot = perTargetCount + 1;
	if (!fp.dynarray.pushBack(state.labelSlots, LabelSlot([sym], key, nextSlot))) return null;
	return &state.labelSlots[fp.dynarray.size(state.labelSlots) - 1];
}

private void resolveFrameLayout(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation) {
	active.calleeSavedCount = 0;
	active.frameSize = active.allocation !is null ? active.allocation.stackFrameBytes : 0;
	active.frameAlignment = (active.allocation !is null && active.allocation.stackFrameAlignment != 0) ? active.allocation.stackFrameAlignment : 16;
	active.hasDynamicStack = active.allocation !is null && active.allocation.hasDynamicStack;
	active.isNaked = doir.core.lowering.hasRoutineFlag(evaluation, active.key.routine, doir.core.components.ast.Flags.Naked);
	active.isNoRedZone = doir.core.lowering.hasRoutineFlag(evaluation, active.key.routine, doir.core.components.ast.Flags.NoRedZone, doir.core.lowering.FlagScope.inheritNamespaces);
	const layout = active.lowered !is null
		? doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(*evaluation.store, active.lowered.root, active.key.targetIndex)
		: null;
	const effective = layout !is null ? layout
		: doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(*evaluation.store, active.key.routine, active.key.targetIndex);
	if (effective !is null) {
		active.frameSize = effective.frameSize;
		active.frameAlignment = effective.frameAlignment != 0 ? effective.frameAlignment : 16;
		active.hasDynamicStack = active.hasDynamicStack || effective.hasDynamicStack;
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

private uint reserveLocalLabelBase(ref ActiveFunction active, uint neededCount) {
	if (neededCount == 0 || active.state is null || active.standaloneEntry) return 0;
	foreach (ref item; fp.dynarray.slice(active.state.labelSlots)) {
		if (item.slot != active.funcSlot || item.key.target != active.key.target) continue;
		if (neededCount > item.localLabelCapacity) {
			immutable uint grown = item.localLabelCapacity >= 32 ? item.localLabelCapacity * 2 : 64;
			immutable uint allocCount = neededCount > grown ? neededCount : grown;
			item.localLabelBase = active.state.nextLocalLabel;
			active.state.nextLocalLabel += allocCount;
			item.localLabelCapacity = allocCount;
		}
		return item.localLabelBase;
	}
	return 0;
}

private bool collectLocalLabels(ref ActiveFunction active, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] statements) {
	uint labelIndex = 0;
	foreach (statement; statements) {
		const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
		if (callComp is null) continue;
		immutable callee = doir.core.types.through(*evaluation.store, callComp.callee);
		char[256] pathBuf;
		if (doir.core.folding.stdPath(evaluation, callee, pathBuf) != "place_label") continue;
		++labelIndex;
		if (!fp.dynarray.pushBack(active.localLabels, LocalLabel(statement, labelIndex))) return false;
	}
	immutable uint base = reserveLocalLabelBase(active, labelIndex);
	foreach (ref entry; fp.dynarray.slice(active.localLabels))
		entry.number = localLabelFlag | cast(ulong) (base + entry.number);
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
	cast(void) doir.core.emission.recordLabelSpan(*emission.activeContribution, statement, codeSec, offset);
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
		const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
		if (callComp is null) continue;
		immutable callee = doir.core.types.through(*evaluation.store, callComp.callee);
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

private enum HookAlignment : ubyte { standard, aligned }

private ecrs.registry.EntityId findAbiHookDirect(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId abiNamespace, string name) {
	if (abiNamespace == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const(char[])[2] path = ["compiler_impl", name];
	return findTargetPath(evaluation, abiNamespace, path[]);
}

private ecrs.registry.EntityId findAbiHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ecrs.registry.EntityId abiNamespace, string name) {
	immutable direct = findAbiHookDirect(evaluation, abiNamespace, name);
	if (direct != ecrs.registry.invalidEntity) return direct;
	return findTargetHook(evaluation, target, name);
}

private ecrs.registry.EntityId findAbiHookPair(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ecrs.registry.EntityId abiNamespace, string alignedName, string baseName, HookAlignment alignment) {
	if (abiNamespace != ecrs.registry.invalidEntity) {
		if (alignment == HookAlignment.aligned) {
			immutable aligned = findAbiHookDirect(evaluation, abiNamespace, alignedName);
			if (aligned != ecrs.registry.invalidEntity) return aligned;
		}
		immutable base = findAbiHookDirect(evaluation, abiNamespace, baseName);
		if (base != ecrs.registry.invalidEntity) return base;
	}
	if (alignment == HookAlignment.aligned) {
		immutable targetAligned = findTargetHook(evaluation, target, alignedName);
		if (targetAligned != ecrs.registry.invalidEntity) return targetAligned;
	}
	return findTargetHook(evaluation, target, baseName);
}

private ecrs.registry.EntityId findTargetDeclInBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char)[] name) {
	if (block == ecrs.registry.invalidEntity || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "compiler_impl") continue;
		const implEntries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (implEntries is null) continue;
		foreach (member; fp.dynarray.slice(implEntries.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName !is null && doir.core.strings.text(*evaluation.strings, memberName.value) == name)
				return doir.core.types.demandThrough(evaluation, member);
		}
	}
	return ecrs.registry.invalidEntity;
}

/// Looks up any `compiler_impl.<name>` declaration (alias, constant, or function) inside `target` or visible levels below it, resolving aliases (`T-Optional`).
///
/// Params:
///   evaluation = Active evaluation holding the store and strings.
///   target = Backend namespace root entity.
///   name = Declaration name below `compiler_impl`.
///
/// Returns: Resolved target entity id, or `ecrs.registry.invalidEntity`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(findTargetDecl(evaluation, ecrs.registry.invalidEntity, "unwind_personality") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId findTargetDecl(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, const(char)[] name) {
	immutable direct = findTargetDeclInBlock(evaluation, target, name);
	if (direct != ecrs.registry.invalidEntity) return direct;
	immutable targetLvl = doir.core.evaluation.levelOf(evaluation, target);
	if (targetLvl == fp.pointer.notFound) return ecrs.registry.invalidEntity;
	const levels = fp.dynarray.slice(evaluation.levels);
	foreach (i, root; levels) {
		if (i == targetLvl || root == target) continue;
		if (!doir.core.evaluation.sees(evaluation, targetLvl, i)) continue;
		immutable found = findTargetDeclInBlock(evaluation, root, name);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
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

@system unittest { // Mizu-compiled machine encoders execute fast emission hooks and survive provenance-free mode and invalidation
	static import doir.core.parse;
	static import doir.core.semantics;

	enum builtinSource = "type : type = {}\nnamespace : type = {}\ndeduced_type : type = {}\ncompiler : namespace = {\n"
		~ "\tbase_type : (size_bits: pointer_sized, align_bits: pointer_sized) -> type\n"
		~ "\tcomptime_base_type : (size_bits: pointer_sized, align_bits: pointer_sized) -> type\n"
		~ "\tpointer : (T: type) -> type\n"
		~ "\t%64 : pointer_sized = 64\n"
		~ "\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\t%8 : pointer_sized = 8\n"
		~ "\tbyte : type = base_type(%8, %8)\n"
		~ "\tbyte_pointer : type = pointer(byte)\n"
		~ "\tsection : type = comptime_base_type(%64, %64)\n"
		~ "\tsections : namespace = {\n"
		~ "\t\tmake : (name: byte_pointer, flags: pointer_sized, alignment: pointer_sized) -> section\n"
		~ "\t}\n"
		~ "\temit : (s: section, b: byte) -> byte\n"
		~ "\temit_bits : (s: section, value: pointer_sized, count: pointer_sized) -> pointer_sized\n"
		~ "\tposition : (s: section) -> pointer_sized\n"
		~ "\tpatch : (s: section, offset: pointer_sized, b: byte) -> byte\n"
		~ "\tassembler : namespace = {\n"
		~ "\t\tleast_significant_first : pointer_sized = 1\n"
		~ "\t\tbit_order : (order: pointer_sized) -> pointer_sized\n"
		~ "\t}\n"
		~ "}\n"
		~ "std : namespace = {\n"
		~ "\treturn : (T: deduced type, value: T) -> T\n"
		~ "}\n";
	enum programSource = "sec_name : compiler.byte_pointer = \".text\"\n"
		~ "zero : compiler.pointer_sized = 0\n"
		~ "one : compiler.pointer_sized = 1\n"
		~ "sec : compiler.section = compiler.sections.make(sec_name, zero, one)\n"
		~ "_ : compiler.pointer_sized = compiler.assembler.bit_order(compiler.assembler.least_significant_first)\n"
		~ "encode_pair : (s: compiler.section, head: compiler.byte, word: compiler.pointer_sized) -> compiler.pointer_sized = {\n"
		~ "\t_ : compiler.byte = compiler.emit(s, head)\n"
		~ "\tpos : compiler.pointer_sized = compiler.position(s)\n"
		~ "\tw16 : compiler.pointer_sized = 16\n"
		~ "\t_ : compiler.pointer_sized = compiler.emit_bits(s, word, w16)\n"
		~ "\tp : compiler.byte = 0xAB\n"
		~ "\t_ : compiler.byte = compiler.patch(s, pos, p)\n"
		~ "\tfinal_pos : compiler.pointer_sized = compiler.position(s)\n"
		~ "\t_ : compiler.pointer_sized = std.return(final_pos)\n"
		~ "}\n"
		~ "encode_one : (s: compiler.section, b: compiler.byte) -> compiler.byte = {\n"
		~ "\twritten : compiler.byte = compiler.emit(s, b)\n"
		~ "\t_ : compiler.byte = std.return(written)\n"
		~ "}\n";

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.profile = doir.core.profile.Profile.full;

	doir.core.emission.Emission emission;
	scope(exit) doir.core.emission.free(emission);
	evaluation.builtinHook = &doir.core.emission.fold;
	evaluation.builtinContext = &emission;

	immutable root = doir.core.parse.parse(store, strings, positions, programSource).get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, builtinSource).get.root;
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, builtin), "builtin evaluates");
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, root), "program evaluates");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "no diagnostics during setup");

	const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related);
	immutable encodePair = entries[5];
	immutable encodeOne = entries[6];
	immutable sectionType = entityType(evaluation, entries[3]);
	immutable byteType = doir.core.resolution.builtinNamed(evaluation, "byte");
	immutable u64Type = doir.core.resolution.builtinNamed(evaluation, "pointer_sized");

	EmitCore emitState;
	scope(exit) free(emitState);
	emitState.emission = &emission;

	immutable doir.core.components.semantics.Comptime[3] pairArgs = [
		doir.core.components.semantics.Comptime([sectionType], 0, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([byteType], 0x55, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([u64Type], 0x3412, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	bool handled = false;
	assert(tryRunEncoderInMizu(emitState, evaluation, encodePair, encodePair, pairArgs[], result, handled) == doir.core.lowering.Lowered.done, "first call warms cleanly");
	assert(!handled, "first call stays in BodyRunner until hot threshold");
	assert(emitState.encoder !is null, "encoder runtime initialized");
	const warming = findEncoderEntry(*emitState.encoder, encodePair);
	assert(warming !is null, "encoder entry is tracked while warming");
	assert(warming.status == EncoderStatus.warming, "first call marks encoder warming");

	assert(tryRunEncoderInMizu(emitState, evaluation, encodePair, encodePair, pairArgs[], result, handled) == doir.core.lowering.Lowered.done, "Mizu encoder executes cleanly");
	assert(handled, "monomorphic encoder handled by Mizu on second call");
	const cached = findEncoderEntry(*emitState.encoder, encodePair);
	assert(cached !is null, "encoder entry is cached");
	assert(cached.status == EncoderStatus.compiled, "encoder cached as compiled");
	assert(result.bits == 3, "position returns 3 emitted bytes");
	immutable ubyte[3] expectedFirst = [0x55, 0xAB, 0x34];
	assert(doir.core.emission.contents(emission.sections[0]) == expectedFirst[], "Mizu encoder emitted and patched exact bytes");

	invalidateEncoders(emitState);
	assert(emitState.encoder is null, "invalidateEncoders releases encoder runtime");

	evaluation.disableLoweringProvenance = true;
	immutable doir.core.components.semantics.Comptime[2] oneArgs = [
		doir.core.components.semantics.Comptime([sectionType], 0, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([byteType], 0xEE, doir.core.components.semantics.ComptimeKind.integer),
	];
	handled = false;
	assert(tryRunEncoderInMizu(emitState, evaluation, encodeOne, encodeOne, oneArgs[], result, handled) == doir.core.lowering.Lowered.done, "first provenance-free call warms");
	assert(!handled, "first provenance-free call warms before compiling");
	assert(tryRunEncoderInMizu(emitState, evaluation, encodeOne, encodeOne, oneArgs[], result, handled) == doir.core.lowering.Lowered.done, "Mizu encoder runs with disableLoweringProvenance");
	assert(handled, "second encoder handled by Mizu");
	assert(result.bits == 0xEE, "emit hook returns emitted byte");
	immutable ubyte[4] expectedSecond = [0x55, 0xAB, 0x34, 0xEE];
	assert(doir.core.emission.contents(emission.sections[0]) == expectedSecond[], "provenance-free encoder appended expected byte");
}

@system unittest { // 32-bit split label space stays disjoint beyond 65536 labels and deterministic across re-emissions
	EmitCore state;
	scope(exit) free(state);
	FunctionKey firstKey;
	firstKey.routine = ecrs.registry.EntityId(10);
	firstKey.target = ecrs.registry.EntityId(1);
	FunctionKey secondKey;
	secondKey.routine = ecrs.registry.EntityId(11);
	secondKey.target = ecrs.registry.EntityId(1);
	assert(fp.dynarray.pushBack(state.labelSlots, LabelSlot([firstKey.routine], firstKey, 70_000)), "adds high-slot function");
	assert(fp.dynarray.pushBack(state.labelSlots, LabelSlot([secondKey.routine], secondKey, 70_001)), "adds second high-slot function");

	ActiveFunction activeFirst;
	activeFirst.state = &state;
	activeFirst.key = firstKey;
	activeFirst.funcSlot = 70_000;
	immutable base1 = reserveLocalLabelBase(activeFirst, 70_000);
	immutable base1Repeat = reserveLocalLabelBase(activeFirst, 70_000);
	assert(base1 == base1Repeat, "re-emitting with same label count reuses deterministic local label base");

	ActiveFunction activeSecond;
	activeSecond.state = &state;
	activeSecond.key = secondKey;
	activeSecond.funcSlot = 70_001;
	immutable base2 = reserveLocalLabelBase(activeSecond, 10);
	assert(base2 >= base1 + 70_000, "second function local labels do not overlap first function labels");
	immutable ulong highLocal = localLabelFlag | cast(ulong) (base1 + 70_000);
	assert(highLocal <= uint.max, "local label number fits in 32-bit Mizu immediate");
	assert((highLocal & localLabelFlag) != 0, "local label sets high bit");
	assert((cast(ulong) activeFirst.funcSlot & localLabelFlag) == 0, "entry slot clears high bit");
}
