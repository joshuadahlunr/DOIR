/// Query-owned per-function lowering, register allocation, and machine emission (`roadmap.md` Phase 9).
/// `LowerFunction`, `AllocateRegisters`, and `EmitFunction` memoize each function specialization independently on `doir.query`, writing per-target `VirtualReg` and `PhysicalReg` through `producePerTarget` and delegating machine-body execution to `doir.core.emit` into an isolated `doir.core.emission.Contribution` so an edit re-emits only affected functions (`REG-Virt`, `REG-Phys`, `O-Fixup`).
///
/// Examples:
/// ---
/// static import doir.core.emit;
/// static import ecrs.registry;
/// EmitState state;
/// scope(exit) free(state);
/// assert(doir.core.emit.targetProfile(state.core, ecrs.registry.invalidEntity) is null);
/// ---
module doir.emit;

static import diagnose;
static import doir.components.lowering;
static import doir.components.query;
static import doir.comptime;
static import doir.core.attributes;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.comptime;
static import doir.core.diagnostics;
static import doir.core.emission;
static import doir.core.emit;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.jit_loader;
static import doir.core.limits;
static import doir.core.lowering;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.verify;
static import doir.passes;
static import doir.query;
static import doir.semantics;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.mutation;
static import std.typecons;

@nogc nothrow:


// --- public types and aliases ------------------------------------------------

/// Re-exported standalone emission key and profile types from `doir.core.emit`.
alias SpecializationEntry = doir.core.emit.SpecializationEntry;
/// Ditto
alias FunctionKey = doir.core.emit.FunctionKey;
/// Ditto
alias TargetProfile = doir.core.emit.TargetProfile;
/// Ditto
alias LabelSlot = doir.core.emit.LabelSlot;
/// Ditto
alias StandaloneHooks = doir.core.emit.StandaloneHooks;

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
	doir.core.emission.Contribution contribution; /// Isolated per-section byte buffers and relocations.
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
		doir.core.emission.Contribution.remapEntities(self.contribution, remap);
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
		hash = fp.algorithms.combine(hash, doir.core.emission.Contribution.contentHash(self.contribution));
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
		doir.core.emission.free(contribution);
	}
}

/// Whether `PlaceSections` gathers machine-code contributions (`binary`) or only lowered IR and static symbols (`structured`).
enum PlaceMode : ubyte {
	binary, /// Gather per-function `EmitFunction` contributions for native/VM targets.
	structured, /// Skip `EmitFunction` and expose lowered IR bodies directly for high-level targets (e.g. C11).
}

/// Bit-moveable memoization key for `PlaceSections`: one program root placed onto one target backend.
struct PlaceKey {
	mixin ecrs.relation.Relates!("program", "target");
	size_t targetIndex = 0; /// Per-target component index.
	PlaceMode mode = PlaceMode.binary; /// Binary vs structured placement mode.
}

/// Memoized value of `PlaceSections`: placed sections, symbols, and remaining unresolved import relocations.
struct PlacedResult {
	mixin ecrs.relation.Relates!"pendingAt" PendingRel;
	doir.core.lowering.Lowered outcome = doir.core.lowering.Lowered.done; /// Placement outcome.
	doir.core.emission.PlacedObject placed; /// Placed sections, symbols, and unresolved import relocations.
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
		doir.core.emission.PlacedObject.remapEntities(self.placed, remap);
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
		hash = fp.algorithms.combine(hash, doir.core.emission.PlacedObject.contentHash(self.placed));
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
		doir.core.emission.free(placed);
	}
}


/// Build-owned state shared across `LowerFunction`, `AllocateRegisters`, `EmitFunction`, and `PlaceSections`.
struct EmitState {
	doir.core.emit.EmitCore core; /// Query-free register profiles, stable label slots, and active machine-body state; owned.
	doir.core.emission.Mark baseMark; /// Snapshot of `emission` taken before placement sync, so incremental rebuilds start clean; owned.
	bool hasBaseMark = false; /// True once `baseMark` has been taken for this build.
	doir.core.emission.Emission* emission = null; /// Borrowed build emission, set by `doir.build` before queries run.
	doir.comptime.Host* comptime = null; /// Borrowed target-independent Mizu comptime host for `write_object`, set by `doir.build`.
	size_t runtimeLines = 0; /// Top-level runtime lines lowered by the latest `emitProgram`.
	size_t emittedFunctions = 0; /// Non-program function specializations emitted by the latest `emitProgram`.
	size_t emittedCalls = 0; /// Direct call sites emitted by the latest `emitProgram`.
	size_t emittedLabels = 0; /// Intra-function `place_label` statements emitted by the latest `emitProgram`.
	const(doir.core.emission.PlacedObject)* lastPlaced = null; /// Borrowed placed object cached by `PlaceSections` during the latest descent, or null.
	const(ecrs.registry.EntityId)[] exportedEntries = null; /// Routines exported by the active target across a `T-Bridge` or native library build (`O-Build`).
	bool emitProgramRoot = true; /// True when the active target runs top-level program statements; false on non-host targets or native libraries.
	bool useExportEntryHook = true; /// True when `exportedEntries` emit through `compiler_impl.export_entry` (`T-Bridge`); false for native `.so`/`.o` library exports.
	bool useExternalRegalloc = false; /// True while `lower_functions` emits from ECRS allocations written by a custom `bind_pass` allocator (`REG-Phys`).
	bool skipWriteObject = false; /// True during `doir check` so format byte serialization is skipped while semantics, lowering, regalloc, and section placement still validate.
	doir.core.lowering.BridgePredicate isBridgeCall = null; /// Optional predicate identifying cross-target bridge calls (`T-Order`, `T-Bridge`).
	ecrs.registry.EntityId function(void* context, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) @nogc nothrow resolveBridgeHook = null; /// Optional resolver returning `compiler_impl.bridges.<peer>.call` for cross-target calls (`T-Bridge`).
	void* bridgeContext = null; /// Opaque context forwarded to `isBridgeCall` and `resolveBridgeHook`.
}

/// Hook context binding `EmitState` and `doir.core.emission.Emission` for query compute callbacks.
struct EmitContext {
	EmitState* state = null; /// Borrowed `EmitState` on the active build.
	doir.core.emission.Emission* emission = null; /// Borrowed `Emission` on the active build.
}

version(unittest) package(doir) __gshared size_t emitCount = 0; /// Count of `EmitFunction.compute` executions for incremental tests.


// --- lifecycle ---------------------------------------------------------------

/// Frees all memory owned by `state`, leaving it empty.
///
/// Params:
///   state = Emit state to release.
/// Examples:
/// ---
/// EmitState state;
/// free(state);
/// assert(state.core.targets.isNull);
/// ---
void free(ref EmitState state) {
	doir.core.emit.free(state.core);
	fp.dynarray.free(state.baseMark.ends);
	state.hasBaseMark = false;
	state.emission = null;
	state.comptime = null;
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
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return doir.core.emit.functionKeysEqual(first, second); }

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
	static size_t keyHash(ref const Key key) @nogc nothrow { return doir.core.emit.functionKeyHash(key); }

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
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return doir.core.emit.functionKeysEqual(first, second); }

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
	static size_t keyHash(ref const Key key) @nogc nothrow { return doir.core.emit.functionKeyHash(key); }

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
	static bool keyEqual(ref const Key first, ref const Key second) @nogc nothrow { return doir.core.emit.functionKeysEqual(first, second); }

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
	static size_t keyHash(ref const Key key) @nogc nothrow { return doir.core.emit.functionKeyHash(key); }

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
			&& doir.core.emission.contributionEqual(first.contribution, second.contribution);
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
			&& doir.core.emission.placedEqual(first.placed, second.placed);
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


/// Per-descent state shared across compiler emission passes executed by `doir.passes.runSchedule` (`L-Lower`).
struct EmitPipeline {
	EmitState* state = null; /// Borrowed build emit state.
	doir.core.emission.Emission* emission = null; /// Borrowed build emission.
	fp.dynarray.DynamicArray!FunctionKey worklist; /// Reachable function specializations populated by `inline_functions`; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports; /// Referenced dynamic imports populated by `inline_functions`; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) loweredRoots; /// Detached `LoweredFunction.root` blocks populated by `inline_functions`; owned.
	const(doir.core.emission.PlacedObject)* placed = null; /// Placed object populated by `place_sections` for `write_object` / `jit_load_memory`.
	doir.core.jit_loader.LoadedImage* jitImage = null; /// Target `LoadedImage` populated by `jit_load_memory`, or null.
	doir.core.jit_loader.HostSymbolResolver jitResolver = null; /// Optional host symbol resolver forwarded to `jit_load_memory`.
	void* jitResolverContext = null; /// Opaque context forwarded to `jitResolver`.
	bool inlined = false; /// True once `inline_functions` has collected reachable lowered IR.
	bool abiLowered = false; /// True once `lower_abi` has run the target's `compiler_impl.lower_abi` pass.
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
		&& doir.passes.registerCompilerPass(registry, "lower_abi", &passLowerAbi)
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
/// static import doir.core.emission;
/// static import doir.core.lowering;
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
/// doir.core.emission.Emission emission;
/// immutable root = ecrs.context.addEntity(store);
/// assert(emitProgram(engine, state, emission, root, root, 0, "bad_pass", root) == doir.core.lowering.Lowered.failed);
/// ---
doir.core.lowering.Lowered emitProgram(ref doir.query.QueryEngine engine, ref EmitState state, ref doir.core.emission.Emission emission, ecrs.registry.EntityId program, ecrs.registry.EntityId target, size_t targetIndex, const(char)[] passes, ecrs.registry.EntityId edgeSite) {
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

private doir.passes.PassOutcome toPassOutcome(doir.core.lowering.Lowered outcome) {
	final switch (outcome) {
		case doir.core.lowering.Lowered.done: return doir.passes.PassOutcome.done;
		case doir.core.lowering.Lowered.pending: return doir.passes.PassOutcome.pending;
		case doir.core.lowering.Lowered.failed: return doir.passes.PassOutcome.failed;
	}
}

private doir.core.lowering.Lowered fromPassOutcome(doir.passes.PassOutcome outcome) {
	final switch (outcome) {
		case doir.passes.PassOutcome.done: return doir.core.lowering.Lowered.done;
		case doir.passes.PassOutcome.pending: return doir.core.lowering.Lowered.pending;
		case doir.passes.PassOutcome.failed: return doir.core.lowering.Lowered.failed;
	}
}

private struct BlockPassHookState {
	doir.passes.PassContext* context = null;
	bool* changed = null;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) executed;
}

// wrapper: `DemandHooks.runBlockPasses` callback running per-block `OPT-Block` schedules once before lowering flattens an annotated block
private bool runSingleBlockPassHook(void* rawState, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block) @trusted {
	auto hookState = cast(BlockPassHookState*) rawState;
	if (hookState is null || hookState.context is null || hookState.context.registry is null) return true;
	foreach (seen; fp.dynarray.slice(hookState.executed))
		if (seen == block) return true;
	if (!fp.dynarray.pushBack(hookState.executed, block)) {
		evaluation.refused = true;
		return false;
	}
	bool localChanged;
	localChanged = false;
	immutable outcome = doir.passes.runSingleBlockPass(*hookState.context.registry, *hookState.context, block, localChanged);
	if (localChanged && hookState.changed !is null) *hookState.changed = true;
	return outcome == doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passInlineFunctions(ref doir.passes.PassContext context, ref bool changed) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (pipeline.inlined) return doir.passes.PassOutcome.done;
	auto state = pipeline.state;
	auto emission = pipeline.emission;
	auto evaluation = context.evaluation;
	BlockPassHookState blockHookState;
	blockHookState.context = &context;
	blockHookState.changed = &changed;
	scope(exit) fp.dynarray.free(blockHookState.executed);
	immutable savedBlockHook = evaluation.demand.runBlockPasses;
	void* savedBlockContext;
	savedBlockContext = evaluation.demand.blockPassesContext;
	if (context.registry !is null) {
		evaluation.demand.runBlockPasses = &runSingleBlockPassHook;
		evaluation.demand.blockPassesContext = &blockHookState;
	}
	scope(exit) {
		evaluation.demand.runBlockPasses = savedBlockHook;
		evaluation.demand.blockPassesContext = savedBlockContext;
	}
	state.emission = emission;
	state.runtimeLines = 0;
	state.emittedFunctions = 0;
	state.emittedCalls = 0;
	state.emittedLabels = 0;
	state.lastPlaced = null;
	if (state.hasBaseMark) doir.core.emission.rewind(*emission, state.baseMark);
	if (!doir.core.emission.take(*emission, state.baseMark)) {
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
	if (discovered != doir.core.lowering.Lowered.done) return toPassOutcome(discovered);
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

private bool hasScalarAbiPassthrough(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	immutable flag = doir.core.emit.findTargetDecl(evaluation, target, "lower_abi_scalar_passthrough");
	if (flag == ecrs.registry.invalidEntity) return false;
	const value = doir.core.folding.valueOf(evaluation, flag);
	return !value.isNull && value.get.kind == doir.core.components.semantics.ComptimeKind.integer && value.get.bits != 0;
}

private bool typeNeedsAbiLowering(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId rawType) {
	if (rawType == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	immutable resolved = doir.core.types.through(*store, rawType);
	immutable shape = doir.core.types.shapeOf(*store, resolved);
	if (shape == doir.core.types.Shape.aggregate) return true;
	if (shape == doir.core.types.Shape.pointer) {
		const info = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, resolved);
		if (info is null) return false;
		if (info.kind == doir.core.components.types.PointerKind.array) return true;
		if (info.kind == doir.core.components.types.PointerKind.vector) {
			const laid = doir.core.types.layoutOf(evaluation, resolved, doir.core.positions.end);
			return laid.isNull || laid.get.size > 128;
		}
		return false;
	}
	if (shape == doir.core.types.Shape.base) {
		if ((doir.core.types.flagsAt(evaluation, resolved, doir.core.positions.end) & doir.core.components.ast.Flags.ExtendedFloat) != 0)
			return true;
		const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, resolved);
		immutable wordBits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : 64;
		return definition !is null && definition.size > wordBits;
	}
	return false;
}

private size_t registerArgLimitOf(const(doir.core.regalloc.RegisterProfile)* profile) {
	if (profile is null) return 0;
	if (profile.generalArgRegs.length == 0) return size_t.max;
	size_t limit = profile.generalArgRegs.length;
	if (profile.floatArgRegs.length > 0 && profile.floatArgRegs.length < limit) limit = profile.floatArgRegs.length;
	if (profile.vectorArgRegs.length > 0 && profile.vectorArgRegs.length < limit) limit = profile.vectorArgRegs.length;
	return limit;
}

private bool signatureNeedsAbiLowering(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, size_t regLimit) {
	auto store = evaluation.store;
	if (doir.core.attributes.effectiveAbiOf(*store, root) != ecrs.registry.invalidEntity)
		return true;
	if (const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, root))
		if (prov.source != ecrs.registry.invalidEntity && doir.core.attributes.effectiveAbiOf(*store, prov.source) != ecrs.registry.invalidEntity)
			return true;
	if ((doir.core.types.flagsAt(evaluation, root, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) != 0)
		return true;
	if (const returnType = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, root))
		if (typeNeedsAbiLowering(evaluation, returnType.type)) return true;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, root)) {
		const parameters = fp.dynarray.slice(inputs.related);
		if (parameters.length > regLimit) return true;
		foreach (parameter; parameters)
			if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter))
				if (typeNeedsAbiLowering(evaluation, typed.type)) return true;
	}
	return false;
}

private bool callStmtNeedsAbiLowering(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, size_t regLimit) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return false;
	immutable callee = doir.core.types.through(*store, call.callee);
	char[256] pathBuf;
	const stdPath = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	if (fp.string.startsWith(stdPath, "variadic.")) return true;
	if (stdPath == "return") {
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement))
			foreach (argument; fp.dynarray.slice(inputs.related))
				if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, argument))
					if (typeNeedsAbiLowering(evaluation, typed.type)) return true;
		return false;
	}
	if (stdPath.length != 0) return false;
	char[128] builtinBuf;
	if (doir.core.profile.builtinPath(evaluation, callee, builtinBuf).length != 0) return false;
	if (doir.core.attributes.effectiveAbiOf(*store, callee) != ecrs.registry.invalidEntity)
		return true;
	if ((doir.core.types.flagsAt(evaluation, callee, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) != 0)
		return true;
	if (const calleeType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee)) {
		ecrs.registry.EntityId fnSig = doir.core.types.through(*store, calleeType.type);
		if (const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, fnSig))
			if (ptrInfo.kind == doir.core.components.types.PointerKind.functionPointer)
				fnSig = doir.core.types.through(*store, ptrInfo.pointee);
		if ((doir.core.types.flagsAt(evaluation, fnSig, doir.core.positions.end) & doir.core.components.ast.Flags.RuntimeVariadic) != 0)
			return true;
	}
	if (const resultType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement))
		if (typeNeedsAbiLowering(evaluation, resultType.type)) return true;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement)) {
		const arguments = fp.dynarray.slice(inputs.related);
		if (arguments.length > regLimit) return true;
		foreach (argument; arguments)
			if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, argument))
				if (typeNeedsAbiLowering(evaluation, typed.type)) return true;
	}
	return false;
}

private bool rootNeedsAbiLowering(ref doir.core.evaluation.Evaluation evaluation, const(doir.core.regalloc.RegisterProfile)* profile, ecrs.registry.EntityId loweredRoot) {
	immutable regLimit = registerArgLimitOf(profile);
	if (signatureNeedsAbiLowering(evaluation, loweredRoot, regLimit)) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, loweredRoot);
	if (block is null) return false;
	foreach (statement; fp.dynarray.slice(block.related))
		if (callStmtNeedsAbiLowering(evaluation, statement, regLimit)) return true;
	return false;
}

private doir.passes.PassOutcome passLowerAbi(ref doir.passes.PassContext context, ref bool changed) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.abiLowered)
		return doir.passes.PassOutcome.done;
	auto evaluation = context.evaluation;
	immutable hook = doir.core.emit.findTargetHook(*evaluation, context.target, "lower_abi");
	if (hook == ecrs.registry.invalidEntity) {
		pipeline.abiLowered = true;
		return doir.passes.PassOutcome.done;
	}
	auto comptime = context.comptime !is null ? context.comptime : pipeline.state.comptime;
	if (comptime is null) {
		doir.core.evaluation.pending(*evaluation, context.edgeSite, "target `compiler_impl.lower_abi` requires a comptime host");
		return doir.passes.PassOutcome.pending;
	}
	immutable scalarPassthrough = hasScalarAbiPassthrough(*evaluation, context.target);
	doir.core.regalloc.RegisterProfile resolvedProfile;
	const(doir.core.regalloc.RegisterProfile)* profilePtr = null;
	if (scalarPassthrough && doir.core.emit.resolveAbiProfile(pipeline.state.core, context.target, ecrs.registry.invalidEntity, context.targetIndex, resolvedProfile))
		profilePtr = &resolvedProfile;
	immutable savedTimeout = comptime.timeout;
	if (savedTimeout <= 0.0) comptime.timeout = 30.0;
	scope(exit) comptime.timeout = savedTimeout;
	foreach (loweredRoot; context.loweredRoots) {
		const rootFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*evaluation.store, loweredRoot);
		if (rootFlags !is null && (rootFlags.flags & doir.core.components.ast.Flags.AbiLowered) != 0) continue;
		if (scalarPassthrough && profilePtr !is null && !rootNeedsAbiLowering(*evaluation, profilePtr, loweredRoot)) {
			auto mutableFlags = ecrs.context.ensureComponent!(doir.core.components.ast.Flags)(*evaluation.store, loweredRoot);
			if (mutableFlags !is null) mutableFlags.flags |= doir.core.components.ast.Flags.AbiLowered;
			continue;
		}
		immutable outcome = runLowerAbiRoot(*comptime, context, hook, loweredRoot, changed);
		if (outcome != doir.passes.PassOutcome.done) return outcome;
	}
	pipeline.abiLowered = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome runLowerAbiRoot(ref doir.comptime.Host comptime, ref doir.passes.PassContext context, ecrs.registry.EntityId hook, ecrs.registry.EntityId loweredRoot, ref bool changed) {
	auto evaluation = context.evaluation;
	immutable beforeMutations = evaluation.storeMutations;
	size_t beforeErrors = 0;
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) ++beforeErrors;
	immutable savedRewrite = evaluation.rewriteRoot;
	immutable savedTarget = evaluation.activeTarget;
	evaluation.rewriteRoot = loweredRoot;
	evaluation.activeTarget = cast(uint) context.targetIndex;
	scope(exit) {
		evaluation.rewriteRoot = savedRewrite;
		evaluation.activeTarget = savedTarget;
	}
	doir.core.components.semantics.Comptime[1] passed = [doir.core.components.semantics.Comptime([loweredRoot], 0, doir.core.components.semantics.ComptimeKind.entity)];
	doir.core.components.semantics.Comptime result;
	immutable ran = doir.comptime.evaluate(comptime, *evaluation, context.edgeSite, hook, passed[], result, doir.comptime.FailurePolicy.reportErrors);
	size_t afterErrors = 0;
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) ++afterErrors;
	if (ran == doir.core.host.HookResult.failed || afterErrors > beforeErrors)
		return doir.passes.PassOutcome.failed;
	if (ran == doir.core.host.HookResult.pending) return doir.passes.PassOutcome.pending;
	if (evaluation.storeMutations > beforeMutations) {
		changed = true;
		if (evaluation.verifyPasses) {
			doir.core.verify.VerifyOptions opts;
			opts.site = context.edgeSite;
			opts.passName = "lower_abi";
			opts.targetIndex = cast(uint) context.targetIndex;
			if (!doir.core.verify.verifyScope(*evaluation, loweredRoot, opts))
				return doir.passes.PassOutcome.failed;
		}
	}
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
		doir.core.regalloc.RegisterProfile callerProfile;
		immutable callerAbi = doir.core.attributes.effectiveAbiOf(*context.evaluation.store, functionKey.routine);
		if (!doir.core.emit.resolveAbiProfile(pipeline.state.core, functionKey.target, callerAbi, functionKey.targetIndex, callerProfile)) {
			context.evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
		if (!mirrorSourcePhysicalRegs(*context.evaluation, allocated.allocation, callerProfile, context.targetIndex))
			return doir.passes.PassOutcome.failed;
		const slot = doir.core.emit.ensureSlot(pipeline.state.core, *context.evaluation, functionKey);
		if (slot !is null && slot.symbol != ecrs.registry.invalidEntity) {
			if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.FrameLayout)(*context.evaluation.store, slot.symbol, context.targetIndex, doir.core.regalloc.frameLayoutOf(allocated.allocation))) {
				context.evaluation.refused = true;
				return doir.passes.PassOutcome.failed;
			}
			if (slot.symbol != functionKey.routine) {
				immutable effPers = doir.core.attributes.effectiveExceptionPersonalityOf(*context.evaluation.store, functionKey.routine);
				if (effPers != ecrs.registry.invalidEntity) {
					if (!ecrs.context.setComponent!(doir.core.components.types.ExceptionPersonality)(*context.evaluation.store, slot.symbol, doir.core.components.types.ExceptionPersonality([effPers]))) {
						context.evaluation.refused = true;
						return doir.passes.PassOutcome.failed;
					}
				}
			}
		}
	}
	pipeline.registersAssigned = true;
	return doir.passes.PassOutcome.done;
}

private uint calleeSavedSlotBytes(ref const doir.core.regalloc.RegisterProfile profile, uint reg) {
	if (profile.vectorSpillSlotBytes > 8) {
		foreach (fltReg; profile.floatRegs)
			if (fltReg == reg) return profile.vectorSpillSlotBytes;
		foreach (vecReg; profile.vectorRegs)
			if (vecReg == reg) return profile.vectorSpillSlotBytes;
	}
	return 8;
}

private bool mirrorSourcePhysicalRegs(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.regalloc.AllocationResult allocation, ref const doir.core.regalloc.RegisterProfile profile, size_t targetIndex) {
	uint savedBytes = 0;
	foreach (uint reg; 0 .. doir.core.regalloc.maxPhysicalRegs) {
		if ((allocation.usedCalleeSavedMask[reg / 64] & (1UL << (reg % 64))) != 0)
			savedBytes += calleeSavedSlotBytes(profile, reg);
	}
	immutable int frameBase = cast(int) (savedBytes + allocation.stackFrameBytes);
	auto store = evaluation.store;
	foreach (ref item; fp.dynarray.slice(allocation.assignments)) {
		const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, item.entity);
		if (prov is null || prov.source == ecrs.registry.invalidEntity || prov.source == item.entity) continue;
		doir.core.components.lowering.PhysicalReg mirrored = item.physicalReg;
		if (mirrored.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			mirrored.value = cast(uint) (cast(int) mirrored.value - frameBase);
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, prov.source, targetIndex, mirrored)) {
			evaluation.refused = true;
			return false;
		}
	}
	foreach (ref slot; fp.dynarray.slice(allocation.stackAllocations)) {
		const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, slot.statement);
		if (prov is null || prov.source == ecrs.registry.invalidEntity || prov.source == slot.statement) continue;
		immutable long disp = cast(long) slot.offset - cast(long) frameBase;
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.StackOffset)(*store, prov.source, targetIndex, doir.core.components.lowering.StackOffset(disp))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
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

private bool rootHasEcrsRegalloc(ref const ecrs.context.Context store, ecrs.registry.EntityId loweredRoot, size_t targetIndex) {
	if (doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(store, loweredRoot, targetIndex) !is null)
		return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, loweredRoot);
	if (block is null || fp.dynarray.size(block.related) == 0) return true;
	foreach (statement; fp.dynarray.slice(block.related))
		if (doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(store, statement, targetIndex) !is null)
			return true;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, loweredRoot)) {
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, loweredRoot)) {
			foreach (parameter; fp.dynarray.slice(inputs.related))
				if (doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(store, parameter, targetIndex) !is null)
					return true;
		}
	}
	return false;
}

private bool allLoweredRootsHaveEcrsRegalloc(ref const ecrs.context.Context store, const(ecrs.registry.EntityId)[] roots, size_t targetIndex) {
	if (roots.length == 0) return false;
	foreach (root; roots)
		if (!rootHasEcrsRegalloc(store, root, targetIndex)) return false;
	return true;
}

private bool mirrorSourcePhysicalRegsFromEcrs(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] roots, size_t targetIndex) {
	auto store = evaluation.store;
	foreach (root; roots) {
		const layout = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.FrameLayout)(*store, root, targetIndex);
		immutable int frameBase = layout is null ? 0 : cast(int) (layout.calleeSavedCount * 8 + layout.frameSize);
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, root)) {
			if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, root)) {
				foreach (parameter; fp.dynarray.slice(inputs.related))
					if (!mirrorOnePhysicalReg(evaluation, parameter, frameBase, targetIndex)) return false;
			}
		}
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, root)) {
			foreach (statement; fp.dynarray.slice(block.related))
				if (!mirrorOnePhysicalReg(evaluation, statement, frameBase, targetIndex)) return false;
		}
	}
	return true;
}

private bool mirrorOnePhysicalReg(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, int frameBase, size_t targetIndex) {
	auto store = evaluation.store;
	const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*store, entity);
	if (prov is null || prov.source == ecrs.registry.invalidEntity || prov.source == entity) return true;
	if (const phys = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, entity, targetIndex)) {
		doir.core.components.lowering.PhysicalReg mirrored = *phys;
		if (mirrored.kind == doir.core.components.lowering.PhysicalReg.Kind.spill)
			mirrored.value = cast(uint) (cast(int) mirrored.value - frameBase);
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, prov.source, targetIndex, mirrored)) {
			evaluation.refused = true;
			return false;
		}
	}
	if (const stackOff = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.StackOffset)(*store, entity, targetIndex)) {
		immutable long disp = stackOff.offset - cast(long) frameBase;
		if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.StackOffset)(*store, prov.source, targetIndex, doir.core.components.lowering.StackOffset(disp))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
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
	immutable bool useExternal = !pipeline.registersAssigned;
	if (useExternal) {
		if (!allLoweredRootsHaveEcrsRegalloc(*context.evaluation.store, fp.dynarray.slice(pipeline.loweredRoots), context.targetIndex)) {
			cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `lower_functions` requires `assign_registers` to run first", "add `assign_registers` (or a custom ECRS register allocator pass stamping `PhysicalRegister`/`FrameLayout`) before `lower_functions` in the lowering schedule");
			return doir.passes.PassOutcome.failed;
		}
		if (!mirrorSourcePhysicalRegsFromEcrs(*context.evaluation, fp.dynarray.slice(pipeline.loweredRoots), context.targetIndex))
			return doir.passes.PassOutcome.failed;
	}
	immutable savedExternal = pipeline.state.useExternalRegalloc;
	pipeline.state.useExternalRegalloc = useExternal;
	scope(exit) pipeline.state.useExternalRegalloc = savedExternal;
	foreach (functionKey; fp.dynarray.slice(pipeline.worklist)) {
		const emitted = doir.query.query!EmitFunction(*context.engine, functionKey);
		if (emitted is null) {
			context.evaluation.refused = true;
			return doir.passes.PassOutcome.failed;
		}
		if (emitted.outcome != doir.core.lowering.Lowered.done)
			return toPassOutcome(mapCoreOutcome(*context.evaluation, emitted.outcome, emitted.pendingAt, emitted.pendingReason));
	}
	pipeline.state.emittedFunctions = fp.dynarray.size(pipeline.worklist) > 0
		? (pipeline.state.emitProgramRoot ? fp.dynarray.size(pipeline.worklist) - 1 : fp.dynarray.size(pipeline.worklist))
		: 0;
	pipeline.loweredFunctions = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passPlaceSections(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.sectionsPlaced) return doir.passes.PassOutcome.done;
	immutable mode = pipeline.loweredFunctions ? PlaceMode.binary : PlaceMode.structured;
	const placed = doir.query.query!PlaceSections(*context.engine, PlaceKey([context.program, context.target], context.targetIndex, mode));
	if (placed is null) {
		context.evaluation.refused = true;
		return doir.passes.PassOutcome.failed;
	}
	if (placed.outcome != doir.core.lowering.Lowered.done)
		return toPassOutcome(mapCoreOutcome(*context.evaluation, placed.outcome, placed.pendingAt, placed.pendingReason));
	if (!doir.core.emission.syncPlacedSections(*pipeline.emission, placed.placed)
		|| !doir.core.emission.stampCodeSpans(*context.evaluation, placed.placed, context.targetIndex)) {
		context.evaluation.refused = true;
		return doir.passes.PassOutcome.failed;
	}
	pipeline.placed = &placed.placed;
	pipeline.state.lastPlaced = &placed.placed;
	pipeline.sectionsPlaced = true;
	return doir.passes.PassOutcome.done;
}

private doir.passes.PassOutcome passWriteObject(ref doir.passes.PassContext context, ref bool) @trusted {
	auto pipeline = cast(EmitPipeline*) context.driver;
	if (pipeline is null || pipeline.state is null || pipeline.emission is null) return doir.passes.PassOutcome.done;
	if (!pipeline.inlined || pipeline.state.runtimeLines == 0 || pipeline.objectWritten || pipeline.state.skipWriteObject) return doir.passes.PassOutcome.done;
	if (!pipeline.sectionsPlaced || pipeline.placed is null) {
		cast(void) failEmit(*context.evaluation, context.edgeSite, "L-Lower: `write_object` requires `place_sections` to run first", "add `place_sections` before `write_object` in the lowering schedule");
		return doir.passes.PassOutcome.failed;
	}
	pipeline.emission.placed = pipeline.placed;
	scope(exit) pipeline.emission.placed = null;
	immutable outcome = runWriteObject(*pipeline.state, *context.evaluation, context.program, context.target);
	if (outcome == doir.core.lowering.Lowered.done) pipeline.objectWritten = true;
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
	TargetRelocDispatchContext jitRelocContext;
	jitRelocContext = TargetRelocDispatchContext(pipeline.state, context.evaluation, pipeline.emission, context.target, context.edgeSite);
	if (!doir.core.jit_loader.loadImage(*pipeline.placed, *pipeline.jitImage, pipeline.jitResolver, pipeline.jitResolverContext, &jitTargetRelocationCallback, &jitRelocContext)) {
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
		doir.core.lowering.KeyEntry[doir.core.emit.maxSpecializationKeys] specKeys;
		foreach (i; 0 .. key.keyCount) specKeys[i] = doir.core.lowering.KeyEntry([key.keys[i].parameter], key.keys[i].value);
		result.outcome = doir.core.lowering.lowerFunction(*evaluation, key.routine, specKeys[0 .. key.keyCount], result.lowered, key.target, &reads);
	}
	if (result.outcome == doir.core.lowering.Lowered.done) {
		auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
		auto state = semantics.emitContext !is null ? cast(EmitState*) semantics.emitContext : null;
		if (!doir.core.lowering.threadEffectOrder(*evaluation, result.lowered, state !is null ? state.isBridgeCall : null, state !is null ? state.bridgeContext : null)) {
			evaluation.refused = true;
			result.outcome = doir.core.lowering.Lowered.failed;
		} else {
			assert(doir.core.lowering.verifyEffectOrder(*evaluation, result.lowered), "T-Order: lowered effect chain violated");
		}
	}
	if (result.outcome == doir.core.lowering.Lowered.pending) {
		result.pendingAt = evaluation.pendingAt;
		result.pendingReason = evaluation.pendingReason;
	}
	recordQueryLogs(engine, *evaluation, writes, reads, reported);
	return result;
}

private struct CalleeAbiResolverContext {
	EmitState* state = null;
	const(doir.core.lowering.LoweredFunction)* lowered = null;
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId callerAbi = ecrs.registry.invalidEntity;
	size_t targetIndex = 0;
}

private bool resolveCalleeAbiProfileCallback(void* rawContext, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref doir.core.regalloc.RegisterProfile calleeProfile) @trusted {
	auto context = cast(CalleeAbiResolverContext*) rawContext;
	if (context is null || context.state is null || context.lowered is null) return false;
	immutable calleeAbi = doir.core.emit.effectiveAbiOfCall(*evaluation.store, *context.lowered, statement);
	if (calleeAbi == context.callerAbi) return false;
	return doir.core.emit.resolveAbiProfile(context.state.core, context.target, calleeAbi, context.targetIndex, calleeProfile);
}

private bool resolveStatementClobbersCallback(void* rawContext, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId statement, ref ulong[doir.core.regalloc.maskWordCount] outMask) @trusted {
	auto context = cast(CalleeAbiResolverContext*) rawContext;
	if (context is null || context.lowered is null) return false;
	return doir.core.emit.resolveStatementEmitterClobbers(evaluation, *context.lowered, context.target, statement, outMask);
}

private AllocatedResult computeAllocateRegisters(ref doir.query.QueryEngine engine, FunctionKey key) {
	auto semantics = cast(doir.semantics.Semantics*) engine.semantics;
	auto evaluation = &semantics.evaluation;
	auto state = emitStateOf(*semantics);
	AllocatedResult result;
	const lowered = doir.query.query!LowerFunction(engine, key);
	if (lowered is null || lowered.outcome != doir.core.lowering.Lowered.done) return result;
	if (!doir.query.read(engine, key.target)) return result;

	immutable callerAbi = doir.core.attributes.effectiveAbiOf(*evaluation.store, key.routine);
	if (callerAbi != ecrs.registry.invalidEntity && !doir.query.read(engine, callerAbi)) return result;
	doir.core.regalloc.RegisterProfile profile;
	if (!doir.core.emit.resolveAbiProfile(state.core, key.target, callerAbi, key.targetIndex, profile)) {
		doir.query.fail(engine);
		return result;
	}
	auto resolverCtx = CalleeAbiResolverContext(state, &lowered.lowered, key.target, callerAbi, key.targetIndex);
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	immutable ok = doir.core.regalloc.allocate(*evaluation, lowered.lowered, profile, result.allocation, doir.core.regalloc.ComponentWrite.collectOnly, &resolveCalleeAbiProfileCallback, &resolverCtx, &resolveStatementClobbersCallback, &resolverCtx);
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
	auto frameLayout = doir.components.lowering.producePerTarget!(doir.components.lowering.FrameLayout)(engine, lowered.lowered.root, key.targetIndex);
	if (frameLayout is null) return result;
	*frameLayout = doir.core.regalloc.frameLayoutOf(result.allocation);
	foreach (ref slot; fp.dynarray.slice(result.allocation.stackAllocations)) {
		auto stackOff = doir.components.lowering.producePerTarget!(doir.components.lowering.StackOffset)(engine, slot.statement, key.targetIndex);
		if (stackOff is null) return result;
		*stackOff = doir.components.lowering.StackOffset(cast(long) slot.offset);
	}
	result.ok = true;
	return result;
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
	doir.core.regalloc.AllocationResult emptyAllocation;
	const(doir.core.regalloc.AllocationResult)* activeAllocation = &emptyAllocation;
	if (!state.useExternalRegalloc) {
		const allocated = doir.query.query!AllocateRegisters(engine, key);
		if (allocated is null || !allocated.ok) {
			result.outcome = doir.core.lowering.Lowered.failed;
			return result;
		}
		activeAllocation = &allocated.allocation;
	}
	auto emission = state.emission;
	assert(emission !is null, "EmitState.emission must be bound before EmitFunction runs");
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedReason = evaluation.pendingReason;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	scope(exit) {
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedReason;
	}
	doir.core.emit.StandaloneHooks hooks;
	bool useHooks = false;
	if (state.useExportEntryHook) {
		foreach (exported; state.exportedEntries) {
			if (exported == key.routine) {
				hooks.isExportedEntry = true;
				useHooks = true;
				break;
			}
		}
	}
	if (state.resolveBridgeHook !is null) {
		hooks.resolveBridgeHook = state.resolveBridgeHook;
		hooks.context = state.bridgeContext;
		useHooks = true;
	}
	result.outcome = doir.core.emit.emitBoundFunction(state.core, *evaluation, *emission, key, lowered.lowered, *activeAllocation, result.contribution, useHooks ? &hooks : null);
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
	fp.dynarray.DynamicArray!(doir.core.emission.PlacedContribution) items;
	fp.dynarray.DynamicArray!(doir.core.emission.PlacedCallTarget) callTargets;
	scope(exit) {
		fp.dynarray.free(worklist);
		fp.dynarray.free(imports);
		fp.dynarray.free(items);
		fp.dynarray.free(callTargets);
	}
	immutable discovered = collectReachable(engine, *state, *evaluation, programKey, worklist, imports, false);
	if (discovered != doir.core.lowering.Lowered.done) {
		result.outcome = discovered;
		result.pendingAt = evaluation.pendingAt;
		result.pendingReason = evaluation.pendingReason;
		transferDiagnostics(engine, *evaluation, reported);
		if (evaluation.refused) {
			evaluation.refused = false;
			doir.query.fail(engine);
		}
		return result;
	}
	if (!collectPlacedItems(engine, *state, *evaluation, key, fp.dynarray.slice(worklist), items, callTargets, result))
		return result;
	immutable useExportEntry = !state.emitProgramRoot && state.exportedEntries.length > 0;
	immutable entrySymbol = useExportEntry ? state.exportedEntries[0] : key.program;
	auto placeRelocContext = TargetRelocDispatchContext(state, evaluation, emission, key.target, key.program);
	immutable ok = doir.core.emission.placeSections(*evaluation, *emission, key.target, entrySymbol, fp.dynarray.slice(items), fp.dynarray.slice(imports), result.placed, fp.dynarray.slice(callTargets), &placeTargetRelocationCallback, &placeRelocContext, &mangleSymbolCallback, &placeRelocContext);
	result.outcome = ok ? doir.core.lowering.Lowered.done : doir.core.lowering.Lowered.failed;
	transferDiagnostics(engine, *evaluation, reported);
	if (evaluation.refused) {
		evaluation.refused = false;
		doir.query.fail(engine);
	}
	return result;
}

private bool collectPlacedItems(ref doir.query.QueryEngine engine, ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, PlaceKey key, const(FunctionKey)[] worklist, ref fp.dynarray.DynamicArray!(doir.core.emission.PlacedContribution) items, ref fp.dynarray.DynamicArray!(doir.core.emission.PlacedCallTarget) callTargets, ref PlacedResult result) {
	foreach (fnKey; worklist) {
		const lowered = doir.query.query!LowerFunction(engine, fnKey);
		if (lowered is null) {
			doir.query.fail(engine);
			result.outcome = doir.core.lowering.Lowered.failed;
			return false;
		}
		if (lowered.outcome != doir.core.lowering.Lowered.done) {
			result.outcome = lowered.outcome;
			result.pendingAt = lowered.pendingAt;
			result.pendingReason = lowered.pendingReason;
			return false;
		}
		const(doir.core.emission.Contribution)* contrib = null;
		if (key.mode == PlaceMode.binary) {
			const emitted = doir.query.query!EmitFunction(engine, fnKey);
			if (emitted is null) {
				doir.query.fail(engine);
				result.outcome = doir.core.lowering.Lowered.failed;
				return false;
			}
			if (emitted.outcome != doir.core.lowering.Lowered.done) {
				result.outcome = emitted.outcome;
				result.pendingAt = emitted.pendingAt;
				result.pendingReason = emitted.pendingReason;
				return false;
			}
			contrib = &emitted.contribution;
		}
		const slot = doir.core.emit.ensureSlot(state.core, evaluation, fnKey);
		if (slot is null || !fp.dynarray.pushBack(items, doir.core.emission.PlacedContribution(slot.symbol, contrib, lowered.lowered.root))) {
			doir.query.fail(engine);
			result.outcome = doir.core.lowering.Lowered.failed;
			return false;
		}
		if (!collectCallTargets(state, evaluation, fnKey, lowered.lowered, callTargets)) {
			doir.query.fail(engine);
			result.outcome = doir.core.lowering.Lowered.failed;
			return false;
		}
	}
	return true;
}

private bool collectCallTargets(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, FunctionKey callerKey, ref const doir.core.lowering.LoweredFunction lowered, ref fp.dynarray.DynamicArray!(doir.core.emission.PlacedCallTarget) callTargets) {
	foreach (ref calleeRef; fp.dynarray.slice(lowered.callees)) {
		ecrs.registry.EntityId targetSym = ecrs.registry.invalidEntity;
		if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, calleeRef.routine)) {
			targetSym = calleeRef.routine;
		} else {
			FunctionKey calleeKey;
			if (!doir.core.emit.buildCalleeKey(lowered, calleeRef, callerKey.target, callerKey.targetIndex, calleeKey))
				continue;
			const calleeSlot = doir.core.emit.ensureSlot(state.core, evaluation, calleeKey);
			if (calleeSlot is null) return false;
			targetSym = calleeSlot.symbol;
		}
		if (!fp.dynarray.pushBack(callTargets, doir.core.emission.PlacedCallTarget([calleeRef.callSite, targetSym])))
			return false;
	}
	return true;
}


// --- small helpers -----------------------------------------------------------

private EmitState* emitStateOf(ref doir.semantics.Semantics semantics) {
	assert(semantics.emitContext !is null, "semantics.emitContext must be set before emission queries run");
	return cast(EmitState*) semantics.emitContext;
}


private bool enqueueRoutineKey(ecrs.registry.EntityId routine, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist) {
	FunctionKey entryKey;
	entryKey.routine = routine;
	entryKey.target = rootKey.target;
	entryKey.targetIndex = rootKey.targetIndex;
	foreach (ref existing; fp.dynarray.slice(worklist))
		if (doir.core.emit.functionKeysEqual(existing, entryKey)) return true;
	return fp.dynarray.pushBack(worklist, entryKey);
}

// bounded: doir.core.limits.maxChain
private bool enqueueNamespaceRoutines(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, size_t depth = 0) {
	if (depth >= doir.core.limits.maxChain) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return true;
	foreach (child; fp.dynarray.slice(block.related)) {
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, child);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
			if (!enqueueNamespaceRoutines(store, child, rootKey, worklist, depth + 1)) return false;
			continue;
		}
		if (doir.core.evaluation.hasBody(store, child)) {
			if (!enqueueRoutineKey(child, rootKey, worklist)) return false;
		}
	}
	return true;
}

// bounded: `doir.core.limits.maxNesting`, nested namespace depth when locating an alias target function
private bool enqueueAliasTargetInBlock(ref const ecrs.context.Context store, ecrs.registry.EntityId blockEntity, doir.core.strings.StringId targetName, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, blockEntity);
	if (block is null) return true;
	foreach (child; fp.dynarray.slice(block.related)) {
		immutable target = doir.core.types.through(store, child);
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, target);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
			if (!enqueueAliasTargetInBlock(store, target, targetName, rootKey, worklist, depth + 1)) return false;
			continue;
		}
		if (!doir.core.evaluation.hasBody(store, target)) continue;
		const symName = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(store, target);
		const plainName = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, target);
		immutable matched = (symName !is null && symName.value == targetName) || (symName is null && plainName !is null && plainName.value == targetName);
		if (matched && !enqueueRoutineKey(target, rootKey, worklist)) return false;
	}
	return true;
}

private bool seedWorklist(ref const EmitState state, ref const doir.core.evaluation.Evaluation evaluation, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist) {
	if (state.emitProgramRoot && !fp.dynarray.pushBack(worklist, rootKey)) return false;
	foreach (exported; state.exportedEntries)
		if (!enqueueRoutineKey(exported, rootKey, worklist)) return false;
	// Keep `.init_array`/`.fini_array` hooks, custom-section declarations, `mark_used` items, and alias targets reachable (`O-Linker`).
	immutable metaId = ecrs.registry.componentId!(doir.core.components.types.LinkerMetadata)();
	auto metaStorage = metaId == fp.pointer.notFound ? null : ecrs.context.getStorage(*evaluation.store, metaId);
	if (metaStorage !is null) {
		foreach (owner; ecrs.storage.slotOwnersOf(*metaStorage)) {
			if (owner == ecrs.registry.invalidEntity) continue;
			const meta = ecrs.context.getComponent!(doir.core.components.types.LinkerMetadata)(*evaluation.store, owner);
			if (meta.aliasTarget != doir.core.strings.unnamed
				&& !enqueueAliasTargetInBlock(*evaluation.store, evaluation.program, meta.aliasTarget, rootKey, worklist, 0))
				return false;
			immutable hasInitOrSec = meta.initializationPriority != 0 || meta.sectionName != doir.core.strings.unnamed || meta.isUsed != 0;
			if (!hasInitOrSec) continue;
			const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*evaluation.store, owner);
			if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
				if (!enqueueNamespaceRoutines(*evaluation.store, owner, rootKey, worklist)) return false;
				continue;
			}
			if (doir.core.evaluation.hasBody(*evaluation.store, owner) && !enqueueRoutineKey(owner, rootKey, worklist))
				return false;
		}
	}
	return true;
}

private bool enqueueRelocationTarget(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetEntity, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports) {
	if (targetEntity == ecrs.registry.invalidEntity) return true;
	auto store = evaluation.store;
	if (doir.core.evaluation.hasBody(*store, targetEntity))
		return enqueueRoutineKey(targetEntity, rootKey, worklist);
	if (ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, targetEntity)
		|| ecrs.context.hasComponent!(doir.core.components.types.SectionPointer)(*store, targetEntity))
		return true;
	if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*store, targetEntity)
		|| doir.core.types.isExternDataDeclaration(*store, targetEntity)
		|| doir.core.types.isExternFunctionPrototype(*store, targetEntity)) {
		foreach (existing; fp.dynarray.slice(imports))
			if (existing == targetEntity) return true;
		return fp.dynarray.pushBack(imports, targetEntity);
	}
	return true;
}

private bool seedStaticRelocationTargets(ref doir.core.evaluation.Evaluation evaluation, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.StaticSlot)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(*evaluation.store, compId);
	if (storage is null) return true;
	foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
		if (owner == ecrs.registry.invalidEntity) continue;
		const slot = ecrs.context.getComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, owner);
		foreach (ref reloc; fp.dynarray.slice(slot.relocations))
			if (!enqueueRelocationTarget(evaluation, reloc.target, rootKey, worklist, imports)) return false;
		foreach (ref reloc; doir.core.std.memory.findStaticRelocations(evaluation.comptimeMemory, owner))
			if (!enqueueRelocationTarget(evaluation, reloc.target, rootKey, worklist, imports)) return false;
	}
	return true;
}

private doir.core.lowering.Lowered collectReachable(ref doir.query.QueryEngine engine, ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, FunctionKey rootKey, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports, bool recordStats) {
	if (!seedWorklist(state, evaluation, rootKey, worklist)) return refuseEmit(evaluation);
	if (!seedStaticRelocationTargets(evaluation, rootKey, worklist, imports)) return refuseEmit(evaluation);
	if (!state.emitProgramRoot) {
		if (recordStats) state.runtimeLines = fp.dynarray.size(worklist);
		if (fp.dynarray.size(worklist) == 0) return doir.core.lowering.Lowered.done;
	}
	for (size_t index = 0; index < fp.dynarray.size(worklist); ++index) {
		immutable current = worklist[index];
		const lowered = doir.query.query!LowerFunction(engine, current);
		if (lowered is null) {
			evaluation.refused = true;
			return doir.core.lowering.Lowered.failed;
		}
		if (lowered.outcome != doir.core.lowering.Lowered.done)
			return mapCoreOutcome(evaluation, lowered.outcome, lowered.pendingAt, lowered.pendingReason);
		if (state.emitProgramRoot && index == 0) {
			if (recordStats) state.runtimeLines = lowered.runtimeLines;
			if (lowered.runtimeLines == 0 && state.exportedEntries.length == 0) return doir.core.lowering.Lowered.done;
		}
		if (recordStats) state.emittedLabels += countPlaceLabels(evaluation, lowered.lowered.root);
		foreach (ref calleeRef; fp.dynarray.slice(lowered.lowered.callees)) {
			if (recordStats) ++state.emittedCalls;
			if (state.isBridgeCall !is null && state.isBridgeCall(state.bridgeContext, calleeRef.callSite, calleeRef.routine))
				continue;
			if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, calleeRef.routine)
				|| !doir.core.evaluation.hasBody(*evaluation.store, calleeRef.routine)) {
				bool seenImport = false;
				foreach (existing; fp.dynarray.slice(imports)) {
					if (existing == calleeRef.routine) seenImport = true;
				}
				if (!seenImport && !fp.dynarray.pushBack(imports, calleeRef.routine)) return refuseEmit(evaluation);
				continue;
			}
			FunctionKey calleeKey;
			if (!doir.core.emit.buildCalleeKey(lowered.lowered, calleeRef, current.target, current.targetIndex, calleeKey))
				return failEmit(evaluation, calleeRef.callSite, "C-Specialize: direct call exceeds maximum inline specialization arguments", "reduce the number of comptime parameters on this function");
			bool seen = false;
			foreach (ref existing; fp.dynarray.slice(worklist))
				if (doir.core.emit.functionKeysEqual(existing, calleeKey)) seen = true;
			if (!seen && !fp.dynarray.pushBack(worklist, calleeKey)) return refuseEmit(evaluation);
		}
		if (!enqueueFunctionAddresses(evaluation, lowered.lowered.root, current.target, current.targetIndex, worklist, imports))
			return refuseEmit(evaluation);
		if (lowered.lowered.hasUnwind && !enqueueDefaultUnwindRuntime(evaluation, current.routine, current.target, imports))
			return refuseEmit(evaluation);
		if (!enqueueExceptionPersonality(evaluation, current.routine, current.target, current.targetIndex, worklist, imports))
			return refuseEmit(evaluation);
	}
	return doir.core.lowering.Lowered.done;
}

private bool enqueueDefaultUnwindRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, ecrs.registry.EntityId target, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports) {
	auto store = evaluation.store;
	if (routine != ecrs.registry.invalidEntity && doir.core.attributes.effectiveExceptionPersonalityOf(*store, routine) == ecrs.registry.invalidEntity) {
		immutable personalitySym = doir.core.emit.findTargetDecl(evaluation, target, "unwind_personality");
		if (personalitySym != ecrs.registry.invalidEntity) {
			if (!ecrs.context.setComponent!(doir.core.components.types.ExceptionPersonality)(*store, routine, doir.core.components.types.ExceptionPersonality([personalitySym])))
				return false;
		}
	}
	immutable resumeSym = doir.core.emit.findTargetDecl(evaluation, target, "unwind_resume_symbol");
	if (resumeSym != ecrs.registry.invalidEntity) {
		foreach (existing; fp.dynarray.slice(imports))
			if (existing == resumeSym) return true;
		if (!fp.dynarray.pushBack(imports, resumeSym)) return false;
	}
	return true;
}

private bool enqueueExceptionPersonality(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, ecrs.registry.EntityId target, size_t targetIndex, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports) {
	if (routine == ecrs.registry.invalidEntity) return true;
	auto store = evaluation.store;
	immutable targetFn = doir.core.attributes.effectiveExceptionPersonalityOf(*store, routine);
	if (targetFn == ecrs.registry.invalidEntity) return true;
	if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*store, targetFn)) {
		foreach (existing; fp.dynarray.slice(imports))
			if (existing == targetFn) return true;
		return fp.dynarray.pushBack(imports, targetFn);
	}
	if (!doir.core.evaluation.hasBody(*store, targetFn)) return true;
	FunctionKey key;
	key.routine = targetFn;
	key.target = target;
	key.targetIndex = targetIndex;
	foreach (ref existing; fp.dynarray.slice(worklist))
		if (doir.core.emit.functionKeysEqual(existing, key)) return true;
	return fp.dynarray.pushBack(worklist, key);
}

private bool enqueueFunctionAddresses(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId loweredRoot, ecrs.registry.EntityId target, size_t targetIndex, ref fp.dynarray.DynamicArray!FunctionKey worklist, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) imports) {
	if (loweredRoot == ecrs.registry.invalidEntity) return true;
	auto store = evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, loweredRoot);
	if (block is null) return true;
	foreach (statement; fp.dynarray.slice(block.related)) {
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
		if (inputs is null) continue;
		foreach (operand; fp.dynarray.slice(inputs.related)) {
			const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, operand);
			if (constant is null || constant.kind != doir.core.components.semantics.ComptimeKind.staticPointer) continue;
			immutable targetEntity = constant.entity;
			if (targetEntity == ecrs.registry.invalidEntity) continue;
			if (doir.core.evaluation.hasBody(*store, targetEntity)) {
				FunctionKey addrKey;
				addrKey.routine = targetEntity;
				addrKey.target = target;
				addrKey.targetIndex = targetIndex;
				bool seen = false;
				foreach (ref existing; fp.dynarray.slice(worklist))
					if (doir.core.emit.functionKeysEqual(existing, addrKey)) { seen = true; break; }
				if (!seen && !fp.dynarray.pushBack(worklist, addrKey)) return false;
			} else if (!ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, targetEntity)
				&& !ecrs.context.hasComponent!(doir.core.components.types.SectionPointer)(*store, targetEntity)
				&& (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*store, targetEntity)
					|| doir.core.types.isExternDataDeclaration(*store, targetEntity)
					|| doir.core.types.isExternFunctionPrototype(*store, targetEntity))) {
				bool seenImport = false;
				foreach (existing; fp.dynarray.slice(imports))
					if (existing == targetEntity) { seenImport = true; break; }
				if (!seenImport && !fp.dynarray.pushBack(imports, targetEntity)) return false;
			}
		}
	}
	return true;
}

/// Runs a bundle level's `compiler_impl.write_bundle` over the build emission's populated `thinArtifacts` (`O-Bundle`).
///
/// Params:
///   state = Build emit state holding the comptime host.
///   evaluation = Active evaluation holding the bundle level.
///   site = Site entity for diagnostics (typically the program or bundle site).
///   bundleRoot = Bundle level root entity declaring `compiler_impl.write_bundle`.
///
/// Returns: Lowering outcome (`done`, `pending`, or `failed`).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.lowering;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EmitState state;
/// scope(exit) free(state);
/// assert(runWriteBundle(state, evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity) == doir.core.lowering.Lowered.failed);
/// ---
doir.core.lowering.Lowered runWriteBundle(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId bundleRoot) {
	immutable writer = doir.core.emit.findTargetHook(evaluation, bundleRoot, "write_bundle");
	if (writer == ecrs.registry.invalidEntity)
		return failEmit(evaluation, site, "O-Bundle: the bundle level has no `compiler_impl.write_bundle`", "declare `compiler_impl.write_bundle` in the bundle namespace");
	if (state.comptime !is null) {
		doir.core.components.semantics.Comptime ignored;
		immutable savedTimeout = state.comptime.timeout;
		if (savedTimeout <= 0.0) state.comptime.timeout = 30.0;
		scope(exit) state.comptime.timeout = savedTimeout;
		final switch (doir.comptime.evaluate(*state.comptime, evaluation, site, writer, null, ignored, doir.comptime.FailurePolicy.reportErrors)) {
			case doir.core.host.HookResult.done:
				return doir.core.lowering.Lowered.done;
			case doir.core.host.HookResult.pending:
				return doir.core.lowering.Lowered.pending;
			case doir.core.host.HookResult.failed:
				return doir.core.lowering.Lowered.failed;
		}
	}
	return mapCoreOutcome(evaluation, doir.core.emit.runZeroArgBody(state.core, evaluation, site, writer, bundleRoot), evaluation.pendingAt, evaluation.pendingReason);
}

private struct TargetRelocDispatchContext {
	EmitState* state = null;
	doir.core.evaluation.Evaluation* evaluation = null;
	doir.core.emission.Emission* emission = null;
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId fallbackSite = ecrs.registry.invalidEntity;
}

private doir.core.emission.TargetRelocationOutcome invokeTargetRelocationHook(ref TargetRelocDispatchContext context, ecrs.registry.EntityId site, size_t sectionHandle, ulong offset, ulong kind, ulong targetAddr, ulong placeAddr, long addend, ubyte* sectionBytes, size_t sectionSize) @trusted {
	if (context.state is null || context.evaluation is null || context.emission is null)
		return doir.core.emission.TargetRelocationOutcome.unresolved;
	immutable hook = doir.core.emit.findTargetHook(*context.evaluation, context.target, "apply_relocation");
	if (hook == ecrs.registry.invalidEntity)
		return doir.core.emission.TargetRelocationOutcome.unresolved;
	if (context.state.comptime is null) {
		return doir.core.emit.applyTargetRelocation(context.state.core, *context.evaluation, *context.emission, context.target, site, sectionHandle, offset, kind, targetAddr, placeAddr, addend, sectionBytes, sectionSize);
	}
	doir.core.emission.PatchOverlay savedOverlay;
	savedOverlay = context.emission.patchOverlay;
	context.emission.patchOverlay = doir.core.emission.PatchOverlay(sectionHandle, sectionBytes, sectionSize, true);
	scope(exit) context.emission.patchOverlay = savedOverlay;
	doir.core.components.semantics.Comptime[6] passed = [
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], sectionHandle, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], offset, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], kind, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], targetAddr, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], placeAddr, doir.core.components.semantics.ComptimeKind.integer),
		doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], cast(ulong) addend, doir.core.components.semantics.ComptimeKind.integer),
	];
	doir.core.components.semantics.Comptime result;
	final switch (doir.comptime.evaluate(*context.state.comptime, *context.evaluation, site, hook, passed[], result, doir.comptime.FailurePolicy.reportErrors)) {
		case doir.core.host.HookResult.done:
			immutable resolved = result.kind == doir.core.components.semantics.ComptimeKind.integer && result.bits != 0;
			return resolved ? doir.core.emission.TargetRelocationOutcome.resolved : doir.core.emission.TargetRelocationOutcome.unresolved;
		case doir.core.host.HookResult.pending, doir.core.host.HookResult.failed:
			return doir.core.emission.TargetRelocationOutcome.failed;
	}
}

private doir.core.emission.TargetRelocationOutcome placeTargetRelocationCallback(void* rawContext, ref doir.core.evaluation.Evaluation, ref const doir.core.emission.Relocation reloc, ulong targetAddr, ulong placeAddr, ubyte* sectionBytes, size_t sectionSize) @trusted {
	auto context = cast(TargetRelocDispatchContext*) rawContext;
	if (context is null) return doir.core.emission.TargetRelocationOutcome.unresolved;
	return invokeTargetRelocationHook(*context, reloc.site, reloc.section, reloc.offset, cast(ulong) reloc.kind, targetAddr, placeAddr, reloc.addend, sectionBytes, sectionSize);
}

private bool jitTargetRelocationCallback(void* rawContext, size_t sectionHandle, ulong offset, ulong kind, ulong targetAddr, ulong placeAddr, long addend, ubyte* sectionData, size_t sectionSize) @trusted {
	auto context = cast(TargetRelocDispatchContext*) rawContext;
	if (context is null) return false;
	return invokeTargetRelocationHook(*context, context.fallbackSite, sectionHandle, offset, kind, targetAddr, placeAddr, addend, sectionData, sectionSize)
		== doir.core.emission.TargetRelocationOutcome.resolved;
}

private ecrs.registry.EntityId resolveManglerFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId mangler) {
	auto store = evaluation.store;
	immutable resolved = doir.core.types.demandThrough(evaluation, mangler);
	if (resolved == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, resolved);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
		const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, resolved);
		if (block is null || evaluation.strings is null) return ecrs.registry.invalidEntity;
		foreach (child; fp.dynarray.slice(block.related)) {
			const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, child);
			if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "mangle")
				return doir.core.types.demandThrough(evaluation, child);
		}
		return ecrs.registry.invalidEntity;
	}
	return resolved;
}

private bool extractMangledName(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value, ref fp.string.String outName) @trusted {
	if (value.kind == doir.core.components.semantics.ComptimeKind.bytes && evaluation.strings !is null) {
		const text = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.bits));
		if (text.length == 0) return false;
		const copied = fp.string.clone(text);
		if (copied.isNull) {
			evaluation.refused = true;
			return false;
		}
		outName = fp.string.String(cast(char*) copied.get.ptr);
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.pointer && value.bits != 0) {
		fp.string.String buffer;
		scope(exit) fp.string.free(buffer);
		foreach (index; 0 .. 4096) {
			ulong byteVal;
			byteVal = 0;
			if (!doir.core.std.memory.checkedLoadScalar(evaluation.comptimeMemory, cast(const(ubyte)*) cast(size_t) (value.bits + index), 1, byteVal))
				return false;
			if (byteVal == 0) break;
			immutable char[1] character = [cast(char) byteVal];
			if (!fp.string.concatenate(buffer, character[])) {
				evaluation.refused = true;
				return false;
			}
		}
		if (fp.string.size(buffer) == 0) return false;
		outName = buffer;
		buffer = fp.string.String.init;
		return true;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.staticPointer) {
		const liveBytes = doir.core.std.memory.findStaticBytes(evaluation.comptimeMemory, value.entity);
		const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, value.entity);
		const raw = liveBytes.length != 0 ? liveBytes : (slot !is null ? fp.dynarray.slice(slot.bytes) : null);
		if (value.bits >= raw.length) return false;
		size_t end = cast(size_t) value.bits;
		while (end < raw.length && raw[end] != 0) ++end;
		if (end == value.bits) return false;
		const copied = fp.string.clone(cast(const(char)[]) raw[cast(size_t) value.bits .. end]);
		if (copied.isNull) {
			evaluation.refused = true;
			return false;
		}
		outName = fp.string.String(cast(char*) copied.get.ptr);
		return true;
	}
	return false;
}

private doir.core.emission.SymbolMangleOutcome mangleSymbolCallback(void* rawContext, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId mangler, ecrs.registry.EntityId entity, ref fp.string.String outName) @trusted {
	auto context = cast(TargetRelocDispatchContext*) rawContext;
	if (context is null || context.state is null) return doir.core.emission.SymbolMangleOutcome.unchanged;
	immutable manglerFn = resolveManglerFunction(evaluation, mangler);
	if (manglerFn == ecrs.registry.invalidEntity
		|| !doir.core.evaluation.ensureBodyHydrated(evaluation, manglerFn)
		|| !doir.core.evaluation.hasBody(*evaluation.store, manglerFn)) {
		cast(void) failEmit(evaluation, entity, "SYM-Mangle: symbol mangler must be a comptime function `(entity) -> byte_pointer` or a namespace exporting `mangle`", "pass a defined mangler function or namespace to `std.symbols.set_mangler`");
		return doir.core.emission.SymbolMangleOutcome.failed;
	}
	immutable savedReadOnly = evaluation.readOnlyIr;
	evaluation.readOnlyIr = true;
	scope(exit) evaluation.readOnlyIr = savedReadOnly;
	doir.core.components.semantics.Comptime[1] passed = [
		doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity),
	];
	doir.core.components.semantics.Comptime result;
	doir.core.host.HookResult outcome = doir.core.host.HookResult.pending;
	if (context.state.comptime !is null) {
		outcome = doir.comptime.evaluate(*context.state.comptime, evaluation, entity, manglerFn, passed[], result, doir.comptime.FailurePolicy.reportErrors);
	} else {
		doir.core.comptime.ComptimeRunner fallback;
		scope(exit) doir.core.comptime.free(fallback);
		outcome = doir.core.comptime.evaluate(fallback, evaluation, entity, manglerFn, passed[], result, doir.core.comptime.FailurePolicy.reportErrors);
	}
	if (outcome != doir.core.host.HookResult.done) {
		if (outcome == doir.core.host.HookResult.pending)
			cast(void) failEmit(evaluation, entity, "SYM-Mangle: symbol mangler function could not be evaluated at comptime", "ensure the mangler uses only comptime-supported operations and returns a `byte_pointer`");
		return doir.core.emission.SymbolMangleOutcome.failed;
	}
	if (!extractMangledName(evaluation, result, outName)) {
		if (!evaluation.refused)
			cast(void) failEmit(evaluation, entity, "SYM-Mangle: symbol mangler must return a non-empty `byte_pointer`", "return a non-empty string built with `compiler.builder.string_concat` or a string literal");
		return doir.core.emission.SymbolMangleOutcome.failed;
	}
	return doir.core.emission.SymbolMangleOutcome.mangled;
}

private doir.core.lowering.Lowered runWriteObject(ref EmitState state, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program, ecrs.registry.EntityId target) {
	immutable writer = doir.core.emit.findTargetHook(evaluation, target, "write_object");
	if (writer == ecrs.registry.invalidEntity)
		return failEmit(evaluation, program, "O-Format: the host target has no `compiler_impl.write_object`, so the program's code is never written", "paste an executable format into the host's backend namespace beside its machine");
	if (state.comptime !is null) {
		doir.core.components.semantics.Comptime ignored;
		immutable savedTimeout = state.comptime.timeout;
		if (savedTimeout <= 0.0) state.comptime.timeout = 30.0;
		scope(exit) state.comptime.timeout = savedTimeout;
		version(DoirPhaseProfile) { static import bc.thread; static import fp.io; immutable tw0 = bc.thread.monotonicNanoseconds(); }
		immutable outcome = doir.comptime.evaluate(*state.comptime, evaluation, program, writer, null, ignored, doir.comptime.FailurePolicy.reportErrors);
		version(DoirPhaseProfile) cast(void) fp.io.print(fp.io.Console.error, "[PROF] write_object (comptime.evaluate): ", (bc.thread.monotonicNanoseconds() - tw0) / 1_000_000, "ms\n");
		final switch (outcome) {
			case doir.core.host.HookResult.done:
				return doir.core.lowering.Lowered.done;
			case doir.core.host.HookResult.pending:
				return doir.core.lowering.Lowered.pending;
			case doir.core.host.HookResult.failed:
				return doir.core.lowering.Lowered.failed;
		}
	}
	return mapCoreOutcome(evaluation, doir.core.emit.runZeroArgBody(state.core, evaluation, program, writer, target), evaluation.pendingAt, evaluation.pendingReason);
}


private size_t countTopLevelRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, program);
	if (block is null) return 0;
	size_t count = 0;
	foreach (entry; fp.dynarray.slice(block.related))
		if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*evaluation.store, entry)) ++count;
	return count;
}

/// Returns true when `program` has at least one top-level `Runtime` statement.
///
/// Params:
///   evaluation = Active evaluation holding the store.
///   program = Program root block entity.
///
/// Returns: True if `program` contains any top-level `Runtime` statement.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = ecrs.context.addEntity(store);
/// assert(!hasTopLevelRuntime(evaluation, root));
/// ---
package(doir) bool hasTopLevelRuntime(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	return countTopLevelRuntime(evaluation, program) != 0;
}

private size_t countPlaceLabels(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, root);
	if (block is null) return 0;
	size_t count = 0;
	foreach (statement; fp.dynarray.slice(block.related)) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
		if (call is null) continue;
		immutable callee = doir.core.types.through(*evaluation.store, call.callee);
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

private doir.core.lowering.Lowered mapCoreOutcome(ref doir.core.evaluation.Evaluation evaluation, doir.core.lowering.Lowered outcome, ecrs.registry.EntityId pendingAt, string pendingReason) {
	if (outcome == doir.core.lowering.Lowered.pending && evaluation.pendingAt == ecrs.registry.invalidEntity && pendingAt != ecrs.registry.invalidEntity)
		doir.core.evaluation.pending(evaluation, pendingAt, pendingReason);
	return outcome;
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
