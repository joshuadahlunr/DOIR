/// Core lowering (`roadmap.md` Phase 8): lowers a resolved function or program root into a detached flat standard-DOIR `Block` in the libECRS store, keeping the structured source function untouched.
/// Comptime expressions fold, `always_inline` and block-taking calls splice, and structured `std.if` / `std.while` / `std.for` flatten to `std.place_label`, `std.jump_to`, `std.jump_to_if`, and straight-line `Call` declarations.
/// Scalar value-yielding runtime `std.if` lowers through `std.copy` + `compiler.assembler.share_register` (`REG-Share`) so the joined value stays in one register; aggregate `std.if` lowers through a stack cell.
/// Unless `compiler.disable_lowering_provenance()` is active, every created entity carries `LoweredFrom` linking back to its structured source entity and region role (`E-Remap`).
///
/// Examples:
/// ---
/// assert(isIntrinsicPrimitive("integer.add"));
/// assert(isIntrinsicPrimitive("pointers.load"));
/// assert(!isIntrinsicPrimitive("add"));
/// ---
module doir.core.lowering;

static import diagnose;
static import doir.core.attributes;
static import doir.core.compiles;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_names;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.algorithm.sorting;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Outcome of lowering one function or program root into flat standard DOIR.
enum Lowered : ubyte {
	done, /// Lowering succeeded and populated `LoweredFunction`.
	pending, /// Lowering met a construct this core lowerer does not handle yet (`evaluation.pendingAt` set).
	failed, /// Lowering found a semantic error (reported in `evaluation.diagnostics`) or allocation refusal (`evaluation.refused`).
}

/// Execution mode for `lowerFunction`: target runtime emission or in-process comptime evaluation (`C-Interpret`, `C-IsComptime`).
enum LowerMode : ubyte {
	runtime, /// Lowering for runtime codegen (`std.is_comptime_evaluation() == 0`, enforces `WF-ToRuntime` and `C-Term`).
	comptime, /// Lowering for in-process comptime execution (`std.is_comptime_evaluation() == 1`, allows constant operands/returns and dynamic `compiler.*` calls).
}

/// Maximum nesting depth of inlined functions and spliced blocks (`REC-Bound`).
enum size_t maxDepth = 64;

/// Maximum number of fixed host-bridge arguments passed across FFI/JIT entrypoints (`lowering` supports up to `doir.core.limits.maxPack` call arguments dynamically).
enum size_t maxArguments = 16;

/// Maximum number of formal parameters on one lowered function.
enum size_t maxFormal = 256;

/// One comptime specialization argument bound to a callee's formal parameter (`C-Specialize`).
struct KeyEntry {
	mixin ecrs.relation.Relates!"parameter" ParamRel;
	doir.core.components.semantics.Comptime value; /// Comptime value bound to `parameter`.

	/// Remaps entity ids in `parameter` and `value` (`E-Remap`).
	///
	/// Params:
	///   self = Key entry to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// KeyEntry entry = KeyEntry([1]);
	/// immutable ecrs.registry.EntityId[2] remap = [0, 3];
	/// KeyEntry.remapEntities(entry, remap[]);
	/// assert(entry.parameter == 3);
	/// ---
	static void remapEntities(ref KeyEntry self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		ParamRel.remapEntities(self, remap);
		doir.core.components.semantics.Comptime.remapEntities(self.value, remap);
	}
}

/// Direct runtime call target discovered while lowering a function body (`L-Embed`, `C-Specialize`).
struct CalleeReference {
	mixin ecrs.relation.Relates!("callSite", "routine");
	size_t keyStart; /// Starting index in `LoweredFunction.calleeKeys`.
	size_t keyCount; /// Number of specialization `KeyEntry` values for this call.
}

/// Detached flat standard-DOIR representation of one lowered function or program root in the libECRS store.
/// None of `created` is added to any source-visible scope or `NameIndex`; release all detached entities with `free` (or `freeArrays` when a query owns them).
struct LoweredFunction {
	mixin ecrs.relation.Relates!("source", "root", "returnType") HeaderRel;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) parameters; /// Detached runtime parameter entities in declaration order.
	fp.dynarray.DynamicArray!CalleeReference callees; /// Direct non-inlined callees reached from this body.
	fp.dynarray.DynamicArray!KeyEntry calleeKeys; /// Flat storage of specialization keys referenced by `callees`.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) indirectCalls; /// Lowered indirect call statement entities (`FP-Call`).
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) created; /// Every detached entity owned by this lowered function.
	bool provenanceRecorded; /// True if `LoweredFrom` components were attached to `created`.
	bool isComptime; /// True if lowered in `LowerMode.comptime` for in-process comptime execution.
	bool isRuntimeVariadic; /// True if the source function type carries `Flags.RuntimeVariadic` (`F-Pack`).
	bool hasUnwind; /// True if the lowered function contains exception cleanup landing pads or `UnwindLsda` call sites (`B-Defer`).

	/// Remaps every entity id held inside `self` (`E-Remap`).
	///
	/// Params:
	///   self = Lowered function to remap in place.
	///   remap = Entity remapping table.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// LoweredFunction lowered;
	/// lowered.source = 1;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 4];
	/// LoweredFunction.remapEntities(lowered, remap[]);
	/// assert(lowered.source == 4);
	/// ---
	static void remapEntities(ref LoweredFunction self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		HeaderRel.remapEntities(self, remap);
		foreach (ref id; fp.dynarray.slice(self.parameters)) {
			auto slot = ecrs.relation.Relation!1([id]);
			ecrs.relation.Relation!1.remapEntities(slot, remap);
			id = slot.related[0];
		}
		foreach (ref callee; fp.dynarray.slice(self.callees)) CalleeReference.remapEntities(callee, remap);
		foreach (ref entry; fp.dynarray.slice(self.calleeKeys)) KeyEntry.remapEntities(entry, remap);
		foreach (ref id; fp.dynarray.slice(self.indirectCalls)) {
			auto slot = ecrs.relation.Relation!1([id]);
			ecrs.relation.Relation!1.remapEntities(slot, remap);
			id = slot.related[0];
		}
		foreach (ref id; fp.dynarray.slice(self.created)) {
			auto slot = ecrs.relation.Relation!1([id]);
			ecrs.relation.Relation!1.remapEntities(slot, remap);
			id = slot.related[0];
		}
	}
}


// --- public API --------------------------------------------------------------

/// Controls whether `hasRoutineFlag` checks only the routine and its type, or also enclosing namespaces along `Parent`.
enum FlagScope : ubyte {
	declarationOnly, /// Check `routine` and its resolved function type only.
	inheritNamespaces, /// Also walk enclosing `Parent` namespaces (e.g. `Flags.NoRedZone`).
}

/// Tests whether routine entity `routine` carries `flagBit` directly, on its resolved function type, or (when `flagScope == FlagScope.inheritNamespaces`) on an enclosing namespace (`REG-Phys`, `B-Naked`).
///
/// Params:
///   evaluation = Core evaluation holding the store.
///   routine = Function declaration entity to inspect.
///   flagBit = Single-bit mask from `doir.core.components.ast.Flags`.
///   flagScope = Whether to inherit the flag from enclosing namespaces.
///
/// Returns: `true` if `flagBit` is active on `routine`.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!hasRoutineFlag(evaluation, ecrs.registry.invalidEntity, doir.core.components.ast.Flags.Naked));
/// ---
bool hasRoutineFlag(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, ulong flagBit, FlagScope flagScope = FlagScope.declarationOnly) {
	if (routine == ecrs.registry.invalidEntity || evaluation.store is null) return false;
	auto store = evaluation.store;
	if (const ownFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, routine))
		if ((ownFlags.flags & flagBit) != 0) return true;
	immutable fnType = functionTypeOf(evaluation, routine);
	if (fnType != ecrs.registry.invalidEntity && (doir.core.types.flagsAt(evaluation, fnType, doir.core.positions.end) & flagBit) != 0)
		return true;
	if (flagScope != FlagScope.inheritNamespaces) return false;
	ecrs.registry.EntityId cursor = routine;
	foreach (_; 0 .. doir.core.limits.maxChain) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == cursor) break;
		cursor = parent.parent;
		if (const nsFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, cursor))
			if ((nsFlags.flags & flagBit) != 0) return true;
	}
	return false;
}

/// Whether `path` below `std` is an intrinsic core primitive emitted directly in flat standard DOIR rather than inlined from `standard.emulated.doir` (`T-Intrinsic`).
///
/// Params:
///   path = Dot-separated path beneath `std` (e.g. `"integer.add"`, `"pointers.load"`).
///
/// Returns: `true` if `path` is handled directly by the core backends.
///
/// Examples:
/// ---
/// assert(isIntrinsicPrimitive("float.multiply"));
/// assert(isIntrinsicPrimitive("stack.allocate"));
/// assert(isIntrinsicPrimitive("copy"));
/// assert(!isIntrinsicPrimitive("types.size_bits"));
/// ---
bool isIntrinsicPrimitive(const(char)[] path) {
	if (path.length == 0) return false;
	if (fp.string.startsWith(path, "integer.") || fp.string.startsWith(path, "float.") || fp.string.startsWith(path, "would_overflow.") || fp.string.startsWith(path, "vector.") || fp.string.startsWith(path, "atomics.") || fp.string.startsWith(path, "memory."))
		return true;
	if (fp.string.startsWith(path, "pointers.") || fp.string.startsWith(path, "stack."))
		return true;
	if (fp.string.startsWith(path, "variadic."))
		return path != "variadic.available";
	if (path == "unwind.enter_landing_pad" || path == "unwind.resume")
		return true;
	static immutable string[27] exact = [
		"return", "block_result", "run_block", "if", "while", "for",
		"place_label", "jump_to", "jump_to_if", "jump_table", "halt",
		"unreachable", "assume", "expect", "prefetch",
		"comptime_to_runtime", "copy",
		"bitwise_and", "bitwise_or", "bitwise_xor", "bitwise_not",
		"shift_left", "shift_right", "logical_and", "logical_or", "logical_not",
		"reinterpret_bits",
	];
	foreach (name; exact)
		if (path == name) return true;
	return path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert"
		|| path == "square_root" || path == "is_infinite" || path == "is_not_a_number"
		|| path == "types.field_pointer";
}

private bool isDispatchedBitwiseOrShift(const(char)[] path) {
	return path == "bitwise_and" || path == "bitwise_or" || path == "bitwise_xor"
		|| path == "bitwise_not" || path == "shift_left" || path == "shift_right";
}

private bool isInlineDispatchedBitwiseOrShift(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] path) {
	if (!isDispatchedBitwiseOrShift(path) || !doir.core.evaluation.hasBody(*evaluation.store, callee))
		return false;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee);
	return typed !is null
		&& (doir.core.types.flagsAt(evaluation, doir.core.types.through(*evaluation.store, typed.type), doir.core.positions.end) & doir.core.components.ast.Flags.Inline) != 0;
}

private bool isIntrinsicCallee(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] path) {
	if (isInlineDispatchedBitwiseOrShift(evaluation, callee, path))
		return false;
	return isIntrinsicPrimitive(path);
}

/// Lowers function `routine` (optionally specialized by `specializationKey`) into a detached flat standard-DOIR `Block` in `evaluation.store`.
/// Leaves the structured source function untouched; releases partial detached entities on failure or pending.
///
/// Params:
///   evaluation = Core evaluation holding the store, strings, positions, and levels.
///   routine = Structured source function entity (must carry `ast.Block` and a function `TypeOf`).
///   specializationKey = Comptime parameter bindings for `C-Specialize` (empty for ordinary non-specialized functions).
///   lowered = Output `LoweredFunction` populated on `Lowered.done`.
///   targetHost = Optional host target backend root for resolving target machine emitters and OS bodies, or `invalidEntity` for core-profile lowering.
///   reads = Optional read log recording source entities inspected during lowering, or null.
///   mode = Runtime codegen mode or in-process comptime execution mode.
///
/// Returns: `Lowered.done`, `Lowered.pending`, or `Lowered.failed`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// LoweredFunction lowered;
/// assert(lowerFunction(evaluation, ecrs.context.addEntity(store), null, lowered) == Lowered.failed);
/// ---
Lowered lowerFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, const(KeyEntry)[] specializationKey, ref LoweredFunction lowered, ecrs.registry.EntityId targetHost = ecrs.registry.invalidEntity, doir.core.evaluation.ReadLog* reads = null, LowerMode mode = LowerMode.runtime) {
	assert(evaluation.store !is null, "evaluation must have a store");

	if (evaluation.demand.createEntity is null) free(*evaluation.store, lowered);
	else freeArrays(lowered);
	if (evaluation.poisoned)
		return failLowering(evaluation, routine, "S-Error: cannot lower code containing poisoned `compiler.error_type` bindings", "fix the earlier syntax or type error before generating code");
	auto store = evaluation.store;
	if (!doir.core.evaluation.read(evaluation, reads, routine)) return Lowered.failed;
	doir.core.types.demand(evaluation, routine);
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, routine))
		return Lowered.failed;
	immutable functionType = functionTypeOf(evaluation, routine);
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, routine) || functionType == ecrs.registry.invalidEntity)
		return failLowering(evaluation, routine, "L-Lower: cannot lower a declaration that is not a defined function", "pass a function declaration with a body");

	State state;
	state.evaluation = &evaluation;
	state.lowered = &lowered;
	state.targetHost = targetHost;
	state.reads = reads;
	state.mode = mode;
	state.recordProvenance = !evaluation.disableLoweringProvenance;
	state.targetSupportsUnwind = mode == LowerMode.runtime && targetSupportsUnwind(evaluation, targetHost);
	state.handles = collectHandles(evaluation, targetHost);
	scope(exit) freeState(state);

	lowered.source = routine;
	lowered.provenanceRecorded = state.recordProvenance;
	lowered.isComptime = mode == LowerMode.comptime;
	lowered.isRuntimeVariadic = doir.core.types.isRuntimeVariadicFunctionType(evaluation, functionType);
	lowered.root = createDetached(state, routine, doir.core.components.lowering.RegionRole.statement);
	if (lowered.root == ecrs.registry.invalidEntity) return abortLowering(evaluation, lowered);
	if (!setDetached!(doir.core.components.ast.Block)(state, lowered.root, doir.core.components.ast.Block()))
		return abortLowering(evaluation, lowered);
	if (lowered.isRuntimeVariadic && !setDetached!(doir.core.components.ast.Flags)(state, lowered.root, doir.core.components.ast.Flags(doir.core.components.ast.Flags.RuntimeVariadic)))
		return abortLowering(evaluation, lowered);
	immutable bound = bindFunctionParameters(state, routine, functionType, specializationKey);
	if (bound != Lowered.done) return abortLowering(evaluation, lowered, bound);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	lowered.returnType = returned is null ? doir.core.resolution.builtinNamed(evaluation, "void") : resolveTypeEntity(state, doir.core.types.through(*store, returned.type));

	immutable savedRuntimeStage = evaluation.loweringRuntime;
	evaluation.loweringRuntime = mode == LowerMode.runtime;
	scope(exit) evaluation.loweringRuntime = savedRuntimeStage;
	immutable bool pushedTrace = specializationKey.length > 0;
	if (pushedTrace)
		doir.core.evaluation.pushComptimeTrace(evaluation, routine, routine, doir.core.evaluation.ComptimeTraceKind.specialization);
	scope(exit) if (pushedTrace) doir.core.evaluation.popComptimeTrace(evaluation);
	Yield yield;
	immutable result = lowerBlockEntity(state, routine, 0, RegionMode.functionBody, yield);
	if (result != Lowered.done) return abortLowering(evaluation, lowered, result);
	if (fp.dynarray.size(state.moveSites) > 0 && !verifyLoweredMoves(state))
		return abortLowering(evaluation, lowered);

	if (!attachLoweredSignature(state, lowered)) return abortLowering(evaluation, lowered);
	validateInvariants(*store, lowered);
	return Lowered.done;
}

/// Lowers the top-level `Runtime` statements of program root `program` into a detached flat zero-argument standard-DOIR function.
///
/// Params:
///   evaluation = Core evaluation holding the store, strings, positions, and levels.
///   program = Root block entity whose `Runtime`-marked statements form the entry script (`L-Entry`).
///   lowered = Output `LoweredFunction` populated on `Lowered.done`.
///   targetHost = Optional host target backend root for resolving target machine emitters and OS bodies, or `invalidEntity` for core-profile lowering.
///   reads = Optional read log recording source entities inspected during lowering, or null.
///
/// Returns: `Lowered.done`, `Lowered.pending`, or `Lowered.failed`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// LoweredFunction lowered;
/// assert(lowerProgram(evaluation, ecrs.context.addEntity(store), lowered) == Lowered.failed);
/// ---
Lowered lowerProgram(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program, ref LoweredFunction lowered, ecrs.registry.EntityId targetHost = ecrs.registry.invalidEntity, doir.core.evaluation.ReadLog* reads = null) {
	assert(evaluation.store !is null, "evaluation must have a store");

	if (evaluation.demand.createEntity is null) free(*evaluation.store, lowered);
	else freeArrays(lowered);
	if (evaluation.poisoned)
		return failLowering(evaluation, program, "S-Error: cannot lower code containing poisoned `compiler.error_type` bindings", "fix the earlier syntax or type error before generating code");
	auto store = evaluation.store;
	if (!doir.core.evaluation.read(evaluation, reads, program)) return Lowered.failed;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, program))
		return failLowering(evaluation, program, "L-Lower: program root has no block to lower", "pass a parsed program root block");

	State state;
	state.evaluation = &evaluation;
	state.lowered = &lowered;
	state.targetHost = targetHost;
	state.reads = reads;
	state.recordProvenance = !evaluation.disableLoweringProvenance;
	state.targetSupportsUnwind = targetSupportsUnwind(evaluation, targetHost);
	state.handles = collectHandles(evaluation, targetHost);
	scope(exit) freeState(state);

	lowered.source = program;
	lowered.returnType = doir.core.resolution.builtinNamed(evaluation, "void");
	lowered.provenanceRecorded = state.recordProvenance;
	lowered.root = createDetached(state, program, doir.core.components.lowering.RegionRole.statement);
	if (lowered.root == ecrs.registry.invalidEntity) return abortLowering(evaluation, lowered);
	if (!setDetached!(doir.core.components.ast.Block)(state, lowered.root, doir.core.components.ast.Block()))
		return abortLowering(evaluation, lowered);
	if (lowered.isRuntimeVariadic && !setDetached!(doir.core.components.ast.Flags)(state, lowered.root, doir.core.components.ast.Flags(doir.core.components.ast.Flags.RuntimeVariadic)))
		return abortLowering(evaluation, lowered);
	if (!precreateLabels(state, program)) return abortLowering(evaluation, lowered);
	immutable savedRuntimeStage = evaluation.loweringRuntime;
	evaluation.loweringRuntime = true;
	scope(exit) evaluation.loweringRuntime = savedRuntimeStage;
	immutable entryCount = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, program).related);
	for (size_t index = 0; index < entryCount; ++index) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, program).related[index];
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, entry)) continue;
		if (!state.targetSupportsUnwind) {
			immutable skipTo = unwindRegionEndIndex(evaluation, program, index);
			if (skipTo != 0) {
				index = skipTo - 1;
				continue;
			}
		}
		if (!doir.core.evaluation.read(evaluation, reads, entry)) return abortLowering(evaluation, lowered);
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			const found = lookUpValueOrOperand(state, entry);
			if (!found.isNull) {
				Binding bound = found.get;
				bound.source = entry;
				if (!pushBinding(state, bound)) return abortLowering(evaluation, lowered);
			}
			continue;
		}
		Yield yield;
		immutable loweredLine = lowerLine(state, entry, 0, RegionMode.functionBody, yield);
		if (loweredLine != Lowered.done) return abortLowering(evaluation, lowered, loweredLine);
	}
	if (fp.dynarray.size(state.moveSites) > 0 && !verifyLoweredMoves(state))
		return abortLowering(evaluation, lowered);

	if (!attachLoweredSignature(state, lowered)) return abortLowering(evaluation, lowered);
	validateInvariants(*store, lowered);
	return Lowered.done;
}

private bool attachLoweredSignature(ref State state, ref LoweredFunction lowered) {
	if (lowered.root == ecrs.registry.invalidEntity) return true;
	doir.core.components.ast.FunctionInputs inputs;
	foreach (parameter; fp.dynarray.slice(lowered.parameters)) {
		if (!fp.dynarray.pushBack(inputs.related, parameter)) {
			fp.dynarray.free(inputs.related);
			return false;
		}
	}
	if (!setDetached!(doir.core.components.ast.FunctionInputs)(state, lowered.root, inputs)) {
		fp.dynarray.free(inputs.related);
		return false;
	}
	return setDetached!(doir.core.components.ast.FunctionReturn)(state, lowered.root, doir.core.components.ast.FunctionReturn([lowered.returnType]));
}

/// Removes every detached entity owned by `lowered` from `store` and frees all owned arrays, leaving `lowered` empty.
///
/// Params:
///   store = Entity store containing the detached entities.
///   lowered = Lowered function to release.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// LoweredFunction lowered;
/// free(store, lowered);
/// assert(lowered.root == ecrs.registry.invalidEntity);
/// ---
void free(ref ecrs.context.Context store, ref LoweredFunction lowered) {
	foreach_reverse (entity; fp.dynarray.slice(lowered.created))
		if (entity != ecrs.registry.invalidEntity) cast(void) ecrs.context.removeEntity(store, entity);
	freeArrays(lowered);
}

/// Whether lowered statement `statement` is an indirect call through a runtime function pointer (`FP-Call`).
///
/// Params:
///   lowered = Detached lowered function owning `statement`.
///   statement = Lowered call statement entity id.
///
/// Returns: `true` if `statement` was emitted as a runtime indirect call.
///
/// Examples:
/// ---
/// LoweredFunction empty;
/// assert(!isIndirectCall(empty, 0));
/// ---
bool isIndirectCall(ref const LoweredFunction lowered, ecrs.registry.EntityId statement) {
	foreach (item; fp.dynarray.slice(lowered.indirectCalls))
		if (item == statement) return true;
	return false;
}

/// Frees the owned arrays inside `lowered` without removing detached entities from the store, for query-owned lowering values whose entities live in `CreatedEntities`.
///
/// Params:
///   lowered = Lowered function whose heap arrays to release.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// LoweredFunction lowered;
/// freeArrays(lowered);
/// assert(lowered.root == ecrs.registry.invalidEntity);
/// ---
void freeArrays(ref LoweredFunction lowered) {
	fp.dynarray.free(lowered.parameters);
	fp.dynarray.free(lowered.callees);
	fp.dynarray.free(lowered.calleeKeys);
	fp.dynarray.free(lowered.indirectCalls);
	fp.dynarray.free(lowered.created);
	lowered = LoweredFunction.init;
}

/// Callback reporting whether a lowered direct call `callee` crosses targets as a `T-Bridge` barrier (`T-Order`).
alias BridgePredicate = bool function(void* context, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) @nogc nothrow;

/// Threads internal `EffectEdge` state tokens through every lowered statement in `lowered`, preserving lexical `C-Order` within a target and placing an explicit `EffectKind.bridgeBarrier` on every cross-target `T-Bridge` call (`T-Order`).
///
/// Params:
///   evaluation = Core evaluation owning the store and string table.
///   lowered = Detached lowered function whose statements receive `EffectEdge` components.
///   isBridge = Optional callback returning true for cross-target bridge call sites, or null.
///   bridgeContext = Opaque context forwarded to `isBridge`.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// LoweredFunction lowered;
/// assert(threadEffectOrder(evaluation, lowered));
/// assert(verifyEffectOrder(evaluation, lowered));
/// ---
bool threadEffectOrder(ref doir.core.evaluation.Evaluation evaluation, ref const LoweredFunction lowered, BridgePredicate isBridge = null, void* bridgeContext = null) {
	if (lowered.root == ecrs.registry.invalidEntity || evaluation.store is null) return true;
	auto store = evaluation.store;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, lowered.root);
	if (block is null) return true;
	ecrs.registry.EntityId previous = ecrs.registry.invalidEntity;
	foreach (statement; fp.dynarray.slice(block.related)) {
		immutable kind = classifyStatementEffect(evaluation, lowered, statement, isBridge, bridgeContext);
		if (kind == doir.core.components.lowering.EffectKind.pure_) continue;
		if (!ecrs.context.setComponent!(doir.core.components.lowering.EffectEdge)(*store, statement, doir.core.components.lowering.EffectEdge([previous], kind))) {
			evaluation.refused = true;
			return false;
		}
		previous = statement;
	}
	return true;
}

/// Verifies that every effectful statement in `lowered` forms an unbroken, strictly forward `EffectEdge` chain and that every `bridgeBarrier` orders all preceding effects before all subsequent effects (`T-Order`).
///
/// Params:
///   evaluation = Core evaluation owning the store.
///   lowered = Lowered function to verify.
///
/// Returns: True if the `EffectEdge` chain is valid.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// LoweredFunction lowered;
/// assert(verifyEffectOrder(evaluation, lowered));
/// ---
bool verifyEffectOrder(ref const doir.core.evaluation.Evaluation evaluation, ref const LoweredFunction lowered) {
	if (lowered.root == ecrs.registry.invalidEntity || evaluation.store is null) return true;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root);
	if (block is null) return true;
	ecrs.registry.EntityId expectedPrev = ecrs.registry.invalidEntity;
	foreach (statement; fp.dynarray.slice(block.related)) {
		const edge = ecrs.context.findComponent!(doir.core.components.lowering.EffectEdge)(*evaluation.store, statement);
		if (edge is null) continue;
		if (edge.previous != expectedPrev) return false;
		expectedPrev = statement;
	}
	return true;
}

private doir.core.components.lowering.EffectKind classifyStatementEffect(ref doir.core.evaluation.Evaluation evaluation, ref const LoweredFunction lowered, ecrs.registry.EntityId statement, BridgePredicate isBridge, void* bridgeContext) {
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement);
	if (call is null) return doir.core.components.lowering.EffectKind.pure_;
	immutable callee = doir.core.types.through(*evaluation.store, call.callee);
	if (isBridge !is null && isBridge(bridgeContext, statement, callee))
		return doir.core.components.lowering.EffectKind.bridgeBarrier;
	foreach (ref direct; fp.dynarray.slice(lowered.callees)) {
		if (direct.callSite != statement) continue;
		if (isBridge !is null && isBridge(bridgeContext, statement, direct.routine))
			return doir.core.components.lowering.EffectKind.bridgeBarrier;
		return doir.core.components.lowering.EffectKind.call;
	}
	if (isIndirectCall(lowered, statement))
		return doir.core.components.lowering.EffectKind.call;
	char[256] pathBuf;
	const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
	if (path.length == 0)
		return doir.core.components.lowering.EffectKind.call;
	if (fp.string.startsWith(path, "os.") || path == "diagnostics.assert" || path == "halt" || path == "unreachable" || path == "assume" || path == "prefetch" || fp.string.startsWith(path, "unwind."))
		return doir.core.components.lowering.EffectKind.osEffect;
	if (path == "pointers.load_volatile" || path == "pointers.store_volatile")
		return doir.core.components.lowering.EffectKind.volatileIo;
	if (fp.string.startsWith(path, "atomics."))
		return doir.core.components.lowering.EffectKind.atomic;
	if (path == "pointers.store" || path == "pointers.store_field" || path == "stack.store" || path == "stack.push" || path == "stack.restore"
		|| path == "memory.copy" || path == "memory.move" || path == "memory.set"
		|| path == "integer.add_with_carry" || path == "integer.subtract_with_borrow")
		return doir.core.components.lowering.EffectKind.memoryWrite;
	if (path == "pointers.load" || path == "pointers.load_field" || path == "stack.load" || path == "memory.compare")
		return doir.core.components.lowering.EffectKind.memoryRead;
	return doir.core.components.lowering.EffectKind.pure_;
}

/// Asserts structural invariants of `lowered` in `store`: every statement in `lowered.root` is a flat standard-DOIR `Call` parented to `lowered.root`, and `LoweredFrom` presence matches `provenanceRecorded`.
///
/// Params:
///   store = Entity store to inspect.
///   lowered = Lowered function to validate.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// LoweredFunction empty;
/// validateInvariants(store, empty);
/// ---
void validateInvariants(ref const ecrs.context.Context store, ref const LoweredFunction lowered) {
	if (lowered.root == ecrs.registry.invalidEntity) {
		assert(fp.dynarray.size(lowered.parameters) == 0, "empty lowered function has no parameters");
		assert(fp.dynarray.size(lowered.callees) == 0, "empty lowered function has no callees");
		assert(fp.dynarray.size(lowered.indirectCalls) == 0, "empty lowered function has no indirect calls");
		assert(fp.dynarray.size(lowered.created) == 0, "empty lowered function owns no entities");
		return;
	}
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(store, lowered.root);
	assert(block !is null, "lowered root entity has an ast.Block component");
	assert(ecrs.context.hasComponent!(doir.core.components.lowering.LoweredFrom)(store, lowered.root) == lowered.provenanceRecorded, "root provenance presence matches flag");
	foreach (statement; fp.dynarray.slice(block.related)) {
		assert(ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, statement), "lowered statement is a standard DOIR Call");
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, statement);
		assert(parent !is null, "lowered statement has Parent");
		assert(parent.parent == lowered.root, "lowered statement is parented to lowered root");
		assert(ecrs.context.hasComponent!(doir.core.components.lowering.LoweredFrom)(store, statement) == lowered.provenanceRecorded, "statement provenance presence matches flag");
	}
}


// --- helpers: environment and std handles ------------------------------------

private enum BindingKind : ubyte {
	comptime,
	runtime,
	label,
}

private struct Binding {
	ecrs.registry.EntityId source = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId loweredEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
	BindingKind kind = BindingKind.comptime;
	bool fromBindArguments = false;
	size_t scopeDepth = 0;
}

private struct DeferEntry {
	ecrs.registry.EntityId cleanupBlock = ecrs.registry.invalidEntity;
	size_t scopeDepth = 0;
	size_t inlineDepth = 0;
	bool returnOnly = false;
}

private enum DeferExitKind : ubyte {
	blockOrJump,
	return_,
}

private struct MoveSite {
	ecrs.registry.EntityId statement = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId movedEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId sourceLine = ecrs.registry.invalidEntity;
	bool isStackSlot = false;
}

private struct AggregateOrigin {
	ecrs.registry.EntityId valueEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId backingCell = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId aggType = ecrs.registry.invalidEntity;
	bool hasFields = false;
	size_t fieldOffset = 0;
	size_t fieldCount = 0;
}

private struct StandardHandles {
	ecrs.registry.EntityId placeLabel = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId jumpTo = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId jumpToIf = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId logicalNot = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId bitwiseNot = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId copy = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId comptimeToRuntime = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId shareRegister = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId stackAllocate = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointersLoad = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointersStore = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointersLoadField = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointersStoreField = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointersElementPointer = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId integerAdd = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId reinterpretBits = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId numbersFloatConvert = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId numbersWiden = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId returnOp = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId u1Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId i32Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId u32Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId f64Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId pointerSizedType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId entityType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId labelType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId voidType = ecrs.registry.invalidEntity;
}

private enum RegionMode : ubyte {
	functionBody,
	directSplice,
	branchSplice,
}

private struct InlineReturnTarget {
	ecrs.registry.EntityId exitLabel = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId joinEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId joinCell = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId resultType = ecrs.registry.invalidEntity;
	bool used;
}

private struct Yield {
	bool yielded;
	bool returned;
	bool emittedReturn;
	Binding value;
}

private struct ExternSymbolEntry {
	doir.core.strings.StringId symbol;
	ecrs.registry.EntityId definition;
}

private struct ExternLevelCache {
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!ExternSymbolEntry entries;
}

private struct State {
	doir.core.evaluation.Evaluation* evaluation;
	LoweredFunction* lowered;
	ecrs.registry.EntityId targetHost = ecrs.registry.invalidEntity;
	doir.core.evaluation.ReadLog* reads = null;
	StandardHandles handles;
	fp.dynarray.DynamicArray!Binding bindings;
	fp.dynarray.DynamicArray!DeferEntry defers;
	fp.dynarray.DynamicArray!MoveSite moveSites;
	fp.dynarray.DynamicArray!AggregateOrigin aggregateOrigins;
	fp.dynarray.DynamicArray!Binding aggregateFieldBindings;
	fp.dynarray.DynamicArray!ExternLevelCache externLevels;
	size_t scopeDepth;
	size_t dynamicDepth;
	size_t inlineDepth;
	InlineReturnTarget* inlineTarget = null;
	LowerMode mode = LowerMode.runtime;
	bool recordProvenance = true;
	bool targetSupportsUnwind = false;
}

private void freeState(ref State state) {
	fp.dynarray.free(state.bindings);
	fp.dynarray.free(state.defers);
	fp.dynarray.free(state.moveSites);
	fp.dynarray.free(state.aggregateOrigins);
	fp.dynarray.free(state.aggregateFieldBindings);
	foreach (ref cache; fp.dynarray.slice(state.externLevels))
		fp.dynarray.free(cache.entries);
	fp.dynarray.free(state.externLevels);
}

private Lowered failLowering(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, string message, string hint) {
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, message, hint);
	return Lowered.failed;
}

private Lowered refuseLowering(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return Lowered.failed;
}

private Lowered abortLowering(ref doir.core.evaluation.Evaluation evaluation, ref LoweredFunction lowered, Lowered outcome = Lowered.failed) {
	if (evaluation.demand.createEntity is null) free(*evaluation.store, lowered);
	else freeArrays(lowered);
	return outcome;
}

private ecrs.registry.EntityId childNamed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, const(char)[] name) {
	if (parent == ecrs.registry.invalidEntity || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == name) return entry;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findStd(ref doir.core.evaluation.Evaluation evaluation, scope const(char[])[] path...) {
	if (evaluation.strings is null || path.length == 0 || path.length >= 8) return ecrs.registry.invalidEntity;
	const(char)[][8] full;
	full[0] = "std";
	foreach (i, seg; path) full[i + 1] = seg;
	foreach (level; fp.dynarray.slice(evaluation.levels)) {
		immutable found = findPathAny(evaluation, level, full[0 .. path.length + 1]);
		if (found != ecrs.registry.invalidEntity) return doir.core.types.through(*evaluation.store, found);
	}
	return ecrs.registry.invalidEntity;
}

// bounded: `segments.length`
private ecrs.registry.EntityId findPathAny(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char[])[] segments) {
	if (block == ecrs.registry.invalidEntity || segments.length == 0 || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != segments[0]) continue;
		if (segments.length == 1) return entry;
		immutable found = findPathAny(evaluation, entry, segments[1 .. $]);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId findCompiler(ref doir.core.evaluation.Evaluation evaluation, scope const(char[])[] path...) {
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId current = childNamed(evaluation, levels[$ - 1], "compiler");
	if (current == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	foreach (segment; path) {
		current = childNamed(evaluation, current, segment);
		if (current == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	}
	return doir.core.types.through(*evaluation.store, current);
}

private ecrs.registry.EntityId findMachineBaseType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost, const(char)[] name) {
	const(char[])[2] machinePath = ["machine", name];
	if (targetHost != ecrs.registry.invalidEntity) {
		immutable onTarget = findPathAny(evaluation, targetHost, machinePath[]);
		if (onTarget != ecrs.registry.invalidEntity) {
			immutable resolved = doir.core.types.demandThrough(evaluation, onTarget);
			if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved))
				return resolved;
		}
	}
	foreach (level; fp.dynarray.slice(evaluation.levels)) {
		immutable onLevel = findPathAny(evaluation, level, machinePath[]);
		if (onLevel == ecrs.registry.invalidEntity) continue;
		immutable resolved = doir.core.types.demandThrough(evaluation, onLevel);
		if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved))
			return resolved;
	}
	ecrs.registry.EntityId fromStd = findStd(evaluation, "numbers", name);
	if (fromStd == ecrs.registry.invalidEntity) fromStd = findStd(evaluation, name);
	if (fromStd == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable resolvedStd = doir.core.types.demandThrough(evaluation, fromStd);
	return ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolvedStd)
		? resolvedStd : ecrs.registry.invalidEntity;
}

private StandardHandles collectHandles(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost) {
	StandardHandles handles;
	handles.placeLabel = findStd(evaluation, "place_label");
	handles.jumpTo = findStd(evaluation, "jump_to");
	handles.jumpToIf = findStd(evaluation, "jump_to_if");
	handles.logicalNot = findStd(evaluation, "logical_not");
	handles.bitwiseNot = findStd(evaluation, "integer", "bitwise_not");
	if (handles.bitwiseNot == ecrs.registry.invalidEntity)
		handles.bitwiseNot = findStd(evaluation, "bitwise_not");
	handles.copy = findStd(evaluation, "copy");
	handles.comptimeToRuntime = findStd(evaluation, "comptime_to_runtime");
	handles.shareRegister = findCompiler(evaluation, "assembler", "share_register");
	handles.stackAllocate = findStd(evaluation, "stack", "allocate");
	handles.pointersLoad = findStd(evaluation, "pointers", "load");
	handles.pointersStore = findStd(evaluation, "pointers", "store");
	handles.pointersLoadField = findStd(evaluation, "pointers", "load_field");
	handles.pointersStoreField = findStd(evaluation, "pointers", "store_field");
	handles.pointersElementPointer = findStd(evaluation, "pointers", "element_pointer");
	handles.integerAdd = findStd(evaluation, "integer", "add");
	handles.reinterpretBits = findStd(evaluation, "reinterpret_bits");
	handles.numbersFloatConvert = findStd(evaluation, "numbers", "float_convert");
	handles.numbersWiden = findStd(evaluation, "numbers", "widen");
	handles.returnOp = findStd(evaluation, "return");
	if (handles.returnOp == ecrs.registry.invalidEntity)
		handles.returnOp = findCompiler(evaluation, "return");
	handles.u1Type = findMachineBaseType(evaluation, targetHost, "u1");
	handles.i32Type = findMachineBaseType(evaluation, targetHost, "i32");
	handles.u32Type = findMachineBaseType(evaluation, targetHost, "u32");
	handles.f64Type = findMachineBaseType(evaluation, targetHost, "f64");
	handles.pointerSizedType = findMachineBaseType(evaluation, targetHost, "pointer_sized");
	handles.entityType = findStd(evaluation, "meta", "entity");
	if (handles.entityType == ecrs.registry.invalidEntity)
		handles.entityType = findCompiler(evaluation, "entity");
	handles.labelType = findCompiler(evaluation, "label");
	if (handles.labelType == ecrs.registry.invalidEntity)
		handles.labelType = handles.entityType;
	handles.voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	return handles;
}

private ecrs.registry.EntityId functionTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, routine);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable type = doir.core.types.through(*evaluation.store, declared.type);
	doir.core.types.demand(evaluation, type);
	return doir.core.types.shapeOf(*evaluation.store, type) == doir.core.types.Shape.function_ ? type : ecrs.registry.invalidEntity;
}


// --- helpers: detached entity creation ---------------------------------------

private bool setDetached(C)(ref State state, ecrs.registry.EntityId entity, C value) {
	if (!ecrs.context.setComponent!C(*state.evaluation.store, entity, value)) {
		state.evaluation.refused = true;
		return false;
	}
	return doir.core.evaluation.wrote!C(*state.evaluation, entity);
}

private ecrs.registry.EntityId createDetached(ref State state, ecrs.registry.EntityId source, doir.core.components.lowering.RegionRole role) {
	auto store = state.evaluation.store;
	immutable entity = doir.core.evaluation.createEntity(*state.evaluation, source);
	if (entity == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(state.lowered.created, entity)) {
		if (entity != ecrs.registry.invalidEntity && state.evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, entity);
		state.evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (state.recordProvenance && !setDetached!(doir.core.components.lowering.LoweredFrom)(state, entity, doir.core.components.lowering.LoweredFrom([source], role)))
		return ecrs.registry.invalidEntity;
	return entity;
}

private ecrs.registry.EntityId createComptimeHolder(ref State state, ecrs.registry.EntityId source, ecrs.registry.EntityId type, doir.core.components.semantics.Comptime value) {
	immutable holder = createDetached(state, source, doir.core.components.lowering.RegionRole.statement);
	if (holder == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!setDetached!(doir.core.components.ast.Parent)(state, holder, doir.core.components.ast.Parent([state.lowered.root]))
		|| !setDetached!(doir.core.components.semantics.Comptime)(state, holder, value))
		return ecrs.registry.invalidEntity;
	immutable isTypedValue = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_ || value.kind == doir.core.components.semantics.ComptimeKind.vector || doir.core.components.semantics.isWideNumberKind(value.kind);
	immutable resolvedType = type != ecrs.registry.invalidEntity ? type : (isTypedValue ? value.entity : ecrs.registry.invalidEntity);
	if (resolvedType != ecrs.registry.invalidEntity && !setDetached!(doir.core.components.ast.TypeOf)(state, holder, doir.core.components.ast.TypeOf([resolvedType])))
		return ecrs.registry.invalidEntity;
	return holder;
}

private ecrs.registry.EntityId emitCallStatement(ref State state, ecrs.registry.EntityId source, ecrs.registry.EntityId callee, ecrs.registry.EntityId resultType, const(ecrs.registry.EntityId)[] arguments, doir.core.components.lowering.RegionRole role = doir.core.components.lowering.RegionRole.statement) {
	immutable statement = createDetached(state, source, role);
	if (statement == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!populateCall(state, statement, callee, resultType, arguments)) return ecrs.registry.invalidEntity;
	if (!appendStatement(state, statement)) return ecrs.registry.invalidEntity;
	return statement;
}

private ecrs.registry.EntityId mapLoweredLabelTarget(ref const State state, ecrs.registry.EntityId rawTarget) {
	ecrs.registry.EntityId mapped = doir.core.types.through(*state.evaluation.store, rawTarget);
	if (const bound = findBinding(state, rawTarget)) {
		if (bound.loweredEntity != ecrs.registry.invalidEntity) mapped = bound.loweredEntity;
		else if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity) mapped = bound.value.entity;
	} else if (const boundThrough = findBinding(state, mapped)) {
		if (boundThrough.loweredEntity != ecrs.registry.invalidEntity) mapped = boundThrough.loweredEntity;
		else if (boundThrough.kind == BindingKind.comptime && boundThrough.value.kind == doir.core.components.semantics.ComptimeKind.entity) mapped = boundThrough.value.entity;
	}
	return mapped;
}

private const(doir.core.components.lowering.UnwindLsda)* findSourceUnwindLsda(ref const State state, ecrs.registry.EntityId source) {
	auto store = state.evaluation.store;
	if (const active = doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.UnwindLsda)(*store, source, state.evaluation.activeTarget))
		return active;
	if (state.evaluation.activeTarget != 0)
		return doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.UnwindLsda)(*store, source, 0);
	return null;
}

private bool propagateUnwindLsda(ref State state, ecrs.registry.EntityId source, ecrs.registry.EntityId statement) {
	if (!state.targetSupportsUnwind) return true;
	const existing = findSourceUnwindLsda(state, source);
	if (existing is null || existing.landingPad == ecrs.registry.invalidEntity) return true;
	immutable mappedPad = mapLoweredLabelTarget(state, existing.landingPad);
	if (mappedPad == ecrs.registry.invalidEntity) return true;
	immutable entry = doir.core.components.lowering.UnwindLsda([mappedPad, existing.actionType], existing.typeIndex, existing.isCleanup);
	if (!doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.UnwindLsda)(*state.evaluation.store, statement, state.evaluation.activeTarget, entry)) {
		state.evaluation.refused = true;
		return false;
	}
	if (state.evaluation.activeTarget == 0 && !doir.core.evaluation.wrote!(doir.core.components.lowering.UnwindLsda)(*state.evaluation, statement)) {
		state.evaluation.refused = true;
		return false;
	}
	state.lowered.hasUnwind = true;
	return true;
}

private bool propagateExtraSuccessors(ref State state, ecrs.registry.EntityId source, ecrs.registry.EntityId statement) {
	auto store = state.evaluation.store;
	const lsda = findSourceUnwindLsda(state, source);
	const existing = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, source);
	if (existing is null || fp.dynarray.size(existing.related) == 0)
		return propagateUnwindLsda(state, source, statement);
	doir.core.components.lowering.ExtraSuccessor copied;
	bool ownsCopied = true;
	scope(exit) if (ownsCopied) copied.finalize();
	foreach (rawTarget; fp.dynarray.slice(existing.related)) {
		if (!state.targetSupportsUnwind && lsda !is null && rawTarget == lsda.landingPad) continue;
		immutable mapped = mapLoweredLabelTarget(state, rawTarget);
		if (!fp.dynarray.pushBack(copied.related, mapped)) {
			state.evaluation.refused = true;
			return false;
		}
	}
	if (fp.dynarray.size(copied.related) > 0) {
		if (!ecrs.context.setComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement, copied)) {
			state.evaluation.refused = true;
			return false;
		}
		ownsCopied = false;
		if (!doir.core.evaluation.wrote!(doir.core.components.lowering.ExtraSuccessor)(*state.evaluation, statement)) {
			state.evaluation.refused = true;
			return false;
		}
	}
	return propagateUnwindLsda(state, source, statement);
}

private bool populateCall(ref State state, ecrs.registry.EntityId statement, ecrs.registry.EntityId callee, ecrs.registry.EntityId resultType, const(ecrs.registry.EntityId)[] arguments) {
	doir.core.components.ast.FunctionInputs inputs;
	bool owned = true;
	scope(exit) if (owned) inputs.finalize();
	foreach (argument; arguments)
		if (!fp.dynarray.pushBack(inputs.related, argument)) {
			state.evaluation.refused = true;
			return false;
		}
	immutable effectiveType = resultType != ecrs.registry.invalidEntity ? resultType : state.handles.voidType;
	bool ok = setDetached!(doir.core.components.ast.Parent)(state, statement, doir.core.components.ast.Parent([state.lowered.root]))
		&& setDetached!(doir.core.components.ast.Call)(state, statement, doir.core.components.ast.Call([callee]));
	if (ok) {
		ok = ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(*state.evaluation.store, statement, inputs);
		if (ok) {
			owned = false;
			ok = doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(*state.evaluation, statement);
		} else state.evaluation.refused = true;
	}
	if (ok && effectiveType != ecrs.registry.invalidEntity)
		ok = setDetached!(doir.core.components.ast.TypeOf)(state, statement, doir.core.components.ast.TypeOf([effectiveType]));
	return ok;
}

private bool appendStatement(ref State state, ecrs.registry.EntityId statement) {
	auto rootBlock = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*state.evaluation.store, state.lowered.root);
	if (!fp.dynarray.pushBack(rootBlock.related, statement)) {
		state.evaluation.refused = true;
		return false;
	}
	return true;
}

private ecrs.registry.EntityId createPendingLabel(ref State state, ecrs.registry.EntityId source, doir.core.components.lowering.RegionRole role) {
	if (state.handles.placeLabel == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable label = createDetached(state, source, role);
	if (label == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	return populateCall(state, label, state.handles.placeLabel, state.handles.labelType, null) ? label : ecrs.registry.invalidEntity;
}


// --- helpers: bindings and types ---------------------------------------------

private const(Binding)* findBinding(ref const State state, ecrs.registry.EntityId source) {
	auto list = fp.dynarray.slice(state.bindings);
	foreach_reverse (ref binding; list)
		if (binding.source == source) return &binding;
	return null;
}

private bool pushBinding(ref State state, Binding binding) {
	if (!fp.dynarray.pushBack(state.bindings, binding)) {
		state.evaluation.refused = true;
		return false;
	}
	return true;
}

private ecrs.registry.EntityId resolveTypeEntity(ref State state, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return type;
	immutable through = doir.core.types.through(*state.evaluation.store, type);
	if (const bound = findBinding(state, through))
		if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity)
			return doir.core.types.demandThrough(*state.evaluation, bound.value.entity);
	return doir.core.types.demandThrough(*state.evaluation, through);
}

private ecrs.registry.EntityId resolvedLineType(ref State state, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*state.evaluation.store, entity);
	return declared is null ? ecrs.registry.invalidEntity : resolveTypeEntity(state, declared.type);
}

private ecrs.registry.EntityId bindingType(ref State state, ref const Binding binding, ecrs.registry.EntityId fallbackEntity) {
	if (binding.type != ecrs.registry.invalidEntity) return resolveTypeEntity(state, binding.type);
	if (binding.kind == BindingKind.comptime && (binding.value.kind == doir.core.components.semantics.ComptimeKind.integer || binding.value.kind == doir.core.components.semantics.ComptimeKind.float_ || binding.value.kind == doir.core.components.semantics.ComptimeKind.vector || doir.core.components.semantics.isWideNumberKind(binding.value.kind)) && binding.value.entity != ecrs.registry.invalidEntity)
		return resolveTypeEntity(state, binding.value.entity);
	return resolvedLineType(state, fallbackEntity);
}

// wrapper: Evaluation.typeHook callback resolving formal type parameters from `State.bindings`
private ecrs.registry.EntityId stateTypeHook(void* raw, ecrs.registry.EntityId type) {
	return resolveTypeEntity(*cast(State*) raw, type);
}

private std.typecons.Nullable!(doir.core.components.semantics.Comptime) stateComptimeLookup(void* raw, ecrs.registry.EntityId entity) {
	auto state = cast(State*) raw;
	if (const found = findBinding(*state, entity))
		return found.kind == BindingKind.comptime ? typeof(return)(found.value) : typeof(return).init;
	return typeof(return).init;
}

private ecrs.registry.EntityId stateRuntimeTypeLookup(void* raw, ecrs.registry.EntityId entity) {
	auto state = cast(State*) raw;
	if (const found = findBinding(*state, entity))
		return bindingType(*state, *found, entity);
	return ecrs.registry.invalidEntity;
}

private Lowered lowerCompiles(ref State state, ecrs.registry.EntityId line, ref const Binding probeArg, size_t depth) {
	immutable probeEntity = probeArg.kind == BindingKind.comptime ? probeArg.value.entity : ecrs.registry.invalidEntity;
	doir.core.compiles.ProbeContext probeContext;
	probeContext.context = &state;
	probeContext.resolveType = &stateTypeHook;
	probeContext.lookupComptime = &stateComptimeLookup;
	probeContext.lookupRuntimeType = &stateRuntimeTypeLookup;
	probeContext.targetHost = state.targetHost;
	probeContext.inRuntimeVariadic = state.lowered.isRuntimeVariadic;
	immutable outcome = doir.core.compiles.probeBlock(*state.evaluation, line, probeEntity, probeContext, depth + 1);
	if (outcome == doir.core.compiles.ProbeResult.refused) return Lowered.failed;
	if (outcome == doir.core.compiles.ProbeResult.perSpecialization) return Lowered.pending;
	immutable resultType = resolvedLineType(state, line) != ecrs.registry.invalidEntity ? resolvedLineType(state, line) : state.handles.u1Type;
	immutable bits = outcome == doir.core.compiles.ProbeResult.compiles ? 1UL : 0UL;
	immutable answer = doir.core.components.semantics.Comptime([resultType], bits, doir.core.components.semantics.ComptimeKind.integer);
	return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, resultType, answer, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
}

private bool isComptimeParameterType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameter, ecrs.registry.EntityId parameterType) {
	if (parameterType != ecrs.registry.invalidEntity && doir.core.types.shapeOf(*evaluation.store, parameterType) == doir.core.types.Shape.function_)
		return true;
	return doir.core.types.isComptimeParameter(evaluation, parameter, parameterType);
}

private bool isNonScalarComptimeParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameterType) {
	if (parameterType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, parameterType) == doir.core.types.Shape.function_) return true;
	return parameterType == doir.core.resolution.builtinNamed(evaluation, "block")
		|| parameterType == doir.core.resolution.builtinNamed(evaluation, "namespace")
		|| parameterType == doir.core.resolution.builtinNamed(evaluation, "pack")
		|| parameterType == doir.core.resolution.builtinNamed(evaluation, "deduced_type");
}

private bool isScalarRegisterType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity || type == doir.core.resolution.builtinNamed(evaluation, "void")) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, type);
	if (resolved == doir.core.resolution.builtinNamed(evaluation, "type")) return true;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, resolved);
	if (shape == doir.core.types.Shape.pointer) {
		const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved);
		return ptr is null || ptr.kind != doir.core.components.types.PointerKind.array;
	}
	if (shape != doir.core.types.Shape.base) return false;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
	return definition !is null && definition.size > 0 && definition.size <= 64;
}

private std.typecons.Nullable!Binding lookUpOperand(ref State state, ecrs.registry.EntityId argument) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	if (const found = findBinding(state, argument)) return typeof(return)(*found);
	immutable target = doir.core.types.through(*store, argument);
	if (const found = findBinding(state, target)) return typeof(return)(*found);
	immutable savedHook = evaluation.typeHook;
	void* savedContext;
	savedContext = evaluation.typeContext;
	evaluation.typeHook = &stateTypeHook;
	evaluation.typeContext = &state;
	const constant = doir.core.folding.valueOf(*evaluation, argument);
	evaluation.typeHook = savedHook;
	evaluation.typeContext = savedContext;
	if (!constant.isNull) {
		doir.core.components.semantics.Comptime resolved = constant.get;
		immutable isTypedValue = resolved.kind == doir.core.components.semantics.ComptimeKind.integer || resolved.kind == doir.core.components.semantics.ComptimeKind.float_ || resolved.kind == doir.core.components.semantics.ComptimeKind.vector || doir.core.components.semantics.isWideNumberKind(resolved.kind);
		if (isTypedValue && resolved.entity != ecrs.registry.invalidEntity)
			resolved.entity = resolveTypeEntity(state, resolved.entity);
		immutable type = isTypedValue ? resolved.entity : resolvedLineType(state, target);
		immutable fromBind = ecrs.context.hasComponent!(doir.core.components.types.BoundParameter)(*store, target);
		return typeof(return)(Binding(argument, ecrs.registry.invalidEntity, type, resolved, BindingKind.comptime, fromBind));
	}
	if (resolvedLineType(state, target) == state.handles.voidType)
		return typeof(return)(Binding(argument, ecrs.registry.invalidEntity, state.handles.voidType, doir.core.components.semantics.Comptime.init, BindingKind.comptime));
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, target))
		return typeof(return)(Binding(argument, ecrs.registry.invalidEntity, resolvedLineType(state, target), doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime));
	return typeof(return).init;
}

private ecrs.registry.EntityId materializeOperand(ref State state, ecrs.registry.EntityId source, ref const Binding binding) {
	if (binding.kind != BindingKind.comptime) return binding.loweredEntity;
	return createComptimeHolder(state, source, binding.type, binding.value);
}

private ecrs.registry.EntityId materializeRuntimeBound(ref State state, ecrs.registry.EntityId source, ref const Binding binding) {
	if (binding.kind != BindingKind.comptime) return binding.loweredEntity;
	if (!binding.fromBindArguments || state.handles.comptimeToRuntime == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	immutable holder = createComptimeHolder(state, source, binding.type, binding.value);
	if (holder == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId[1] convertArgs = [holder];
	return emitCallStatement(state, source, state.handles.comptimeToRuntime, binding.type, convertArgs[]);
}

private bool hasTailFlag(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(store, entity);
	return flags !is null && (flags.flags & doir.core.components.ast.Flags.Tail) != 0;
}

private bool isFunctionPointerType(ref State state, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return false;
	const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*state.evaluation.store, type);
	return ptr !is null && ptr.kind == doir.core.components.types.PointerKind.functionPointer;
}


// --- helpers: parameter binding and call planning ----------------------------

private size_t copyFunctionInputs(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId[] buffer) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(store, entity);
	if (inputs is null) return 0;
	const list = fp.dynarray.slice(inputs.related);
	if (list.length > buffer.length) return fp.pointer.notFound;
	foreach (i, item; list) buffer[i] = item;
	return list.length;
}

private Lowered bindFunctionParameters(ref State state, ecrs.registry.EntityId routine, ecrs.registry.EntityId functionType, const(KeyEntry)[] specializationKey) {
	auto store = state.evaluation.store;
	ecrs.registry.EntityId[maxFormal] formalBuf;
	immutable formalCount = copyFunctionInputs(*store, functionType, formalBuf[]);
	if (formalCount == fp.pointer.notFound)
		return failLowering(*state.evaluation, routine, "L-Lower: function declares more parameters than core lowering binds", "declare at most thirty-two parameters");
	immutable deduced = doir.core.resolution.builtinNamed(*state.evaluation, "deduced_type");
	immutable hasPack = state.lowered.isRuntimeVariadic && formalCount > 0;
	immutable activeCount = hasPack ? formalCount - 1 : formalCount;
	foreach (parameter; formalBuf[0 .. activeCount]) {
		doir.core.types.demand(*state.evaluation, parameter);
		const keyEntry = findKeyEntry(specializationKey, parameter);
		if (keyEntry !is null) {
			if (!pushBinding(state, Binding(parameter, ecrs.registry.invalidEntity, resolvedLineType(state, parameter), keyEntry.value, BindingKind.comptime)))
				return Lowered.failed;
			continue;
		}
		immutable paramType = resolvedLineType(state, parameter);
		immutable mustSpecialize = paramType == deduced
			|| (state.mode == LowerMode.runtime ? isComptimeParameterType(*state.evaluation, parameter, paramType) : isNonScalarComptimeParam(*state.evaluation, paramType));
		if (mustSpecialize)
			return failLowering(*state.evaluation, routine, "C-Specialize: lowering a function with a comptime parameter needs a specialization value", "pass a KeyEntry binding each deduced or comptime parameter");
		immutable detached = createDetached(state, parameter, doir.core.components.lowering.RegionRole.statement);
		if (detached == ecrs.registry.invalidEntity) return Lowered.failed;
		if (!setDetached!(doir.core.components.ast.Parent)(state, detached, doir.core.components.ast.Parent([state.lowered.root]))
			|| !setDetached!(doir.core.components.ast.TypeOf)(state, detached, doir.core.components.ast.TypeOf([paramType]))
			|| !fp.dynarray.pushBack(state.lowered.parameters, detached)
			|| !pushBinding(state, Binding(parameter, detached, paramType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)))
			return refuseLowering(*state.evaluation);
	}
	return Lowered.done;
}

private const(KeyEntry)* findKeyEntry(const(KeyEntry)[] key, ecrs.registry.EntityId parameter) {
	foreach (ref entry; key)
		if (entry.parameter == parameter) return &entry;
	return null;
}

private bool precreateLabels(ref State state, ecrs.registry.EntityId blockEntity) {
	auto store = state.evaluation.store;
	immutable entryCount = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related);
	foreach (i; 0 .. entryCount) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related[i];
		doir.core.types.demand(*state.evaluation, entry);
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entry);
		if (call is null) continue;
		char[256] buffer;
		if (doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*store, call.callee), buffer) != "place_label") continue;
		immutable label = createPendingLabel(state, entry, doir.core.components.lowering.RegionRole.statement);
		if (label == ecrs.registry.invalidEntity) return false;
		if (!pushBinding(state, Binding(entry, label, state.handles.labelType, doir.core.components.semantics.Comptime([label], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.label, false, state.scopeDepth)))
			return false;
	}
	return true;
}


// --- helpers: lowering walk --------------------------------------------------

private bool isPlaceLabelStatement(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entry) {
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, entry);
	if (call is null) return false;
	char[256] buffer;
	return doir.core.folding.stdPath(evaluation, doir.core.types.through(*evaluation.store, call.callee), buffer) == "place_label";
}

private size_t unwindRegionEndIndex(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId blockEntity, size_t startIndex) {
	auto store = evaluation.store;
	const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related);
	if (startIndex >= entries.length) return 0;
	const jumpCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entries[startIndex]);
	if (jumpCall is null) return 0;
	char[256] buffer;
	if (doir.core.folding.stdPath(evaluation, doir.core.types.through(*store, jumpCall.callee), buffer) != "jump_to") return 0;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entries[startIndex]);
	if (inputs is null || fp.dynarray.size(inputs.related) == 0) return 0;
	immutable targetLabel = doir.core.types.through(*store, inputs.related[0]);
	bool sawUnwindOp = false;
	foreach (scan; startIndex + 1 .. entries.length) {
		if (entries[scan] == targetLabel) return sawUnwindOp ? scan + 1 : 0;
		const innerCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entries[scan]);
		if (innerCall is null) continue;
		const innerPath = doir.core.folding.stdPath(evaluation, doir.core.types.through(*store, innerCall.callee), buffer);
		if (innerPath == "unwind.enter_landing_pad" || innerPath == "unwind.resume") sawUnwindOp = true;
	}
	return 0;
}

private ecrs.registry.EntityId findTargetCompilerImplDecl(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char)[] hookName) {
	if (block == ecrs.registry.invalidEntity || evaluation.strings is null) return ecrs.registry.invalidEntity;
	const rootEntries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (rootEntries is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(rootEntries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named is null || doir.core.strings.text(*evaluation.strings, named.value) != "compiler_impl") continue;
		const implEntries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, entry);
		if (implEntries is null) continue;
		foreach (member; fp.dynarray.slice(implEntries.related)) {
			const memberName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, member);
			if (memberName !is null && doir.core.strings.text(*evaluation.strings, memberName.value) == hookName)
				return member;
		}
	}
	return ecrs.registry.invalidEntity;
}

private bool targetSupportsUnwind(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost) {
	if (targetHost == ecrs.registry.invalidEntity) return false;
	return findTargetCompilerImplDecl(evaluation, targetHost, "unwind_enter_landing_pad") != ecrs.registry.invalidEntity
		&& findTargetCompilerImplDecl(evaluation, targetHost, "unwind_resume") != ecrs.registry.invalidEntity
		&& findTargetCompilerImplDecl(evaluation, targetHost, "unwind_personality") != ecrs.registry.invalidEntity
		&& findTargetCompilerImplDecl(evaluation, targetHost, "unwind_resume_symbol") != ecrs.registry.invalidEntity
		&& findTargetCompilerImplDecl(evaluation, targetHost, "unwind_format_supported") != ecrs.registry.invalidEntity;
}

private bool runOptionalBlockPasses(ref State state, ecrs.registry.EntityId blockEntity) {
	auto store = state.evaluation.store;
	immutable hasBlockPasses = blockEntity == state.lowered.source
		? !doir.core.attributes.effectiveBlockPassesOf(*store, blockEntity).isNull
		: ecrs.context.hasComponent!(doir.core.components.types.BlockPasses)(*store, blockEntity);
	if (state.mode == LowerMode.runtime && state.evaluation.demand.runBlockPasses !is null && hasBlockPasses)
		return state.evaluation.demand.runBlockPasses(state.evaluation.demand.blockPassesContext, *state.evaluation, blockEntity);
	return true;
}

private Lowered bindNonCallEntry(ref State state, ecrs.registry.EntityId entry) {
	auto store = state.evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry))
		return pushBinding(state, Binding(entry, ecrs.registry.invalidEntity, resolvedLineType(state, entry), doir.core.components.semantics.Comptime([entry], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, entry))
		return state.evaluation.pendingAt != ecrs.registry.invalidEntity ? Lowered.pending : Lowered.failed;
	const found = lookUpValueOrOperand(state, entry);
	if (!found.isNull) {
		Binding bound = found.get;
		bound.source = entry;
		if (!pushBinding(state, bound)) return Lowered.failed;
	}
	return Lowered.done;
}

// bounded: `maxDepth`, checked on every nested entry
private Lowered lowerBlockEntity(ref State state, ecrs.registry.EntityId blockEntity, size_t depth, RegionMode mode, ref Yield yield) {
	if (depth >= maxDepth) {
		doir.core.evaluation.pending(*state.evaluation, state.lowered.source, "lowering nested blocks deeper than maxDepth");
		return Lowered.pending;
	}
	auto store = state.evaluation.store;
	if (!doir.core.evaluation.read(*state.evaluation, state.reads, blockEntity)) return Lowered.failed;
	if (!runOptionalBlockPasses(state, blockEntity)) return Lowered.failed;
	++state.scopeDepth;
	immutable deferMark = fp.dynarray.size(state.defers);
	scope(exit) {
		cast(void) fp.dynarray.resize(state.defers, deferMark);
		--state.scopeDepth;
	}
	if (!precreateLabels(state, blockEntity)) return Lowered.failed;
	immutable entryCount = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related);
	Yield savedReturnYield;
	bool hasSavedReturn = false;
	for (size_t index = 0; index < entryCount; ++index) {
		if (!state.targetSupportsUnwind) {
			immutable skipTo = unwindRegionEndIndex(*state.evaluation, blockEntity, index);
			if (skipTo != 0) {
				index = skipTo - 1;
				continue;
			}
		}
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related[index];
		if (!doir.core.evaluation.read(*state.evaluation, state.reads, entry)) return Lowered.failed;
		doir.core.types.demand(*state.evaluation, entry);
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			immutable nonCall = bindNonCallEntry(state, entry);
			if (nonCall != Lowered.done) return nonCall;
			continue;
		}
		immutable loweredLine = lowerLine(state, entry, depth, mode, yield);
		if (loweredLine != Lowered.done) return loweredLine;
		if (yield.yielded) {
			if (!yield.returned) {
				immutable ran = runDefersRange(state, deferMark, fp.dynarray.size(state.defers), depth, DeferExitKind.blockOrJump);
				if (ran != Lowered.done) return ran;
			}
			if (yield.returned && index + 1 < entryCount
				&& isPlaceLabelStatement(*state.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related[index + 1])) {
				savedReturnYield = yield;
				hasSavedReturn = true;
				yield = Yield.init;
				continue;
			}
			return loweredLine;
		}
	}
	if (!yield.yielded && hasSavedReturn) yield = savedReturnYield;
	return yield.returned ? Lowered.done : runDefersRange(state, deferMark, fp.dynarray.size(state.defers), depth, DeferExitKind.blockOrJump);
}

private ecrs.registry.EntityId resolveCalleeEntity(ref State state, ecrs.registry.EntityId raw) {
	immutable callee = doir.core.types.through(*state.evaluation.store, raw);
	if (const bound = findBinding(state, callee)) {
		if (bound.kind == BindingKind.comptime
			&& bound.value.kind == doir.core.components.semantics.ComptimeKind.entity
			&& bound.value.entity != ecrs.registry.invalidEntity
			&& bound.value.entity != callee)
			return doir.core.types.through(*state.evaluation.store, bound.value.entity);
	}
	return callee;
}

// bounded: `maxDepth`, through `lowerBlockEntries`
private Lowered lowerLine(ref State state, ecrs.registry.EntityId line, size_t depth, RegionMode mode, ref Yield yield) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	ecrs.registry.EntityId callee = resolveCalleeEntity(state, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
	if (callee == state.handles.voidType)
		return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, state.handles.voidType, doir.core.components.semantics.Comptime.init, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	bool isIndirect = false;
	Binding indirectTarget;
	immutable calleeType = resolvedLineType(state, callee);
	if (isFunctionPointerType(state, calleeType)) {
		const foundTarget = lookUpOperand(state, callee);
		if (foundTarget.isNull) {
			doir.core.evaluation.pending(*evaluation, line, "indirect callee has no binding core lowering knows");
			return Lowered.pending;
		}
		const targetVal = foundTarget.get;
		immutable devirtualizable = targetVal.kind == BindingKind.comptime
			&& targetVal.value.kind == doir.core.components.semantics.ComptimeKind.staticPointer
			&& targetVal.value.entity != ecrs.registry.invalidEntity
			&& !ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, targetVal.value.entity);
		if (devirtualizable) {
			callee = doir.core.types.through(*store, targetVal.value.entity);
		} else {
			isIndirect = true;
			indirectTarget = targetVal;
		}
	}
	char[256] buffer;
	const path = isIndirect ? null : doir.core.folding.stdPath(*evaluation, callee, buffer);
	if (path == "is_comptime_evaluation")
		return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, state.handles.u1Type, doir.core.components.semantics.Comptime([state.handles.u1Type], state.mode == LowerMode.comptime ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer), BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, line))
		return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, resolvedLineType(state, line), *folded, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	immutable resolvedLine = doir.core.types.through(*store, line);
	if (doir.core.types.shapeOf(*store, resolvedLine) != doir.core.types.Shape.none)
		return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, resolvedLineType(state, line), doir.core.components.semantics.Comptime([resolvedLine], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) argumentBuf;
	scope(exit) fp.dynarray.free(argumentBuf);
	if (!copyDynamicInputs(*evaluation, line, argumentBuf)) return Lowered.failed;
	const arguments = fp.dynarray.slice(argumentBuf);
	char[128] builtinBuf;
	const builtinName = (!isIndirect && path.length == 0) ? doir.core.profile.builtinPath(*evaluation, callee, builtinBuf) : null;
	if (isMetaReflectionOp(path, builtinName) && arguments.length == 1) {
		immutable reflected = lowerMetaReflection(state, line, path == "meta.from_entity" || builtinName == "from_entity", arguments[0]);
		if (reflected != Lowered.pending) return reflected;
	}
	fp.dynarray.DynamicArray!Binding givenBuf;
	scope(exit) fp.dynarray.free(givenBuf);
	bool hasRuntime;
	hasRuntime = false;
	immutable gathered = gatherCallBindings(state, line, arguments, givenBuf, hasRuntime);
	if (gathered != Lowered.done) return gathered;
	const given = fp.dynarray.slice(givenBuf);
	if (isIndirect)
		return emitIndirectCall(state, line, indirectTarget, given, depth, yield);
	if (hasRuntime && doir.core.types.shapeOf(*store, callee) == doir.core.types.Shape.aggregate
		&& !(state.mode == LowerMode.comptime && isCoreAttributeStruct(*store, callee)))
		return lowerAggregateConstruct(state, line, callee, given);
	return dispatchLoweredCall(state, line, callee, path, builtinName, given, hasRuntime, depth, mode, yield);
}

private bool copyDynamicInputs(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, entity);
	if (inputs is null) return true;
	const list = fp.dynarray.slice(inputs.related);
	if (list.length > doir.core.limits.maxPack) {
		cast(void) failLowering(evaluation, entity, "IL-Pack: this call passes more arguments than core lowering binds", "pass at most 256 arguments");
		return false;
	}
	foreach (item; list)
		if (!fp.dynarray.pushBack(output, item)) {
			evaluation.refused = true;
			return false;
		}
	return true;
}

private Lowered gatherCallBindings(ref State state, ecrs.registry.EntityId line, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!Binding given, ref bool hasRuntime) {
	foreach (argument; arguments) {
		const found = lookUpOperand(state, argument);
		if (found.isNull) {
			doir.core.evaluation.pending(*state.evaluation, line, "an argument of this call has no binding core lowering knows");
			return Lowered.pending;
		}
		if (!fp.dynarray.pushBack(given, found.get)) return refuseLowering(*state.evaluation);
		hasRuntime |= found.get.kind != BindingKind.comptime;
	}
	return Lowered.done;
}

private bool isMetaReflectionOp(const(char)[] path, const(char)[] builtinName) {
	return path == "meta.entity_of" || path == "meta.from_entity" || builtinName == "entity_of" || builtinName == "from_entity";
}

// bounded: `maxDepth`, through `lowerCallOrFold` / `spliceBlock` / `lowerIf` / `lowerWhile` / `lowerFor`
private Lowered dispatchControlCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(char)[] builtinName, const(Binding)[] given, size_t depth, ref Yield yield) {
	if (path == "place_label") return placePrecreatedLabel(state, line);
	if ((path == "defer" || path == "defer_on_return") && given.length == 1) return lowerDefer(state, line, given[0], path == "defer_on_return");
	if ((path == "jump_to" && given.length == 1) || (path == "jump_to_if" && given.length == 2)) {
		immutable jumped = tryLowerJumpWithDefers(state, line, callee, path, given, depth);
		if (jumped != Lowered.pending) return jumped;
	}
	immutable isReturnOp = path == "return" || (path.length == 0 && builtinName == "return");
	immutable isBlockResultOp = path == "block_result" || (path.length == 0 && builtinName == "block_result");
	if (isReturnOp || isBlockResultOp) return lowerTerminator(state, line, isReturnOp, given, depth, yield);
	if (path == "run_block" && given.length == 1) return spliceBlock(state, line, given[0], depth, RegionMode.directSplice, yield);
	if ((path == "compiles" || builtinName == "compiles") && given.length == 1) return lowerCompiles(state, line, given[0], depth);
	if (path == "if" && given.length == 3) return lowerIf(state, line, given[0 .. 3], depth, yield);
	if (path == "while" && given.length == 2) return lowerWhile(state, line, given[0 .. 2], depth);
	if (path == "for" && given.length == 4) return lowerFor(state, line, given[0 .. 4], depth);
	return Lowered.pending;
}

// bounded: `maxDepth`, through `dispatchControlCall` / `lowerCallOrFold`
private Lowered dispatchLoweredCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(char)[] builtinName, const(Binding)[] given, bool hasRuntime, size_t depth, RegionMode mode, ref Yield yield) {
	immutable controlled = dispatchControlCall(state, line, callee, path, builtinName, given, depth, yield);
	if (controlled != Lowered.pending) return controlled;
	if (path == "comptime_to_runtime" && given.length == 1) return lowerToRuntime(state, line, callee, given[0]);
	if (path == "copy" && given.length == 1 && !checkCopyNotMoveOnly(state, line, given[0])) return Lowered.failed;
	if (path == "move" && given.length == 1) return lowerMove(state, line, given[0]);
	immutable projected = tryLowerAggregateProjection(state, line, path, builtinName, given);
	if (projected != Lowered.pending) return projected;
	immutable outcome = lowerCallOrFold(state, line, callee, path, given, hasRuntime, depth, mode, yield);
	if (outcome != Lowered.done || yield.yielded || !hasTailFlag(*state.evaluation.store, line)) return outcome;
	if (const produced = findBinding(state, line)) {
		Binding[1] returned = [*produced];
		return lowerTerminator(state, line, true, returned[], depth, yield);
	}
	return lowerTerminator(state, line, true, null, depth, yield);
}

private Lowered lowerMetaReflection(ref State state, ecrs.registry.EntityId line, bool isFromEntity, ecrs.registry.EntityId argument) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	if (isFromEntity) {
		const found = lookUpOperand(state, argument);
		if (!found.isNull && found.get.kind == BindingKind.runtime)
			return pushBinding(state, Binding(line, found.get.loweredEntity, resolvedLineType(state, line), doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
		return Lowered.pending;
	}
	if (const bound = findBinding(state, argument)) {
		if (bound.kind == BindingKind.runtime && (bound.type == doir.core.resolution.builtinNamed(*evaluation, "type") || bound.type == state.handles.entityType))
			return pushBinding(state, Binding(line, bound.loweredEntity, state.handles.entityType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
	}
	ecrs.registry.EntityId reflected = doir.core.types.through(*store, argument);
	if (const bound = findBinding(state, argument))
		if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity) reflected = bound.value.entity;
	return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, state.handles.entityType, doir.core.components.semantics.Comptime([reflected], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)) ? Lowered.done : Lowered.failed;
}

private Lowered placePrecreatedLabel(ref State state, ecrs.registry.EntityId line) {
	const existing = findBinding(state, line);
	if (existing is null || existing.kind != BindingKind.label)
		return failLowering(*state.evaluation, line, "B-Label: label was not precreated for this block", "place labels directly in block bodies");
	return appendStatement(state, existing.loweredEntity) ? Lowered.done : Lowered.failed;
}

private Lowered lowerDefer(ref State state, ecrs.registry.EntityId line, ref const Binding bodyBinding, bool returnOnly) {
	if (bodyBinding.kind != BindingKind.comptime || bodyBinding.value.kind != doir.core.components.semantics.ComptimeKind.entity
		|| !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*state.evaluation.store, bodyBinding.value.entity))
		return failLowering(*state.evaluation, line, "B-Defer: `std.defer` requires a block operand", "pass a block declared with `: block = { ... }`");
	if (!fp.dynarray.pushBack(state.defers, DeferEntry(bodyBinding.value.entity, state.scopeDepth, state.inlineDepth, returnOnly)))
		return refuseLowering(*state.evaluation);
	return Lowered.done;
}

// bounded: `maxDepth`, through `lowerBlockEntity`
private Lowered runDefersRange(ref State state, size_t fromIndex, size_t toIndex, size_t depth, DeferExitKind exitKind) {
	if (fromIndex >= toIndex) return Lowered.done;
	fp.dynarray.DynamicArray!DeferEntry snapshot;
	scope(exit) fp.dynarray.free(snapshot);
	foreach (i; fromIndex .. toIndex)
		if (!fp.dynarray.pushBack(snapshot, state.defers[i])) return refuseLowering(*state.evaluation);
	immutable savedLen = fp.dynarray.size(state.defers);
	scope(exit) cast(void) fp.dynarray.resize(state.defers, savedLen);
	for (size_t offset = fp.dynarray.size(snapshot); offset > 0; --offset) {
		if (snapshot[offset - 1].returnOnly && exitKind != DeferExitKind.return_) continue;
		cast(void) fp.dynarray.resize(state.defers, fromIndex + offset - 1);
		immutable mark = fp.dynarray.size(state.bindings);
		scope(exit) cast(void) fp.dynarray.resize(state.bindings, mark);
		Yield deferYield;
		immutable outcome = lowerBlockEntity(state, snapshot[offset - 1].cleanupBlock, depth + 1, RegionMode.directSplice, deferYield);
		if (outcome != Lowered.done) return outcome;
	}
	return Lowered.done;
}

// bounded: `maxDepth`, through `runDefersRange`
private Lowered tryLowerJumpWithDefers(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given, size_t depth) {
	immutable labelIdx = path == "jump_to" ? 0 : 1;
	immutable targetDepth = given[labelIdx].scopeDepth;
	immutable deferCount = fp.dynarray.size(state.defers);
	size_t firstToRun = deferCount;
	while (firstToRun > 0 && state.defers[firstToRun - 1].scopeDepth > targetDepth) --firstToRun;
	if (firstToRun == deferCount) return Lowered.pending;
	if (path == "jump_to") {
		immutable ran = runDefersRange(state, firstToRun, deferCount, depth, DeferExitKind.blockOrJump);
		if (ran != Lowered.done) return ran;
		return emitFlatPrimitive(state, line, callee, path, given);
	}
	immutable notOp = conditionNotHandle(state);
	immutable skipLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.statement);
	if (skipLabel == ecrs.registry.invalidEntity || notOp == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable condEntity = materializeOperand(state, line, given[0]);
	if (condEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[1] notArgs = [condEntity];
	immutable inverted = emitCallStatement(state, line, notOp, state.handles.u1Type, notArgs[]);
	if (inverted == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[2] skipArgs = [inverted, skipLabel];
	if (emitCallStatement(state, line, state.handles.jumpToIf, state.handles.voidType, skipArgs[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	immutable ran = runDefersRange(state, firstToRun, deferCount, depth, DeferExitKind.blockOrJump);
	if (ran != Lowered.done) return ran;
	immutable targetEntity = materializeOperand(state, line, given[1]);
	if (targetEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[1] jumpArgs = [targetEntity];
	if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, jumpArgs[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return appendStatement(state, skipLabel) ? Lowered.done : Lowered.failed;
}

// bounded: `maxDepth`, through `runDefersRange`
private Lowered lowerTerminator(ref State state, ecrs.registry.EntityId line, bool isReturn, const(Binding)[] given, size_t depth, ref Yield yield) {
	yield.yielded = true;
	yield.returned = isReturn;
	if (given.length == 1) yield.value = given[0];
	if (!isReturn) return Lowered.done;
	if (state.inlineDepth > 0) return lowerInlineReturn(state, line, given, depth, yield);
	yield.emittedReturn = true;
	immutable nothing = given.length == 0 || (given[0].kind == BindingKind.comptime && given[0].value.kind == doir.core.components.semantics.ComptimeKind.none);
	ecrs.registry.EntityId[1] operands;
	size_t count = 0;
	if (!nothing) {
		if (given[0].kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
			immutable boundRuntime = materializeRuntimeBound(state, line, given[0]);
			if (boundRuntime == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "C-Term: an emitted function returns a runtime value, and this is a constant (WF-ToRuntime)", "convert it with `std.comptime_to_runtime` first");
			operands[count++] = boundRuntime;
		} else {
			operands[count++] = materializeOperand(state, line, given[0]);
			if (operands[0] == ecrs.registry.invalidEntity) return Lowered.failed;
		}
	}
	immutable ran = runDefersRange(state, 0, fp.dynarray.size(state.defers), depth, DeferExitKind.return_);
	if (ran != Lowered.done) return ran;
	immutable emitted = emitCallStatement(state, line, state.handles.returnOp, state.handles.voidType, operands[0 .. count]);
	return emitted == ecrs.registry.invalidEntity ? Lowered.failed : Lowered.done;
}

// bounded: `maxDepth`, through `runDefersRange`
private Lowered lowerInlineReturn(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth, ref Yield yield) {
	immutable deferCount = fp.dynarray.size(state.defers);
	size_t firstInline = deferCount;
	while (firstInline > 0 && state.defers[firstInline - 1].inlineDepth >= state.inlineDepth) --firstInline;
	if (state.inlineTarget is null || state.dynamicDepth == 0)
		return runDefersRange(state, firstInline, deferCount, depth, DeferExitKind.return_);
	auto target = state.inlineTarget;
	immutable hasValue = given.length == 1 && !(given[0].kind == BindingKind.comptime && given[0].value.kind == doir.core.components.semantics.ComptimeKind.none);
	if (hasValue && target.resultType != ecrs.registry.invalidEntity && target.resultType != state.handles.voidType) {
		immutable copied = emitJoinAssign(state, line, given[0], target.resultType, target.joinEntity, target.joinCell);
		if (copied != Lowered.done) return copied;
	}
	immutable ran = runDefersRange(state, firstInline, deferCount, depth, DeferExitKind.return_);
	if (ran != Lowered.done) return ran;
	ecrs.registry.EntityId[1] labelArg = [target.exitLabel];
	if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, labelArg[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	target.used = true;
	yield.emittedReturn = true;
	return Lowered.done;
}

private Lowered lowerToRuntime(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, ref const Binding operand) {
	if (operand.kind != BindingKind.comptime)
		return failLowering(*state.evaluation, line, "C-ToRuntime: this value is already runtime, so `std.comptime_to_runtime` cannot convert it", "use this runtime binding directly");
	if (operand.value.kind == doir.core.components.semantics.ComptimeKind.bytes)
		return failLowering(*state.evaluation, line, "MEM-String: a string literal is a compile-time byte sequence with no runtime address", "allocate it in static storage with `std.static.allocate_read_only` before calling `std.comptime_to_runtime`");
	immutable resultType = resolvedLineType(state, line);
	if (resultType != ecrs.registry.invalidEntity) {
		if (doir.core.types.shapeOf(*state.evaluation.store, resultType) == doir.core.types.Shape.function_)
			return failLowering(*state.evaluation, line, "C-FnType: a function is a comptime binding with no runtime form", "convert its address with `std.functions.address` instead");
		if ((doir.core.types.flagsAt(*state.evaluation, resultType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
			return failLowering(*state.evaluation, line, "C-Type: a value of an always-comptime type has no runtime form", "keep this value at comptime instead of calling `std.comptime_to_runtime`");
	}
	if (operand.value.kind == doir.core.components.semantics.ComptimeKind.entity
		&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*state.evaluation.store, operand.value.entity)) {
		immutable aggType = resultType != ecrs.registry.invalidEntity ? doir.core.types.through(*state.evaluation.store, resultType) : operand.type;
		immutable materialized = materializeComptimeAggregate(state, line, aggType, operand.value.entity, 0);
		if (materialized == ecrs.registry.invalidEntity) return Lowered.failed;
		return pushBinding(state, Binding(line, materialized, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
	}
	immutable holder = createComptimeHolder(state, line, resultType, operand.value);
	if (holder == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[1] operands = [holder];
	immutable statement = emitCallStatement(state, line, callee, resultType, operands[]);
	if (statement == ecrs.registry.invalidEntity) return Lowered.failed;
	return pushBinding(state, Binding(line, statement, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private bool isEffectfulHook(const(char)[] path) {
	return fp.string.startsWith(path, "meta.builder.")
		|| fp.string.startsWith(path, "meta.attributes.")
		|| path == "diagnostics.assert"
		|| path == "diagnostics.info" || path == "diagnostics.warning" || path == "diagnostics.error"
		|| path == "attributes.mark" || path == "attributes.set" || path == "attributes.set_inheritable" || path == "meta.types.set_attribute_id"
		|| path == "meta.types.always_comptime" || path == "meta.types.never_comptime"
		|| path == "meta.types.union" || path == "meta.types.packed"
		|| path == "meta.functions.always_inline" || path == "meta.functions.never_inline"
		|| path == "meta.functions.always_inline_recursively" || path == "meta.functions.mark_terminator"
		|| path == "meta.functions.runtime_variadic" || path == "functions.runtime_variadic"
		|| path == "functions.mark_terminator";
}

private bool isPerExecutionPrimitive(const(char)[] path, LowerMode mode) {
	if (fp.string.startsWith(path, "stack.") || fp.string.startsWith(path, "os.")) return true;
	if (fp.string.startsWith(path, "variadic.") && path != "variadic.available") return true;
	if (mode == LowerMode.comptime && (fp.string.startsWith(path, "meta.builder.") || fp.string.startsWith(path, "attributes.") || fp.string.startsWith(path, "meta.attributes.") || fp.string.startsWith(path, "diagnostics.") || fp.string.startsWith(path, "meta.source_location."))) return true;
	if (mode == LowerMode.runtime && (path == "unreachable" || path == "assume" || path == "prefetch" || fp.string.startsWith(path, "memory.") || path == "integer.add_with_carry" || path == "integer.subtract_with_borrow"))
		return true;
	return mode == LowerMode.runtime && fp.string.startsWith(path, "pointers.") && path != "pointers.null";
}

private bool withinRoot(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId root) {
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. 128) {
		if (cursor == root) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
	}
	return false;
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

private ecrs.registry.EntityId findTargetStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost, const(char)[] path) {
	const(char)[][16] segments;
	size_t count = 1;
	segments[0] = "std";
	size_t start = 0;
	foreach (i; 0 .. path.length + 1) {
		if (i < path.length && path[i] != '.') continue;
		if (count == segments.length) return ecrs.registry.invalidEntity;
		segments[count++] = path[start .. i];
		start = i + 1;
	}
	return findTargetPath(evaluation, targetHost, segments[0 .. count]);
}

private bool isEmitterBuiltin(const(char)[] builtin) {
	return builtin == "emit" || builtin == "emit_bytes" || builtin == "emit_bits" || builtin == "reserve"
		|| builtin == "position" || builtin == "patch" || builtin == "relocate" || builtin == "indicate_return"
		|| builtin == "assembler.register_for" || builtin == "assembler.return_register"
		|| builtin == "assembler.placed_label" || builtin == "assembler.label_number"
		|| builtin == "assembler.frame_size" || builtin == "assembler.frame_alignment"
		|| builtin == "assembler.callee_saved_count"
		|| builtin == "assembler.callee_saved_at" || builtin == "assembler.stack_offset"
		|| builtin == "assembler.clobber_registers";
}

// bounded: `depth <= 4`
private bool isMachineEmitterBody(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ecrs.registry.EntityId targetHost, size_t depth = 0) {
	if (depth > 4 || !withinRoot(*evaluation.store, block, targetHost)) return false;
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, block)) return false;
	const initial = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (initial is null) return false;
	immutable count = fp.dynarray.size(initial.related);
	foreach (i; 0 .. count) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, block).related[i];
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, entry)) {
			if (isMachineEmitterBody(evaluation, entry, targetHost, depth + 1)) return true;
			continue;
		}
		ecrs.registry.EntityId called = ecrs.registry.invalidEntity;
		if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, entry))
			called = doir.core.types.through(*evaluation.store, call.callee);
		else if (const lookupCall = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*evaluation.store, entry)) {
			immutable found = doir.core.resolution.lookup(evaluation, entry, lookupCall.name, null);
			if (found.outcome == doir.core.resolution.Outcome.found)
				called = doir.core.types.through(*evaluation.store, found.entity);
		}
		if (called == ecrs.registry.invalidEntity) continue;
		char[128] builtinBuf;
		if (isEmitterBuiltin(doir.core.profile.builtinPath(evaluation, called, builtinBuf))) return true;
		char[256] stdBuf;
		if (doir.core.folding.stdPath(evaluation, called, stdBuf).length == 0 && doir.core.evaluation.hasBody(*evaluation.store, called))
			if (isMachineEmitterBody(evaluation, called, targetHost, depth + 1)) return true;
	}
	return false;
}

private std.typecons.Nullable!Binding lookUpValueOrOperand(ref State state, ecrs.registry.EntityId entry) {
	const direct = lookUpOperand(state, entry);
	if (!direct.isNull) return direct;
	if (const refVal = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*state.evaluation.store, entry)) {
		immutable resolved = doir.core.resolution.lookup(*state.evaluation, entry, refVal.name, state.reads);
		if (resolved.outcome == doir.core.resolution.Outcome.found)
			return lookUpOperand(state, resolved.entity);
	}
	return typeof(return).init;
}

// Computes the effective `I-Extern` symbol name (`M-SymbolName` or `R-Mangle` relative to `levelRoot`) of `declaration`.
private doir.core.strings.StringId effectiveSymbolId(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId levelRoot) {
	auto store = evaluation.store;
	if (const renamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*store, declaration))
		return renamed.value;
	if (evaluation.strings is null) return doir.core.strings.unnamed;
	ecrs.registry.EntityId[16] chain;
	size_t depth = 0;
	ecrs.registry.EntityId cursor = declaration;
	while (cursor != ecrs.registry.invalidEntity && cursor != levelRoot && depth < chain.length) {
		chain[depth++] = cursor;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null) break;
		cursor = parent.parent;
	}
	if (depth == 0) return doir.core.strings.unnamed;
	fp.string.String mangled;
	scope(exit) fp.string.free(mangled);
	foreach_reverse (i; 0 .. depth) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, chain[i]);
		if (named is null) return doir.core.strings.unnamed;
		if (i + 1 < depth && !fp.string.concatenate(mangled, ".")) return doir.core.strings.unnamed;
		if (!fp.string.concatenate(mangled, doir.core.strings.text(*evaluation.strings, named.value))) return doir.core.strings.unnamed;
	}
	return doir.core.strings.intern(*evaluation.strings, fp.string.slice(mangled));
}

// bounded: `depth <= 16`, namespace nesting depth
private bool collectExternDefs(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char)[] prefix, ref fp.dynarray.DynamicArray!ExternSymbolEntry outEntries, size_t depth) {
	if (depth > 16 || evaluation.strings is null) return true;
	auto store = evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) return true;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		const spelled = named is null ? null : doir.core.strings.text(*evaluation.strings, named.value);
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entry);
		immutable isNs = flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0;
		if (isNs && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			fp.string.String nextPrefix;
			scope(exit) fp.string.free(nextPrefix);
			if (prefix.length != 0 && (!fp.string.concatenate(nextPrefix, prefix) || !fp.string.concatenate(nextPrefix, ".")))
				return false;
			if (spelled.length != 0 && !fp.string.concatenate(nextPrefix, spelled)) return false;
			if (!collectExternDefs(evaluation, entry, fp.string.slice(nextPrefix), outEntries, depth + 1)) return false;
			continue;
		}
		if (!doir.core.evaluation.hasBody(*store, entry)) continue;
		doir.core.strings.StringId symId = doir.core.strings.unnamed;
		if (const renamed = ecrs.context.findComponent!(doir.core.components.types.SymbolName)(*store, entry))
			symId = renamed.value;
		else if (spelled.length != 0)
			symId = prefix.length == 0 ? named.value : internJoined(*evaluation.strings, prefix, spelled);
		if (symId != doir.core.strings.unnamed && !fp.dynarray.pushBack(outEntries, ExternSymbolEntry(symId, entry)))
			return false;
	}
	return true;
}

private doir.core.strings.StringId internJoined(ref doir.core.strings.Strings strings, const(char)[] prefix, const(char)[] leaf) {
	fp.string.String full;
	scope(exit) fp.string.free(full);
	if (!fp.string.concatenate(full, prefix) || !fp.string.concatenate(full, ".") || !fp.string.concatenate(full, leaf))
		return doir.core.strings.unnamed;
	return doir.core.strings.intern(strings, fp.string.slice(full));
}

private const(ExternSymbolEntry)[] externEntriesForLevel(ref State state, ecrs.registry.EntityId levelRoot) {
	foreach (ref cached; fp.dynarray.slice(state.externLevels))
		if (cached.root == levelRoot) return fp.dynarray.slice(cached.entries);
	ExternLevelCache fresh;
	fresh.root = levelRoot;
	if (!collectExternDefs(*state.evaluation, levelRoot, null, fresh.entries, 0)) {
		fp.dynarray.free(fresh.entries);
		state.evaluation.refused = true;
		return null;
	}
	std.algorithm.sorting.sort!((ref firstEntry, ref secondEntry) => firstEntry.symbol.value < secondEntry.symbol.value)(fp.dynarray.slice(fresh.entries));
	if (!fp.dynarray.pushBack(state.externLevels, fresh)) {
		state.evaluation.refused = true;
		return null;
	}
	return fp.dynarray.slice(state.externLevels[fp.dynarray.size(state.externLevels) - 1].entries);
}

private enum ExternLookup : ubyte { notFound, bound, failed }

private struct ExternResolution {
	ExternLookup status = ExternLookup.notFound;
	ecrs.registry.EntityId definition = ecrs.registry.invalidEntity;
	bool isEmitter = false;
}

private ExternResolution verifyExternMatch(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, ecrs.registry.EntityId found, ecrs.registry.EntityId defLevelRoot) {
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, found))
		return ExternResolution(ExternLookup.failed);
	immutable isEmitter = isMachineEmitterBody(evaluation, found, defLevelRoot);
	if (!isEmitter) {
		immutable protoType = functionTypeOf(evaluation, callee);
		immutable defType = functionTypeOf(evaluation, found);
		if (protoType != ecrs.registry.invalidEntity && defType != ecrs.registry.invalidEntity
			&& !doir.core.types.equivalent(evaluation, protoType, defType)) {
			cast(void) failLowering(evaluation, line, "I-Extern: the definition bound to this prototype does not have an equivalent function type (S-Struct)", "give the definition the exact parameter and return types of the prototype");
			return ExternResolution(ExternLookup.failed);
		}
	}
	return ExternResolution(ExternLookup.bound, found, isEmitter);
}

// The enclosing level root in `evaluation.levels` that owns `entity` (stopping at nested namespaces promoted via `compiler.levels.make`), or `invalidEntity`.
private ecrs.registry.EntityId owningLevelRoot(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (doir.core.evaluation.levelOf(evaluation, entity) != fp.pointer.notFound) return entity;
		if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity)) entity = parent.parent;
		else if (auto made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(*store, entity)) entity = made.declaration;
		else return ecrs.registry.invalidEntity;
	}
	return ecrs.registry.invalidEntity;
}

// Binds bodyless prototype `callee` to the lowest-ranked definition with the same `SymbolName` in `LevelOf(callee)` or `View_τ(LevelOf(callee))` (`I-Extern`).
private ExternResolution resolveExternDefinition(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, bool skipEmitters = false) {
	auto evaluation = state.evaluation;
	immutable calleeRoot = owningLevelRoot(*evaluation, callee);
	immutable calleeLevel = calleeRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(*evaluation, calleeRoot);
	immutable symId = effectiveSymbolId(*evaluation, callee, calleeRoot);
	if (symId == doir.core.strings.unnamed || calleeLevel == fp.pointer.notFound) return ExternResolution.init;
	const levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0) return ExternResolution.init;
	immutable levelCount = levels.length;
	immutable builtinIndex = levelCount - 1;
	for (size_t index = levelCount; index-- > calleeLevel;) {
		if (index == builtinIndex && calleeLevel != builtinIndex) continue;
		if (index != calleeLevel && !doir.core.evaluation.sees(*evaluation, calleeLevel, index)) continue;
		const entries = externEntriesForLevel(state, levels[index]);
		if (evaluation.refused) return ExternResolution(ExternLookup.failed);
		immutable at = fp.algorithms.lowerBound!((ref const ExternSymbolEntry item, uint id) => item.symbol.value < id)(entries, symId.value);
		size_t matches = 0;
		ecrs.registry.EntityId found = ecrs.registry.invalidEntity;
		for (size_t k = at; k < entries.length && entries[k].symbol == symId; ++k) {
			if (entries[k].definition == callee) continue;
			found = entries[k].definition;
			++matches;
		}
		if (matches > 1) {
			cast(void) failLowering(*evaluation, line, "I-Extern: ambiguous binding — multiple definitions at the same level share this prototype's symbol name", "keep one definition per symbol at each level or move one to a lower level");
			return ExternResolution(ExternLookup.failed);
		}
		if (matches == 1) {
			immutable matched = verifyExternMatch(*evaluation, line, callee, found, levels[index]);
			if (!skipEmitters || matched.status != ExternLookup.bound || !matched.isEmitter) return matched;
		}
	}
	return resolveStdEmulatedFallback(state, line, callee, calleeRoot, calleeLevel, symId);
}

private bool levelDeclaresStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, root);
	if (block is null || evaluation.strings is null) return false;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "std") return true;
	}
	return false;
}

// Falls back to `std`'s emulated definition when a target-level `std.*` prototype has no hardware body (`I-Extern`).
private ExternResolution resolveStdEmulatedFallback(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, ecrs.registry.EntityId calleeRoot, size_t calleeLevel, doir.core.strings.StringId symId) {
	auto evaluation = state.evaluation;
	if (calleeRoot != state.targetHost || evaluation.strings is null) return ExternResolution.init;
	if (!fp.string.startsWith(doir.core.strings.text(*evaluation.strings, symId), "std.")) return ExternResolution.init;
	const levels = fp.dynarray.slice(evaluation.levels);
	for (size_t index = calleeLevel; index-- > 0;) {
		if (!doir.core.evaluation.sees(*evaluation, index, calleeLevel)) continue;
		if (!levelDeclaresStd(*evaluation, levels[index])) continue;
		const entries = externEntriesForLevel(state, levels[index]);
		if (evaluation.refused) return ExternResolution(ExternLookup.failed);
		immutable at = fp.algorithms.lowerBound!((ref const ExternSymbolEntry item, uint id) => item.symbol.value < id)(entries, symId.value);
		size_t matches = 0;
		ecrs.registry.EntityId found = ecrs.registry.invalidEntity;
		for (size_t k = at; k < entries.length && entries[k].symbol == symId; ++k) {
			if (entries[k].definition == callee) continue;
			found = entries[k].definition;
			++matches;
		}
		if (matches == 1)
			return verifyExternMatch(*evaluation, line, callee, found, levels[index]);
	}
	return ExternResolution.init;
}

private bool isWideScalarEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (resolved == ecrs.registry.invalidEntity || doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.base)
		return false;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, resolved);
	return definition !is null && definition.size > 64;
}

private const(char)[] wideHookForPath(const(char)[] path) {
	if (path == "float.remainder") return "wide_f80_binary";
	if (path == "integer.maximum" || path == "integer.minimum") return "wide_int_binary";
	if (path == "would_overflow.truncate") return "wide_int_convert";
	if (fp.string.startsWith(path, "would_overflow.")) return "wide_int_compare";
	return null;
}

private ecrs.registry.EntityId findTargetWideHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost, const(char)[] hook) {
	const(char)[][2] segments = ["compiler_impl", hook];
	immutable direct = findTargetPath(evaluation, targetHost, segments[]);
	if (direct != ecrs.registry.invalidEntity) return direct;
	immutable targetLvl = doir.core.evaluation.levelOf(evaluation, targetHost);
	if (targetLvl == fp.pointer.notFound) return ecrs.registry.invalidEntity;
	const levels = fp.dynarray.slice(evaluation.levels);
	foreach (i, root; levels) {
		if (i == targetLvl || root == targetHost) continue;
		if (!doir.core.evaluation.sees(evaluation, targetLvl, i)) continue;
		immutable found = findTargetPath(evaluation, root, segments[]);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

private bool usesTargetWideHook(ref State state, ecrs.registry.EntityId line, const(char)[] path, const(Binding)[] given) {
	const hook = wideHookForPath(path);
	if (hook.length == 0) return false;
	bool wide = isWideScalarEntity(*state.evaluation, resolvedLineType(state, line));
	foreach (ref bound; given) {
		if (wide) break;
		wide = isWideScalarEntity(*state.evaluation, bindingType(state, bound, ecrs.registry.invalidEntity));
	}
	if (!wide) return false;
	if (state.mode == LowerMode.comptime) return true;
	return findTargetWideHook(*state.evaluation, state.targetHost, hook) != ecrs.registry.invalidEntity;
}

private bool preferEmulatedForWide(ref State state, ecrs.registry.EntityId line, const(char)[] path, const(Binding)[] given) {
	if (path != "integer.leading_zeros" && path != "integer.trailing_zeros" && path != "integer.byte_swap"
		&& path != "integer.rotate_left" && path != "integer.rotate_right")
		return false;
	if (isWideScalarEntity(*state.evaluation, resolvedLineType(state, line))) return true;
	foreach (ref bound; given)
		if (isWideScalarEntity(*state.evaluation, bindingType(state, bound, ecrs.registry.invalidEntity))) return true;
	return false;
}

// bounded: `maxDepth`, through `inlineUserCall`
private Lowered lowerTargetCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given, size_t depth, RegionMode mode, ref Yield yield) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(*store, callee))
		return emitDirectUserCall(state, line, callee, given, yield);
	if (usesTargetWideHook(state, line, path, given))
		return emitFlatPrimitive(state, line, callee, path, given);
	if (doir.core.evaluation.hasBody(*store, callee)) {
		immutable defRoot = owningLevelRoot(*evaluation, callee);
		if (defRoot != ecrs.registry.invalidEntity && isMachineEmitterBody(*evaluation, callee, defRoot))
			return emitFlatPrimitive(state, line, callee, path, given);
		if (shouldInlineCallee(state, callee, given)) return inlineUserCall(state, line, callee, given, depth, mode);
		return emitDirectUserCall(state, line, callee, given, yield);
	}
	immutable bound = resolveExternDefinition(state, line, callee, preferEmulatedForWide(state, line, path, given));
	final switch (bound.status) {
		case ExternLookup.failed: return Lowered.failed;
		case ExternLookup.bound:
			if (bound.isEmitter) return emitFlatPrimitive(state, line, callee, path, given);
			if (shouldInlineCallee(state, bound.definition, given))
				return inlineUserCall(state, line, bound.definition, given, depth, mode);
			return emitDirectUserCall(state, line, bound.definition, given, yield);
		case ExternLookup.notFound: break;
	}
	if (isVariadicRuntimeOp(path)) {
		if (findMachineVaList(*evaluation, state.targetHost) == ecrs.registry.invalidEntity)
			return failLowering(*evaluation, line, "T-Optional: the active target backend does not provide `machine.va_list` for `std.variadic.*`", "query `std.variadic.available()` first or build for a target that defines `machine.va_list`");
		return emitFlatPrimitive(state, line, callee, path, given);
	}
	if (path == "unwind.enter_landing_pad" || path == "unwind.resume") {
		state.lowered.hasUnwind = true;
		return emitFlatPrimitive(state, line, callee, path, given);
	}
	if (path == "unreachable" || path == "assume")
		return emitFlatPrimitive(state, line, callee, path, given);
	if (evaluation.externalHook !is null && evaluation.externalHook(evaluation.externalContext, callee))
		return emitFlatCall(state, line, callee, given);
	// Valueless user function prototypes lower as direct calls to external linker symbols (`I-Extern`).
	if (path.length == 0 && (doir.core.folding.calleeFlags(*evaluation, line) & doir.core.components.ast.Flags.AlwaysComptime) == 0
		&& doir.core.types.isExternFunctionPrototype(*store, callee))
		return emitDirectUserCall(state, line, callee, given, yield);
	doir.core.evaluation.pending(*evaluation, line, path.length != 0
		? "the host target gives this callee no body to lower it with yet"
		: "core lowering cannot lower a call to an external prototype without a body");
	return Lowered.pending;
}

// Preserves `C-Order` inside `LowerMode.comptime` bodies after earlier statements have been emitted.
private bool isComptimeOrderedUserCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, ulong flags) {
	if (state.mode != LowerMode.comptime || path.length != 0 || (flags & doir.core.components.ast.Flags.Pure) != 0)
		return false;
	auto store = state.evaluation.store;
	if (!doir.core.evaluation.hasBody(*store, callee) || state.lowered.root == ecrs.registry.invalidEntity)
		return false;
	if (fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, state.lowered.root).related) == 0)
		return false;
	immutable retType = resolvedLineType(state, line);
	return retType != doir.core.resolution.builtinNamed(*state.evaluation, "type") && !isNonScalarComptimeParam(*state.evaluation, retType);
}

// bounded: `maxDepth`, through `inlineUserCall`
private Lowered lowerCallOrFold(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given, bool hasRuntime, size_t depth, RegionMode mode, ref Yield yield) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	char[128] builtinBuffer;
	const builtin = doir.core.profile.builtinPath(*evaluation, callee, builtinBuffer);
	if (builtin == "assembler.share_register") return lowerShareRegister(state, line, callee, given);
	if (builtin == "assembler.pin_register") return lowerPinRegister(state, line, callee, given);
	if (builtin == "assembler.clobber_registers") return lowerClobberRegisters(state, line, callee, given);
	if (builtin.length != 0) {
		if (state.mode == LowerMode.comptime) return emitFlatCall(state, line, callee, given);
		return foldCallLine(state, line, given, true);
	}
	if (state.mode == LowerMode.comptime && ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*store, callee))
		return emitFlatCall(state, line, callee, given);
	immutable deferHook = state.dynamicDepth > 0 && isEffectfulHook(path);
	immutable isHostExternal = path.length == 0 && !doir.core.evaluation.hasBody(*store, callee)
		&& evaluation.externalHook !is null && evaluation.externalHook(evaluation.externalContext, callee);
	immutable flags = doir.core.folding.calleeFlags(*evaluation, line);
	immutable neverComptime = (flags & doir.core.components.ast.Flags.NeverComptime) != 0;
	immutable inlineBody = (flags & doir.core.components.ast.Flags.Inline) != 0
		&& (flags & doir.core.components.ast.Flags.AlwaysComptime) == 0 && doir.core.evaluation.hasBody(*store, callee)
		&& !isIntrinsicCallee(*evaluation, callee, path);
	if (!hasRuntime && !deferHook && !neverComptime && !inlineBody && !isHostExternal && !isComptimeOrderedUserCall(state, line, callee, path, flags) && !isPerExecutionPrimitive(path, state.mode)) {
		immutable folded = foldCallLine(state, line, given, false);
		if (folded != Lowered.pending) return folded;
	}
	if (state.mode == LowerMode.runtime && state.targetHost != ecrs.registry.invalidEntity)
		return lowerTargetCall(state, line, callee, path, given, depth, mode, yield);
	if (isIntrinsicCallee(*evaluation, callee, path)) return emitFlatPrimitive(state, line, callee, path, given);
	if (fp.string.startsWith(path, "os.")) return emitFlatCall(state, line, callee, given);
	if (path.length != 0 && !isInlineDispatchedBitwiseOrShift(*evaluation, callee, path) && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null)
		return emitFlatCall(state, line, callee, given);
	if (isHostExternal) return emitFlatCall(state, line, callee, given);
	if (!doir.core.evaluation.hasBody(*store, callee)) {
		doir.core.evaluation.pending(*evaluation, line, "core lowering cannot lower a call to an external prototype without a body");
		return Lowered.pending;
	}
	if (shouldInlineCallee(state, callee, given)) return inlineUserCall(state, line, callee, given, depth, mode);
	return emitDirectUserCall(state, line, callee, given, yield);
}

private Lowered foldCallLine(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, bool isBuiltin) {
	auto evaluation = state.evaluation;
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) values;
	scope(exit) fp.dynarray.free(values);
	foreach (ref bound; given) {
		if (bound.kind != BindingKind.comptime && !isBuiltin)
			return failLowering(*evaluation, line, "C-Call: a runtime value reaches a call core lowering folds", "convert constants with `std.comptime_to_runtime` only where runtime code runs");
		immutable entry = bound.kind == BindingKind.comptime ? bound.value : doir.core.components.semantics.Comptime([bound.source], 0, doir.core.components.semantics.ComptimeKind.entity);
		if (!fp.dynarray.pushBack(values, entry)) return refuseLowering(*evaluation);
	}
	doir.core.components.semantics.Comptime result;
	immutable savedHook = evaluation.typeHook;
	void* savedContext;
	savedContext = evaluation.typeContext;
	evaluation.typeHook = &stateTypeHook;
	evaluation.typeContext = &state;
	scope(exit) {
		evaluation.typeHook = savedHook;
		evaluation.typeContext = savedContext;
	}
	final switch (doir.core.folding.foldCallWith(*evaluation, line, line, fp.dynarray.slice(values), result)) {
		case doir.core.folding.Folding.folded:
			immutable isTypedValue = result.kind == doir.core.components.semantics.ComptimeKind.integer || result.kind == doir.core.components.semantics.ComptimeKind.float_ || result.kind == doir.core.components.semantics.ComptimeKind.vector || doir.core.components.semantics.isWideNumberKind(result.kind);
			if (isTypedValue && result.entity != ecrs.registry.invalidEntity)
				result.entity = resolveTypeEntity(state, result.entity);
			immutable type = isTypedValue ? result.entity : resolvedLineType(state, line);
			if (result.kind == doir.core.components.semantics.ComptimeKind.entity
				&& isPlaceLabelEntity(*evaluation, result.entity)
				&& withinRoot(*evaluation.store, result.entity, state.lowered.root))
				return pushBinding(state, Binding(line, result.entity, type, doir.core.components.semantics.Comptime.init, BindingKind.label)) ? Lowered.done : Lowered.failed;
			return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, type, result, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed: return Lowered.failed;
		case doir.core.folding.Folding.pending:
			if (isBuiltin && evaluation.pendingAt == ecrs.registry.invalidEntity)
				doir.core.evaluation.pending(*evaluation, line, "a compiler builtin call could not fold during lowering");
			return Lowered.pending;
	}
}


// --- helpers: control flow flattening ----------------------------------------

// bounded: `maxDepth`, through `lowerBlockEntity`
private Lowered spliceBlock(ref State state, ecrs.registry.EntityId line, ref const Binding chosen, size_t depth, RegionMode mode, ref Yield outerYield) {
	auto store = state.evaluation.store;
	immutable blockEntity = chosen.kind == BindingKind.comptime ? chosen.value.entity : ecrs.registry.invalidEntity;
	if (blockEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, blockEntity))
		return failLowering(*state.evaluation, line, "B-Inline: this splices something that is not a block", "pass a block declared with `: block = { ... }`");
	immutable mark = fp.dynarray.size(state.bindings);
	if (mode == RegionMode.branchSplice) ++state.dynamicDepth;
	Yield inner;
	immutable lowered = lowerBlockEntity(state, blockEntity, depth + 1, mode, inner);
	if (mode == RegionMode.branchSplice) --state.dynamicDepth;
	cast(void) fp.dynarray.resize(state.bindings, mark);
	if (lowered != Lowered.done || !inner.yielded) return lowered;
	if (!inner.returned) {
		auto bound = inner.value;
		bound.source = line;
		return pushBinding(state, bound) ? Lowered.done : Lowered.failed;
	}
	if (inner.emittedReturn) return Lowered.done;
	outerYield = inner;
	return Lowered.done;
}

// bounded: `maxDepth`, through `spliceBlock`
private Lowered lowerIf(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth, ref Yield outerYield) {
	if (given[0].kind == BindingKind.comptime && given[0].value.kind == doir.core.components.semantics.ComptimeKind.integer)
		return spliceBlock(state, line, given[0].value.bits != 0 ? given[1] : given[2], depth, RegionMode.directSplice, outerYield);
	if (state.handles.jumpToIf == ecrs.registry.invalidEntity || state.handles.jumpTo == ecrs.registry.invalidEntity || state.handles.placeLabel == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(*state.evaluation, line, "lowering runtime `std.if` requires `std.place_label`, `std.jump_to`, and `std.jump_to_if`");
		return Lowered.pending;
	}
	immutable resultType = resolvedLineType(state, line);
	immutable producesValue = resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType;
	immutable scalarJoin = producesValue && isScalarRegisterType(*state.evaluation, resultType);
	ecrs.registry.EntityId cell = ecrs.registry.invalidEntity;
	if (producesValue && !scalarJoin) {
		cell = emitStackCell(state, line, resultType);
		if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	}
	immutable thenLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.ifThen);
	immutable doneLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.ifJoin);
	if (thenLabel == ecrs.registry.invalidEntity || doneLabel == ecrs.registry.invalidEntity) return Lowered.failed;

	ecrs.registry.EntityId[2] branchArgs = [given[0].loweredEntity, thenLabel];
	if (emitCallStatement(state, line, state.handles.jumpToIf, state.handles.voidType, branchArgs[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;

	ecrs.registry.EntityId joinEntity = ecrs.registry.invalidEntity;
	immutable elseRes = lowerIfBranch(state, line, given[2], depth, producesValue, resultType, joinEntity, cell);
	if (elseRes != Lowered.done) return elseRes;
	ecrs.registry.EntityId[1] jumpDone = [doneLabel];
	if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, jumpDone[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	if (!appendStatement(state, thenLabel)) return Lowered.failed;
	immutable thenRes = lowerIfBranch(state, line, given[1], depth, producesValue, resultType, joinEntity, cell);
	if (thenRes != Lowered.done) return thenRes;
	if (!appendStatement(state, doneLabel)) return Lowered.failed;
	return finalizeIfJoin(state, line, producesValue, scalarJoin, resultType, joinEntity, cell);
}

// bounded: `maxDepth`, through `lowerBlockEntity`
private Lowered lowerIfBranch(ref State state, ecrs.registry.EntityId line, ref const Binding branchBlock, size_t depth, bool producesValue, ecrs.registry.EntityId resultType, ref ecrs.registry.EntityId joinEntity, ecrs.registry.EntityId cell) {
	auto store = state.evaluation.store;
	immutable blockEntity = branchBlock.kind == BindingKind.comptime ? branchBlock.value.entity : ecrs.registry.invalidEntity;
	if (blockEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, blockEntity))
		return failLowering(*state.evaluation, line, "B-Inline: runtime `std.if` branch is not a block", "pass a block declared with `: block = { ... }`");
	immutable mark = fp.dynarray.size(state.bindings);
	++state.dynamicDepth;
	scope(exit) {
		--state.dynamicDepth;
		cast(void) fp.dynarray.resize(state.bindings, mark);
	}
	Yield inner;
	immutable lowered = lowerBlockEntity(state, blockEntity, depth + 1, RegionMode.branchSplice, inner);
	if (lowered != Lowered.done) return lowered;
	if (!producesValue || (inner.yielded && inner.returned)) return Lowered.done;
	if (!inner.yielded) return Lowered.done;
	return emitJoinAssign(state, line, inner.value, resultType, joinEntity, cell);
}

private Lowered emitJoinAssign(ref State state, ecrs.registry.EntityId line, ref const Binding value, ecrs.registry.EntityId resultType, ref ecrs.registry.EntityId joinEntity, ecrs.registry.EntityId cell) {
	ecrs.registry.EntityId operandEntity = ecrs.registry.invalidEntity;
	if (value.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
		operandEntity = materializeRuntimeBound(state, line, value);
		if (operandEntity == ecrs.registry.invalidEntity)
			return failLowering(*state.evaluation, line, "C-Term: a runtime branch yields a runtime value, and this is a constant (WF-ToRuntime)", "convert it with `std.comptime_to_runtime` first");
	} else {
		operandEntity = materializeOperand(state, line, value);
		if (operandEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	}
	if (cell != ecrs.registry.invalidEntity) {
		if (state.handles.pointersStore == ecrs.registry.invalidEntity) return Lowered.pending;
		ecrs.registry.EntityId[2] storeArgs = [cell, operandEntity];
		return emitCallStatement(state, line, state.handles.pointersStore, resultType, storeArgs[]) == ecrs.registry.invalidEntity ? Lowered.failed : Lowered.done;
	}
	if (state.handles.copy == ecrs.registry.invalidEntity || state.handles.shareRegister == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(*state.evaluation, line, "joining scalar `std.if` requires `std.copy` and `compiler.assembler.share_register`");
		return Lowered.pending;
	}
	ecrs.registry.EntityId[1] copyArgs = [operandEntity];
	immutable copied = emitCallStatement(state, line, state.handles.copy, resultType, copyArgs[]);
	if (copied == ecrs.registry.invalidEntity) return Lowered.failed;
	if (joinEntity == ecrs.registry.invalidEntity) {
		joinEntity = copied;
		return Lowered.done;
	}
	ecrs.registry.EntityId[2] shareArgs = [copied, joinEntity];
	return emitCallStatement(state, line, state.handles.shareRegister, resultType, shareArgs[]) == ecrs.registry.invalidEntity ? Lowered.failed : Lowered.done;
}

private Lowered finalizeIfJoin(ref State state, ecrs.registry.EntityId line, bool producesValue, bool scalarJoin, ecrs.registry.EntityId resultType, ecrs.registry.EntityId joinEntity, ecrs.registry.EntityId cell) {
	if (!producesValue) return Lowered.done;
	if (scalarJoin) {
		if (joinEntity == ecrs.registry.invalidEntity) return Lowered.done;
		return pushBinding(state, Binding(line, joinEntity, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
	}
	if (state.handles.pointersLoad == ecrs.registry.invalidEntity) return Lowered.pending;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, resultType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	cast(void) recordAggregateOrigin(state, loaded, cell, resultType, false, null);
	return pushBinding(state, Binding(line, loaded, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private ecrs.registry.EntityId emitStackCell(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId elementType) {
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable ptrBits = state.evaluation.targetPointerBits != 0 ? state.evaluation.targetPointerBits : size_t.sizeof * 8;
	immutable pointerType = doir.core.types.constructed(*state.evaluation, state.handles.stackAllocate, line, elementType, 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(ptrBits, ptrBits));
	if (pointerType == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable typeHolder = createComptimeHolder(state, line, doir.core.resolution.builtinNamed(*state.evaluation, "type"), doir.core.components.semantics.Comptime([elementType], 0, doir.core.components.semantics.ComptimeKind.entity));
	if (typeHolder == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId[1] allocArgs = [typeHolder];
	return emitCallStatement(state, line, state.handles.stackAllocate, pointerType, allocArgs[]);
}

// bounded: `maxDepth`, through `lowerLoopCore`
private Lowered lowerWhile(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth) {
	immutable resultType = resolvedLineType(state, line);
	if (resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType)
		return lowerArrayWhile(state, line, resultType, given[0]);
	return lowerLoopCore(state, line, ecrs.registry.invalidEntity, given[0], ecrs.registry.invalidEntity, given[1], depth);
}

// bounded: `maxDepth`, through `lowerLoopCore` / `lowerArrayFor`
private Lowered lowerFor(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth) {
	immutable resultType = resolvedLineType(state, line);
	if (resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType)
		return lowerArrayFor(state, line, resultType, given, depth);
	Yield initYield;
	immutable initialized = spliceBlock(state, line, given[0], depth, RegionMode.directSplice, initYield);
	if (initialized != Lowered.done) return initialized;
	return lowerLoopCore(state, line, ecrs.registry.invalidEntity, given[1], given[2].value.entity, given[3], depth);
}

private struct StaticCellValue {
	ecrs.registry.EntityId cell = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
}

private struct StaticLocalValue {
	ecrs.registry.EntityId source = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
	ecrs.registry.EntityId cell = ecrs.registry.invalidEntity;
}

private bool isStackCellEntity(ref State state, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*state.evaluation.store, entity);
	if (call is null) return false;
	char[256] buffer;
	return doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*state.evaluation.store, call.callee), buffer) == "stack.allocate";
}

private bool resolveStaticOperand(ref State state, ecrs.registry.EntityId argument, const(StaticLocalValue)[] locals, ref StaticLocalValue resolved) {
	auto store = state.evaluation.store;
	immutable target = doir.core.types.through(*store, argument);
	for (size_t i = locals.length; i > 0; --i) {
		if (locals[i - 1].source == argument || locals[i - 1].source == target) {
			resolved = locals[i - 1];
			return true;
		}
	}
	const found = lookUpOperand(state, argument);
	if (found.isNull) return false;
	const bound = found.get;
	if (bound.kind == BindingKind.comptime) {
		resolved = StaticLocalValue(argument, bound.value, ecrs.registry.invalidEntity);
		return true;
	}
	if (isStackCellEntity(state, bound.loweredEntity)) {
		resolved = StaticLocalValue(argument, doir.core.components.semantics.Comptime.init, bound.loweredEntity);
		return true;
	}
	if (const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, bound.loweredEntity)) {
		if (doir.core.types.through(*store, call.callee) == state.handles.comptimeToRuntime) {
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, bound.loweredEntity);
			if (inputs !is null && fp.dynarray.size(inputs.related) == 1) {
				if (const constant = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, inputs.related[0])) {
					resolved = StaticLocalValue(argument, *constant, ecrs.registry.invalidEntity);
					return true;
				}
			}
		}
	}
	return false;
}

private bool isPureStaticLoopOp(const(char)[] path) {
	return fp.string.startsWith(path, "integer.") || fp.string.startsWith(path, "logical_")
		|| fp.string.startsWith(path, "bitwise_") || fp.string.startsWith(path, "shift_");
}

private bool evalStaticCellStore(ref State state, const(ecrs.registry.EntityId)[] arguments, const(StaticLocalValue)[] locals, ref fp.dynarray.DynamicArray!StaticCellValue cells) {
	StaticLocalValue targetVal, sourceVal;
	if (!resolveStaticOperand(state, arguments[0], locals, targetVal) || targetVal.cell == ecrs.registry.invalidEntity) return false;
	if (!resolveStaticOperand(state, arguments[1], locals, sourceVal) || sourceVal.cell != ecrs.registry.invalidEntity) return false;
	foreach (ref slot; fp.dynarray.slice(cells)) {
		if (slot.cell == targetVal.cell) {
			slot.value = sourceVal.value;
			return true;
		}
	}
	return fp.dynarray.pushBack(cells, StaticCellValue(targetVal.cell, sourceVal.value));
}

private bool evalStaticCellLoad(ref State state, ecrs.registry.EntityId entry, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!StaticLocalValue locals, const(StaticCellValue)[] cells) {
	StaticLocalValue ptrVal;
	if (!resolveStaticOperand(state, arguments[0], fp.dynarray.slice(locals), ptrVal) || ptrVal.cell == ecrs.registry.invalidEntity) return false;
	foreach (ref slot; cells) {
		if (slot.cell == ptrVal.cell)
			return fp.dynarray.pushBack(locals, StaticLocalValue(entry, slot.value, ecrs.registry.invalidEntity));
	}
	return false;
}

private bool evalStaticPureCall(ref State state, ecrs.registry.EntityId entry, ecrs.registry.EntityId callee, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!StaticLocalValue locals) {
	if (!isPureStaticLoopOp(path) || arguments.length > 4 || isInlineDispatchedBitwiseOrShift(*state.evaluation, callee, path)) return false;
	const hook = doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision);
	if (hook is null) return false;
	doir.core.components.semantics.Comptime[4] argVals;
	foreach (i, argument; arguments) {
		StaticLocalValue resolvedArg;
		if (!resolveStaticOperand(state, argument, fp.dynarray.slice(locals), resolvedArg) || resolvedArg.cell != ecrs.registry.invalidEntity) return false;
		argVals[i] = resolvedArg.value;
	}
	doir.core.components.semantics.Comptime computed;
	if (hook(state.evaluation, entry, entry, callee, argVals.ptr, arguments.length, &computed) != doir.core.host.HookResult.done) return false;
	return fp.dynarray.pushBack(locals, StaticLocalValue(entry, computed, ecrs.registry.invalidEntity));
}

private bool evalStaticLoopBlock(ref State state, ecrs.registry.EntityId blockEntity, ref fp.dynarray.DynamicArray!StaticCellValue cells, ref doir.core.components.semantics.Comptime yielded, ref bool hasYield) {
	auto store = state.evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity);
	if (entries is null) return false;
	fp.dynarray.DynamicArray!StaticLocalValue locals;
	scope(exit) fp.dynarray.free(locals);
	hasYield = false;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			StaticLocalValue resolved;
			if (!resolveStaticOperand(state, entry, fp.dynarray.slice(locals), resolved)) return false;
			resolved.source = entry;
			if (!fp.dynarray.pushBack(locals, resolved)) return false;
			continue;
		}
		const call = ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, entry);
		immutable callee = doir.core.types.through(*store, call.callee);
		char[256] buffer;
		const path = doir.core.folding.stdPath(*state.evaluation, callee, buffer);
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entry);
		const arguments = inputs !is null ? fp.dynarray.slice(inputs.related) : null;
		if (path == "block_result" && arguments.length == 1) {
			StaticLocalValue resolved;
			if (!resolveStaticOperand(state, arguments[0], fp.dynarray.slice(locals), resolved) || resolved.cell != ecrs.registry.invalidEntity) return false;
			yielded = resolved.value;
			hasYield = true;
			return true;
		}
		if ((path == "comptime_to_runtime" || path == "comptime_to_runtime_if_needed") && arguments.length == 1) {
			StaticLocalValue resolved;
			if (!resolveStaticOperand(state, arguments[0], fp.dynarray.slice(locals), resolved)) return false;
			resolved.source = entry;
			if (!fp.dynarray.pushBack(locals, resolved)) return false;
			continue;
		}
		if (path == "pointers.store" && arguments.length >= 2) {
			if (!evalStaticCellStore(state, arguments, fp.dynarray.slice(locals), cells)) return false;
			continue;
		}
		if (path == "pointers.load" && arguments.length >= 1) {
			if (!evalStaticCellLoad(state, entry, arguments, locals, fp.dynarray.slice(cells))) return false;
			continue;
		}
		if (!evalStaticPureCall(state, entry, callee, path, arguments, locals)) return false;
	}
	return true;
}

// bounded: `maxDepth`, through nested blocks
private bool blockMutatesTrackedCell(ref State state, ecrs.registry.EntityId blockEntity, const(StaticCellValue)[] cells, size_t depth) {
	if (cells.length == 0) return false;
	if (depth >= maxDepth) return true;
	auto store = state.evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity);
	if (entries is null) return false;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			if (blockMutatesTrackedCell(state, entry, cells, depth + 1)) return true;
			continue;
		}
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entry);
		if (call is null) continue;
		char[256] buffer;
		const path = doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*store, call.callee), buffer);
		if (path == "pointers.load") continue;
		const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entry);
		if (inputs is null) continue;
		foreach (argument; fp.dynarray.slice(inputs.related)) {
			const bound = lookUpOperand(state, argument);
			if (bound.isNull || bound.get.kind == BindingKind.comptime) continue;
			foreach (ref tracked; cells)
				if (bound.get.loweredEntity == tracked.cell) return true;
		}
	}
	return false;
}

private enum StaticTripStatus : ubyte { unknown, matched, mismatch }

private StaticTripStatus analyzeStaticForTripCount(ref State state, const(Binding)[] given, ulong expectedLen) {
	if (given[0].kind != BindingKind.comptime || given[1].kind != BindingKind.comptime || given[2].kind != BindingKind.comptime || given[3].kind != BindingKind.comptime)
		return StaticTripStatus.unknown;
	fp.dynarray.DynamicArray!StaticCellValue cells;
	scope(exit) fp.dynarray.free(cells);
	doir.core.components.semantics.Comptime initVal;
	bool hasInitYield;
	hasInitYield = false;
	if (!evalStaticLoopBlock(state, given[0].value.entity, cells, initVal, hasInitYield))
		return StaticTripStatus.unknown;
	ulong trips = 0;
	while (trips <= expectedLen) {
		doir.core.components.semantics.Comptime condVal;
		bool hasCondYield;
		hasCondYield = false;
		if (!evalStaticLoopBlock(state, given[1].value.entity, cells, condVal, hasCondYield))
			return StaticTripStatus.unknown;
		if (!hasCondYield || condVal.kind != doir.core.components.semantics.ComptimeKind.integer)
			return StaticTripStatus.unknown;
		if (condVal.bits == 0) break;
		if (trips == expectedLen) return StaticTripStatus.mismatch;
		doir.core.components.semantics.Comptime stepVal;
		bool hasStepYield;
		hasStepYield = false;
		if (!evalStaticLoopBlock(state, given[2].value.entity, cells, stepVal, hasStepYield))
			return StaticTripStatus.unknown;
		++trips;
	}
	if (blockMutatesTrackedCell(state, given[3].value.entity, fp.dynarray.slice(cells), 0))
		return StaticTripStatus.unknown;
	return trips == expectedLen ? StaticTripStatus.matched : StaticTripStatus.mismatch;
}

private Lowered lowerArrayWhile(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId resultType, ref const Binding condBlock) {
	auto store = state.evaluation.store;
	const arrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, resultType);
	if (arrInfo is null || arrInfo.kind != doir.core.components.types.PointerKind.array)
		return failLowering(*state.evaluation, line, "B-Loop: `std.while` only yields `void` or comptime-counted `array(T, n)`", "use `std.collect_while` to collect values into a heap fat pointer");
	if (arrInfo.elementCount != 0)
		return failLowering(*state.evaluation, line, "B-Loop: `std.while` into `array(T, n)` requires `n == 0` because `while` has no comptime trip count", "use `std.for` for comptime-counted arrays or `std.collect_while` for dynamic heap collection");
	fp.dynarray.DynamicArray!StaticCellValue cells;
	scope(exit) fp.dynarray.free(cells);
	doir.core.components.semantics.Comptime condVal;
	bool hasCond;
	hasCond = false;
	immutable staticFalse = condBlock.kind == BindingKind.comptime
		&& evalStaticLoopBlock(state, condBlock.value.entity, cells, condVal, hasCond)
		&& hasCond && condVal.kind == doir.core.components.semantics.ComptimeKind.integer && condVal.bits == 0;
	if (!staticFalse)
		return failLowering(*state.evaluation, line, "B-Loop: `std.while` into `array(T, 0)` requires a comptime-false condition", "use `std.collect_while` for runtime-controlled loops");
	immutable cell = emitStackCell(state, line, resultType);
	if (cell == ecrs.registry.invalidEntity || state.handles.pointersLoad == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, resultType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	cast(void) recordAggregateOrigin(state, loaded, cell, resultType, false, null);
	return pushBinding(state, Binding(line, loaded, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private ecrs.registry.EntityId emitWordConstant(ref State state, ecrs.registry.EntityId line, ulong value) {
	immutable holder = createComptimeHolder(state, line, state.handles.pointerSizedType, doir.core.components.semantics.Comptime([state.handles.pointerSizedType], value, doir.core.components.semantics.ComptimeKind.integer));
	if (holder == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (state.mode != LowerMode.runtime) return holder;
	ecrs.registry.EntityId[1] convertArgs = [holder];
	return emitCallStatement(state, line, state.handles.comptimeToRuntime, state.handles.pointerSizedType, convertArgs[]);
}

private bool emitArrayStoreAndAdvance(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId baseElemPtr, ecrs.registry.EntityId elemPtrType, ecrs.registry.EntityId elemType, ecrs.registry.EntityId iterSlot, ecrs.registry.EntityId oneWord, ref const Binding bodyValue) {
	ecrs.registry.EntityId[1] iterLoadArgs = [iterSlot];
	immutable curIter = emitCallStatement(state, line, state.handles.pointersLoad, state.handles.pointerSizedType, iterLoadArgs[]);
	ecrs.registry.EntityId[2] elemPtrArgs = [baseElemPtr, curIter];
	immutable slotPtr = emitCallStatement(state, line, state.handles.pointersElementPointer, elemPtrType, elemPtrArgs[]);
	immutable valEntity = materializeOperand(state, line, bodyValue);
	if (curIter == ecrs.registry.invalidEntity || slotPtr == ecrs.registry.invalidEntity || valEntity == ecrs.registry.invalidEntity) return false;
	ecrs.registry.EntityId[2] elemStore = [slotPtr, valEntity];
	if (emitCallStatement(state, line, state.handles.pointersStore, elemType, elemStore[]) == ecrs.registry.invalidEntity) return false;
	ecrs.registry.EntityId[2] addArgs = [curIter, oneWord];
	immutable nextIter = emitCallStatement(state, line, state.handles.integerAdd, state.handles.pointerSizedType, addArgs[]);
	ecrs.registry.EntityId[2] iterStore = [iterSlot, nextIter];
	return nextIter != ecrs.registry.invalidEntity && emitCallStatement(state, line, state.handles.pointersStore, state.handles.pointerSizedType, iterStore[]) != ecrs.registry.invalidEntity;
}

private bool hasArrayForHandles(ref const State state) {
	return state.handles.integerAdd != ecrs.registry.invalidEntity
		&& state.handles.pointersLoad != ecrs.registry.invalidEntity
		&& state.handles.pointersStore != ecrs.registry.invalidEntity
		&& state.handles.pointersElementPointer != ecrs.registry.invalidEntity
		&& state.handles.reinterpretBits != ecrs.registry.invalidEntity;
}

// bounded: `maxDepth`, through `lowerSpliceForLoop`
private Lowered lowerArrayFor(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId resultType, const(Binding)[] given, size_t depth) {
	auto store = state.evaluation.store;
	const arrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, resultType);
	if (arrInfo is null || arrInfo.kind != doir.core.components.types.PointerKind.array)
		return failLowering(*state.evaluation, line, "B-Loop: `std.for` only yields `void` or comptime-counted `array(T, n)`", "use `std.collect_for` to collect values into a heap fat pointer");
	immutable tripStatus = analyzeStaticForTripCount(state, given, arrInfo.elementCount);
	if (tripStatus == StaticTripStatus.unknown)
		return failLowering(*state.evaluation, line, "B-Loop: `array(T, n)` loop destination requires a comptime-known trip count", "use `std.collect_for` for runtime-counted heap collection");
	if (tripStatus == StaticTripStatus.mismatch)
		return failLowering(*state.evaluation, line, "B-Loop: `std.for` iteration count did not match `array(T, n)` length", "match the array length to the loop trip count");
	immutable notOp = conditionNotHandle(state);
	immutable cell = emitStackCell(state, line, resultType);
	immutable iterSlot = emitStackCell(state, line, state.handles.pointerSizedType);
	immutable zeroWord = emitWordConstant(state, line, 0);
	immutable oneWord = emitWordConstant(state, line, 1);
	if (cell == ecrs.registry.invalidEntity || iterSlot == ecrs.registry.invalidEntity || zeroWord == ecrs.registry.invalidEntity || oneWord == ecrs.registry.invalidEntity || notOp == ecrs.registry.invalidEntity || !hasArrayForHandles(state))
		return Lowered.failed;
	immutable elemType = doir.core.types.through(*store, arrInfo.pointee);
	immutable ptrBits = state.evaluation.targetPointerBits != 0 ? state.evaluation.targetPointerBits : size_t.sizeof * 8;
	immutable elemPtrType = doir.core.types.constructed(*state.evaluation, state.handles.stackAllocate, line, elemType, 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(ptrBits, ptrBits));
	ecrs.registry.EntityId[1] castArgs = [cell];
	immutable baseElemPtr = emitCallStatement(state, line, state.handles.reinterpretBits, elemPtrType, castArgs[]);
	ecrs.registry.EntityId[2] zeroStore = [iterSlot, zeroWord];
	if (baseElemPtr == ecrs.registry.invalidEntity || emitCallStatement(state, line, state.handles.pointersStore, state.handles.pointerSizedType, zeroStore[]) == ecrs.registry.invalidEntity) return Lowered.failed;
	Yield initYield;
	immutable initialized = spliceBlock(state, line, given[0], depth, RegionMode.directSplice, initYield);
	if (initialized != Lowered.done) return initialized;
	immutable headerLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.loopHeader);
	immutable exitLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.loopExit);
	if (headerLabel == ecrs.registry.invalidEntity || exitLabel == ecrs.registry.invalidEntity || !appendStatement(state, headerLabel)) return Lowered.failed;
	Yield condYield;
	immutable condDone = lowerSpliceForLoop(state, line, given[1].value.entity, depth, condYield);
	if (condDone != Lowered.done) return condDone;
	ecrs.registry.EntityId[1] notArg = [materializeOperand(state, line, condYield.value)];
	immutable stopping = emitCallStatement(state, line, notOp, state.handles.u1Type, notArg[]);
	ecrs.registry.EntityId[2] exitArgs = [stopping, exitLabel];
	if (stopping == ecrs.registry.invalidEntity || emitCallStatement(state, line, state.handles.jumpToIf, state.handles.voidType, exitArgs[]) == ecrs.registry.invalidEntity) return Lowered.failed;
	Yield bodyYield;
	immutable bodyDone = lowerSpliceForLoop(state, line, given[3].value.entity, depth, bodyYield);
	if (bodyDone != Lowered.done) return bodyDone;
	if (!bodyYield.yielded) return failLowering(*state.evaluation, line, "B-Loop: value-yielding `std.for` body yielded no value", "end the loop body with `std.block_result(value)`");
	if (!emitArrayStoreAndAdvance(state, line, baseElemPtr, elemPtrType, elemType, iterSlot, oneWord, bodyYield.value)) return Lowered.failed;
	Yield stepYield;
	immutable stepDone = lowerSpliceForLoop(state, line, given[2].value.entity, depth, stepYield);
	if (stepDone != Lowered.done) return stepDone;
	ecrs.registry.EntityId[1] backEdge = [headerLabel];
	if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, backEdge[], doir.core.components.lowering.RegionRole.loopBackEdge) == ecrs.registry.invalidEntity || !appendStatement(state, exitLabel))
		return Lowered.failed;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, resultType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	cast(void) recordAggregateOrigin(state, loaded, cell, resultType, false, null);
	return pushBinding(state, Binding(line, loaded, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private ecrs.registry.EntityId conditionNotHandle(ref State state) {
	if (state.targetHost == ecrs.registry.invalidEntity || findTargetStd(*state.evaluation, state.targetHost, "logical_not") != ecrs.registry.invalidEntity)
		return state.handles.logicalNot;
	return state.handles.bitwiseNot != ecrs.registry.invalidEntity ? state.handles.bitwiseNot : state.handles.logicalNot;
}

// bounded: `maxDepth`, through `lowerBlockEntries`
private Lowered lowerLoopCore(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId, ref const Binding condBlock, ecrs.registry.EntityId stepEntity, ref const Binding bodyBlock, size_t depth) {
	immutable notOp = conditionNotHandle(state);
	if (state.handles.placeLabel == ecrs.registry.invalidEntity || state.handles.jumpTo == ecrs.registry.invalidEntity || state.handles.jumpToIf == ecrs.registry.invalidEntity || notOp == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(*state.evaluation, line, "lowering loops requires `std.place_label`, `std.jump_to`, `std.jump_to_if`, and `std.logical_not`");
		return Lowered.pending;
	}
	immutable headerLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.loopHeader);
	immutable exitLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.loopExit);
	if (headerLabel == ecrs.registry.invalidEntity || exitLabel == ecrs.registry.invalidEntity) return Lowered.failed;
	if (!appendStatement(state, headerLabel)) return Lowered.failed;

	Yield condYield;
	immutable condDone = lowerSpliceForLoop(state, line, condBlock.value.entity, depth, condYield);
	if (condDone != Lowered.done) return condDone;
	if (!condYield.yielded || condYield.value.kind == BindingKind.comptime) {
		if (condYield.yielded && condYield.value.value.kind == doir.core.components.semantics.ComptimeKind.integer && condYield.value.value.bits == 0) {
			ecrs.registry.EntityId[1] skip = [exitLabel];
			if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, skip[]) == ecrs.registry.invalidEntity) return Lowered.failed;
			return appendStatement(state, exitLabel) ? Lowered.done : Lowered.failed;
		}
		if (!condYield.yielded) return failLowering(*state.evaluation, line, "B-Loop: loop condition block yields no `u1` value", "end the condition block with `std.block_result(cond)`");
	}
	if (condYield.value.kind != BindingKind.comptime) {
		ecrs.registry.EntityId[1] notArg = [condYield.value.loweredEntity];
		immutable stopping = emitCallStatement(state, line, notOp, state.handles.u1Type, notArg[]);
		if (stopping == ecrs.registry.invalidEntity) return Lowered.failed;
		ecrs.registry.EntityId[2] exitArgs = [stopping, exitLabel];
		if (emitCallStatement(state, line, state.handles.jumpToIf, state.handles.voidType, exitArgs[]) == ecrs.registry.invalidEntity) return Lowered.failed;
	}
	Yield bodyYield;
	immutable bodyDone = lowerSpliceForLoop(state, line, bodyBlock.value.entity, depth, bodyYield);
	if (bodyDone != Lowered.done) return bodyDone;
	if (stepEntity != ecrs.registry.invalidEntity) {
		Yield stepYield;
		immutable stepDone = lowerSpliceForLoop(state, line, stepEntity, depth, stepYield);
		if (stepDone != Lowered.done) return stepDone;
	}
	ecrs.registry.EntityId[1] backEdge = [headerLabel];
	if (emitCallStatement(state, line, state.handles.jumpTo, state.handles.voidType, backEdge[], doir.core.components.lowering.RegionRole.loopBackEdge) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return appendStatement(state, exitLabel) ? Lowered.done : Lowered.failed;
}

// bounded: `maxDepth`, through `lowerBlockEntity`
private Lowered lowerSpliceForLoop(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId blockEntity, size_t depth, ref Yield yield) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*state.evaluation.store, blockEntity))
		return failLowering(*state.evaluation, line, "B-Inline: loop operand is not a block", "pass a block declared with `: block = { ... }`");
	immutable mark = fp.dynarray.size(state.bindings);
	++state.dynamicDepth;
	scope(exit) {
		--state.dynamicDepth;
		cast(void) fp.dynarray.resize(state.bindings, mark);
	}
	return lowerBlockEntity(state, blockEntity, depth + 1, RegionMode.branchSplice, yield);
}


// --- helpers: calls, inlining, and primitives --------------------------------

private Lowered lowerShareRegister(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given) {
	if (given.length != 2 || given[0].kind != BindingKind.runtime || given[1].kind != BindingKind.runtime)
		return failLowering(*state.evaluation, line, "REG-Share: `compiler.assembler.share_register` requires two runtime values", "pass two runtime bindings of the same type");
	immutable resultType = resolvedLineType(state, line);
	ecrs.registry.EntityId[2] operands = [given[0].loweredEntity, given[1].loweredEntity];
	if (emitCallStatement(state, line, callee, resultType, operands[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return pushBinding(state, Binding(line, given[0].loweredEntity, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered lowerPinRegister(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given) {
	if (given.length != 3 || given[1].kind != BindingKind.runtime)
		return failLowering(*state.evaluation, line, "REG-Phys: `compiler.assembler.pin_register` requires a runtime value", "convert constants with `std.comptime_to_runtime` before pinning");
	if (given[2].kind != BindingKind.comptime || given[2].value.kind != doir.core.components.semantics.ComptimeKind.integer)
		return failLowering(*state.evaluation, line, "REG-Phys: `compiler.assembler.pin_register` requires a comptime register number", "pass a constant `compiler.assembler.register` value");
	immutable typeOperand = materializeOperand(state, line, given[0]);
	immutable regOperand = materializeOperand(state, line, given[2]);
	if (typeOperand == ecrs.registry.invalidEntity || regOperand == ecrs.registry.invalidEntity)
		return Lowered.failed;
	immutable resultType = resolvedLineType(state, line);
	ecrs.registry.EntityId[3] operands = [typeOperand, given[1].loweredEntity, regOperand];
	if (emitCallStatement(state, line, callee, resultType, operands[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, resultType, given[2].value, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
}

private Lowered lowerClobberRegisters(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given) {
	if (given.length == 0) return Lowered.done;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) operands;
	scope(exit) fp.dynarray.free(operands);
	foreach (ref bound; given) {
		if (bound.kind != BindingKind.comptime || bound.value.kind != doir.core.components.semantics.ComptimeKind.integer)
			return failLowering(*state.evaluation, line, "REG-Phys: `compiler.assembler.clobber_registers` requires comptime register numbers", "pass constant `compiler.assembler.register` values");
		immutable regOperand = materializeOperand(state, line, bound);
		if (regOperand == ecrs.registry.invalidEntity) return Lowered.failed;
		if (!fp.dynarray.pushBack(operands, regOperand)) return refuseLowering(*state.evaluation);
	}
	immutable resultType = state.handles.voidType != ecrs.registry.invalidEntity ? state.handles.voidType : resolvedLineType(state, line);
	if (emitCallStatement(state, line, callee, resultType, fp.dynarray.slice(operands)) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return Lowered.done;
}

private bool isVariadicRuntimeOp(const(char)[] path) {
	return path == "variadic.start" || path == "variadic.arg" || path == "variadic.copy" || path == "variadic.end";
}

private ecrs.registry.EntityId findMachineVaList(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetHost) {
	const(char[])[2] machinePath = ["machine", "va_list"];
	if (targetHost != ecrs.registry.invalidEntity) {
		immutable onTarget = findPathAny(evaluation, targetHost, machinePath[]);
		if (onTarget == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		immutable resolved = doir.core.types.demandThrough(evaluation, onTarget);
		return doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.none ? resolved : ecrs.registry.invalidEntity;
	}
	foreach (level; fp.dynarray.slice(evaluation.levels)) {
		immutable onLevel = findPathAny(evaluation, level, machinePath[]);
		if (onLevel == ecrs.registry.invalidEntity) continue;
		immutable resolved = doir.core.types.demandThrough(evaluation, onLevel);
		if (doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.none) return resolved;
	}
	return ecrs.registry.invalidEntity;
}

private bool isVaListPointerType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId candidateType, ecrs.registry.EntityId vaListType) {
	if (candidateType == ecrs.registry.invalidEntity) return false;
	immutable resolved = doir.core.types.demandThrough(evaluation, candidateType);
	const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, resolved);
	if (pointer is null || pointer.kind != doir.core.components.types.PointerKind.pointer) return false;
	if (vaListType == ecrs.registry.invalidEntity) return true;
	return doir.core.types.equivalent(evaluation, pointer.pointee, vaListType);
}

private Lowered validateVariadicPrimitive(ref State state, ecrs.registry.EntityId line, const(char)[] path, const(Binding)[] given) {
	auto evaluation = state.evaluation;
	if (path == "variadic.start" && !state.lowered.isRuntimeVariadic)
		return failLowering(*evaluation, line, "F-Pack: `std.variadic.start` may only be called inside a `std.functions.runtime_variadic` function", "mark the enclosing function type with `std.functions.runtime_variadic`");
	immutable vaListType = findMachineVaList(*evaluation, state.targetHost);
	if (state.targetHost != ecrs.registry.invalidEntity && vaListType == ecrs.registry.invalidEntity)
		return failLowering(*evaluation, line, "T-Optional: the active target backend does not provide `machine.va_list` for `std.variadic.*`", "query `std.variadic.available()` first or build for a target that defines `machine.va_list`");
	immutable pointerCount = path == "variadic.copy" ? 2 : 1;
	if (given.length < pointerCount)
		return failLowering(*evaluation, line, "F-Pack: malformed `std.variadic` call", "pass a pointer to `std.variadic.list`");
	foreach (argIndex; 0 .. pointerCount) {
		if (!isVaListPointerType(*evaluation, given[argIndex].type, vaListType))
			return failLowering(*evaluation, line, "F-Pack: `std.variadic` expects a pointer to `std.variadic.list`", "allocate `std.variadic.list` on the stack with `std.stack.allocate(std.variadic.list)`");
	}
	if (path == "variadic.arg") {
		if (given.length != 1)
			return failLowering(*evaluation, line, "F-Pack: `std.variadic.arg` takes only a pointer to `std.variadic.list`; its result type is deduced from the destination", "write `x : std.i32 = std.variadic.arg(ap)`");
		immutable argType = resolvedLineType(state, line);
		immutable shape = argType == ecrs.registry.invalidEntity ? doir.core.types.Shape.none : doir.core.types.shapeOf(*evaluation.store, argType);
		immutable alwaysCt = argType != ecrs.registry.invalidEntity && (doir.core.types.flagsAt(*evaluation, argType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
		if (shape == doir.core.types.Shape.none || shape == doir.core.types.Shape.function_ || argType == state.handles.voidType || alwaysCt)
			return failLowering(*evaluation, line, "F-Pack: `std.variadic.arg` requires a concrete runtime destination type", "declare the destination with a scalar, pointer, vector, or aggregate type");
	}
	return Lowered.done;
}

private bool isPlaceLabelEntity(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, entity);
	if (call is null) return false;
	char[256] pathBuf;
	return doir.core.folding.stdPath(evaluation, doir.core.types.through(*evaluation.store, call.callee), pathBuf) == "place_label";
}

private ecrs.registry.EntityId resolveLabelBinding(ref State state, ref const Binding bound) {
	if (bound.kind == BindingKind.label) return bound.loweredEntity;
	if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity
		&& isPlaceLabelEntity(*state.evaluation, bound.value.entity))
		return bound.value.entity;
	return ecrs.registry.invalidEntity;
}

private bool appendExtraSuccessorsUnique(ref State state, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] targets) {
	auto store = state.evaluation.store;
	auto extra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement);
	if (extra is null) {
		state.evaluation.refused = true;
		return false;
	}
	foreach (target; targets) {
		bool seen = false;
		foreach (existing; fp.dynarray.slice(extra.related))
			if (existing == target) { seen = true; break; }
		if (!seen && !fp.dynarray.pushBack(extra.related, target)) {
			state.evaluation.refused = true;
			return false;
		}
	}
	return true;
}

private Lowered emitJumpTableStatement(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given) {
	if (given.length < 2)
		return failLowering(*state.evaluation, line, "B-Label: `std.jump_table` requires an index and a default target label", "pass index, default label, and target labels");
	Binding indexEntry = given[0];
	if (state.mode == LowerMode.runtime && indexEntry.kind == BindingKind.comptime
		&& indexEntry.value.kind != doir.core.components.semantics.ComptimeKind.entity
		&& indexEntry.value.kind != doir.core.components.semantics.ComptimeKind.none) {
		immutable runtimeIdx = materializeRuntimeBound(state, line, indexEntry);
		if (runtimeIdx == ecrs.registry.invalidEntity)
			return failLowering(*state.evaluation, line, "WF-ToRuntime: a constant is an operand of runtime code here, without `std.comptime_to_runtime`", "name the constant and convert it with `std.comptime_to_runtime` first");
		indexEntry = Binding(indexEntry.source, runtimeIdx, indexEntry.type, doir.core.components.semantics.Comptime.init, BindingKind.runtime);
	}
	immutable indexOperand = materializeOperand(state, line, indexEntry);
	if (indexOperand == ecrs.registry.invalidEntity) return Lowered.failed;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) operands;
	scope(exit) fp.dynarray.free(operands);
	if (!fp.dynarray.pushBack(operands, indexOperand)) return refuseLowering(*state.evaluation);
	immutable defaultLabel = resolveLabelBinding(state, given[1]);
	if (defaultLabel == ecrs.registry.invalidEntity)
		return failLowering(*state.evaluation, line, "B-Label: `std.jump_table` default target must be a label declared with `std.place_label`", "pass a label from `std.place_label()`");
	if (!fp.dynarray.pushBack(operands, defaultLabel)) return refuseLowering(*state.evaluation);
	if (given.length == 3 && given[2].kind == BindingKind.comptime && given[2].value.kind == doir.core.components.semantics.ComptimeKind.entity) {
		if (const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*state.evaluation.store, given[2].value.entity)) {
			foreach (ref item; fp.dynarray.slice(pack.items)) {
				immutable isLabelItem = item.value.kind == doir.core.components.semantics.ComptimeKind.entity
					&& isPlaceLabelEntity(*state.evaluation, item.value.entity);
				immutable lbl = isLabelItem ? item.value.entity : ecrs.registry.invalidEntity;
				if (lbl == ecrs.registry.invalidEntity)
					return failLowering(*state.evaluation, line, "B-Label: every `std.jump_table` pack element must be a label declared with `std.place_label`", "pass labels from `std.place_label()`");
				if (!fp.dynarray.pushBack(operands, lbl)) return refuseLowering(*state.evaluation);
			}
		} else {
			immutable lbl = resolveLabelBinding(state, given[2]);
			if (lbl == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "B-Label: `std.jump_table` target must be a label declared with `std.place_label`", "pass labels from `std.place_label()`");
			if (!fp.dynarray.pushBack(operands, lbl)) return refuseLowering(*state.evaluation);
		}
	} else {
		foreach (ref targetBound; given[2 .. $]) {
			immutable lbl = resolveLabelBinding(state, targetBound);
			if (lbl == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "B-Label: `std.jump_table` target must be a label declared with `std.place_label`", "pass labels from `std.place_label()`");
			if (!fp.dynarray.pushBack(operands, lbl)) return refuseLowering(*state.evaluation);
		}
	}
	const opSlice = fp.dynarray.slice(operands);
	immutable statement = emitCallStatement(state, line, callee, state.handles.voidType, opSlice);
	if (statement == ecrs.registry.invalidEntity || !propagateExtraSuccessors(state, line, statement))
		return Lowered.failed;
	return appendExtraSuccessorsUnique(state, statement, opSlice[1 .. $]) ? Lowered.done : Lowered.failed;
}

private Lowered validateOptionalAlignmentArg(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t alignIndex, string message, string hint) {
	if (given.length <= alignIndex) return Lowered.done;
	if (given[alignIndex].kind != BindingKind.comptime || given[alignIndex].value.kind != doir.core.components.semantics.ComptimeKind.integer)
		return failLowering(*state.evaluation, line, message, hint);
	immutable reqAlign = given[alignIndex].value.bits;
	if (reqAlign != 0 && ((reqAlign & (reqAlign - 1)) != 0 || reqAlign > uint.max))
		return failLowering(*state.evaluation, line, message, hint);
	return Lowered.done;
}

private Lowered emitFlatPrimitive(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given) {
	if (path == "jump_table") return emitJumpTableStatement(state, line, callee, given);
	if (path == "stack.allocate") {
		immutable alignChecked = validateOptionalAlignmentArg(state, line, given, 1, "MEM-Stack: stack allocation alignment must be comptime zero or a power of two", "pass 0 for natural alignment or a power-of-two byte alignment such as 16, 32, or 64");
		if (alignChecked != Lowered.done) return alignChecked;
	}
	immutable isLoadAlign = (path == "pointers.load" || path == "pointers.load_volatile") && given.length >= 2;
	immutable isStoreAlign = (path == "pointers.store" || path == "pointers.store_volatile") && given.length >= 3;
	if (isLoadAlign || isStoreAlign) {
		immutable alignChecked = validateOptionalAlignmentArg(state, line, given, isLoadAlign ? 1 : 2, "MEM-Access: explicit access alignment must be comptime zero or a power of two", "pass 0 for natural alignment, 1 for unaligned access, or a power-of-two byte alignment");
		if (alignChecked != Lowered.done) return alignChecked;
	}
	if (isVariadicRuntimeOp(path)) {
		immutable checked = validateVariadicPrimitive(state, line, path, given);
		if (checked != Lowered.done) return checked;
	}
	immutable allowComptime = state.mode == LowerMode.comptime || path == "stack.allocate" || path == "stack.allocate_array" || path == "copy" || path == "pointers.load_field" || path == "pointers.store_field" || path == "types.field_pointer" || path == "pointers.null";
	fp.dynarray.DynamicArray!Binding materialized;
	scope(exit) fp.dynarray.free(materialized);
	foreach (argIndex, ref bound; given) {
		Binding entry = bound;
		immutable keepComptime = allowComptime || (isLoadAlign && argIndex == 1) || (isStoreAlign && argIndex == 2);
		if (!keepComptime
			&& !(bound.type != ecrs.registry.invalidEntity && (doir.core.types.flagsAt(*state.evaluation, bound.type, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
			&& bound.kind == BindingKind.comptime && bound.value.kind != doir.core.components.semantics.ComptimeKind.entity && bound.value.kind != doir.core.components.semantics.ComptimeKind.none) {
			immutable runtimeVal = materializeRuntimeBound(state, line, bound);
			if (runtimeVal == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "WF-ToRuntime: a constant is an operand of runtime code here, without `std.comptime_to_runtime`", "name the constant and convert it with `std.comptime_to_runtime` first");
			entry = Binding(bound.source, runtimeVal, bound.type, doir.core.components.semantics.Comptime.init, BindingKind.runtime);
		}
		if (!fp.dynarray.pushBack(materialized, entry)) return refuseLowering(*state.evaluation);
	}
	return emitFlatCall(state, line, callee, fp.dynarray.slice(materialized));
}

private Lowered emitFlatCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) operands;
	scope(exit) fp.dynarray.free(operands);
	foreach (ref bound; given) {
		immutable operand = materializeOperand(state, line, bound);
		if (operand == ecrs.registry.invalidEntity) return Lowered.failed;
		if (!fp.dynarray.pushBack(operands, operand)) return refuseLowering(*state.evaluation);
	}
	immutable resultType = resolvedLineType(state, line);
	immutable statement = emitCallStatement(state, line, callee, resultType, fp.dynarray.slice(operands));
	if (statement == ecrs.registry.invalidEntity || !propagateExtraSuccessors(state, line, statement)) return Lowered.failed;
	if (resultType == ecrs.registry.invalidEntity || resultType == state.handles.voidType) return Lowered.done;
	return pushBinding(state, Binding(line, statement, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private bool hasComptimeStageParam(ref State state, ecrs.registry.EntityId fnType) {
	if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*state.evaluation.store, fnType))
		foreach (parameter; fp.dynarray.slice(inputs.related))
			if (isComptimeParameterType(*state.evaluation, parameter, resolvedLineType(state, parameter))) return true;
	return false;
}

private bool shouldInlineCallee(ref State state, ecrs.registry.EntityId callee, const(Binding)[] given) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	immutable fnType = functionTypeOf(*evaluation, callee);
	if (fnType == ecrs.registry.invalidEntity) return true;
	immutable flags = doir.core.types.flagsAt(*evaluation, fnType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.RuntimeVariadic) != 0) return false;
	if (hasRoutineFlag(*evaluation, callee, doir.core.components.ast.Flags.Naked)) return false;
	immutable blockType = doir.core.resolution.builtinNamed(*evaluation, "block");
	immutable packType = doir.core.resolution.builtinNamed(*evaluation, "pack");
	if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, fnType))
		foreach (parameter; fp.dynarray.slice(inputs.related)) {
			immutable paramType = resolvedLineType(state, parameter);
			if (paramType == blockType || paramType == packType) return true;
		}
	foreach (ref bound; given)
		if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity && resolvedLineType(state, bound.value.entity) == blockType)
			return true;
	if ((flags & doir.core.components.ast.Flags.NeverInline) != 0) return false;
	if ((flags & doir.core.components.ast.Flags.Inline) != 0) return true;
	char[256] buffer;
	const stdName = doir.core.folding.stdPath(*evaluation, callee, buffer);
	if (stdName.length != 0 && !fp.string.startsWith(stdName, "emulated.") && !fp.string.startsWith(stdName, "os.")
		&& !fp.string.startsWith(stdName, "passes.") && !fp.string.startsWith(stdName, "optimize.")
		&& !fp.string.startsWith(stdName, "fat_pointers.")) {
		// Recursive or `never_comptime` backend emitter helpers inside `std` lower as direct calls (`L-Lower`).
		if (state.mode == LowerMode.comptime && (flags & doir.core.components.ast.Flags.NeverComptime) != 0)
			return false;
		if (callee == state.lowered.source && !hasComptimeStageParam(state, fnType))
			return false;
		return true;
	}
	if (state.mode == LowerMode.runtime && (flags & doir.core.components.ast.Flags.AlwaysComptime) != 0) return true;
	return false;
}

// bounded: `maxDepth`, through `lowerBlockEntries`
private Lowered inlineUserCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given, size_t depth, RegionMode mode) {
	if (!doir.core.evaluation.ensureBodyHydrated(*state.evaluation, callee))
		return Lowered.failed;
	immutable fnType = functionTypeOf(*state.evaluation, callee);
	immutable mark = fp.dynarray.size(state.bindings);
	immutable bound = bindInlineParameters(state, line, fnType, given);
	if (bound != Lowered.done) {
		cast(void) fp.dynarray.resize(state.bindings, mark);
		return bound;
	}
	immutable resultType = resolvedLineType(state, line);
	InlineReturnTarget target;
	target.resultType = resultType;
	target.exitLabel = createPendingLabel(state, line, doir.core.components.lowering.RegionRole.ifJoin);
	if (resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType && !isScalarRegisterType(*state.evaluation, resultType))
		target.joinCell = emitStackCell(state, line, resultType);

	InlineReturnTarget* savedTarget;
	savedTarget = state.inlineTarget;
	immutable savedDepth = state.dynamicDepth;
	state.inlineTarget = &target;
	++state.inlineDepth;
	state.dynamicDepth = 0;
	if (!fp.dynarray.pushBack(state.evaluation.inlinedCalls, line)) return refuseLowering(*state.evaluation);
	doir.core.evaluation.pushComptimeTrace(*state.evaluation, line, callee, doir.core.evaluation.ComptimeTraceKind.specialization);
	Yield inner;
	immutable lowered = lowerBlockEntity(state, callee, depth + 1, mode, inner);
	doir.core.evaluation.popComptimeTrace(*state.evaluation);
	cast(void) fp.dynarray.removeLast(state.evaluation.inlinedCalls, 1);
	state.inlineTarget = savedTarget;
	--state.inlineDepth;
	state.dynamicDepth = savedDepth;
	cast(void) fp.dynarray.resize(state.bindings, mark);
	if (lowered != Lowered.done) return lowered;
	return finalizeInlineResult(state, line, resultType, target, inner);
}

private Lowered finalizeInlineResult(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId resultType, ref InlineReturnTarget target, ref const Yield inner) {
	immutable producesValue = resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType;
	if (!target.used) {
		if (!inner.yielded) return Lowered.done;
		Binding bound = inner.value;
		bound.source = line;
		return pushBinding(state, bound) ? Lowered.done : Lowered.failed;
	}
	if (inner.yielded && !inner.emittedReturn && producesValue) {
		immutable assigned = emitJoinAssign(state, line, inner.value, resultType, target.joinEntity, target.joinCell);
		if (assigned != Lowered.done) return assigned;
	}
	if (!appendStatement(state, target.exitLabel)) return Lowered.failed;
	return finalizeIfJoin(state, line, producesValue, isScalarRegisterType(*state.evaluation, resultType), resultType, target.joinEntity, target.joinCell);
}

private Lowered bindInlinePackParameter(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId parameter, ecrs.registry.EntityId packType, const(Binding)[] given, ref size_t next) {
	auto store = state.evaluation.store;
	if (next < given.length && given[next].kind == BindingKind.comptime
		&& given[next].value.kind == doir.core.components.semantics.ComptimeKind.entity
		&& ecrs.context.hasComponent!(doir.core.components.semantics.PackValue)(*store, given[next].value.entity)) {
		Binding forwarded = given[next++];
		forwarded.source = parameter;
		return pushBinding(state, forwarded) ? Lowered.done : Lowered.failed;
	}
	immutable remaining = given.length - next;
	if (remaining > doir.core.limits.maxPack)
		return failLowering(*state.evaluation, line, "IL-Pack: pack has more elements than IL-Pack allows", "pass at most 256 elements to a variadic pack parameter");
	immutable packEntity = createDetached(state, line, doir.core.components.lowering.RegionRole.statement);
	if (packEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	doir.core.components.semantics.PackValue packValue;
	foreach (ref itemBound; given[next .. $]) {
		doir.core.components.semantics.Comptime itemVal;
		ecrs.registry.EntityId itemSrc = itemBound.source;
		if (itemBound.kind == BindingKind.label) {
			itemSrc = itemBound.loweredEntity;
			itemVal = doir.core.components.semantics.Comptime([itemBound.loweredEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
		} else if (itemBound.kind == BindingKind.comptime) {
			itemVal = itemBound.value;
		} else {
			itemSrc = itemBound.loweredEntity;
			itemVal = doir.core.components.semantics.Comptime([itemBound.loweredEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
		}
		if (!fp.dynarray.pushBack(packValue.items, doir.core.components.semantics.PackItem([itemSrc], itemVal))) {
			fp.dynarray.free(packValue.items);
			return refuseLowering(*state.evaluation);
		}
	}
	if (!ecrs.context.setComponent!(doir.core.components.semantics.PackValue)(*store, packEntity, packValue)) {
		fp.dynarray.free(packValue.items);
		return refuseLowering(*state.evaluation);
	}
	next = given.length;
	return pushBinding(state, Binding(parameter, ecrs.registry.invalidEntity, packType, doir.core.components.semantics.Comptime([packEntity], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)) ? Lowered.done : Lowered.failed;
}

private Lowered bindInlineParameters(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId fnType, const(Binding)[] given) {
	auto store = state.evaluation.store;
	if (fnType == ecrs.registry.invalidEntity) return given.length == 0 ? Lowered.done : failLowering(*state.evaluation, line, "L-Lower: callee has no function type", "declare the callee with a function type");
	ecrs.registry.EntityId[maxFormal] formalBuf;
	immutable formalCount = copyFunctionInputs(*store, fnType, formalBuf[]);
	if (formalCount == fp.pointer.notFound) return failLowering(*state.evaluation, line, "L-Lower: callee declares more parameters than core lowering binds", "declare at most thirty-two parameters");
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	const formal = formalBuf[0 .. formalCount];
	immutable deduced = doir.core.resolution.builtinNamed(*state.evaluation, "deduced_type");
	immutable packType = doir.core.resolution.builtinNamed(*state.evaluation, "pack");
	size_t next = 0;
	foreach (parameter; formal) {
		immutable paramType = resolvedLineType(state, parameter);
		if (paramType == deduced) continue;
		if (packType != ecrs.registry.invalidEntity && paramType == packType) {
			immutable packed = bindInlinePackParameter(state, line, parameter, packType, given, next);
			if (packed != Lowered.done) return packed;
			continue;
		}
		if (next >= given.length) {
			doir.core.types.demand(*state.evaluation, parameter);
			const defaultVal = doir.core.folding.valueOf(*state.evaluation, parameter);
			if (defaultVal.isNull) return failLowering(*state.evaluation, line, "L-Lower: call passes too few arguments", "pass one argument per parameter without a default");
			immutable defaultType = paramType != ecrs.registry.invalidEntity ? paramType : defaultVal.get.entity;
			immutable fromDefault = !isComptimeParameterType(*state.evaluation, parameter, paramType);
			if (!pushBinding(state, Binding(parameter, ecrs.registry.invalidEntity, defaultType, defaultVal.get, BindingKind.comptime, fromDefault))) return Lowered.failed;
			continue;
		}
		Binding bound = given[next++];
		bound.source = parameter;
		if (!pushBinding(state, bound)) return Lowered.failed;
	}
	if (next != given.length) return failLowering(*state.evaluation, line, "L-Lower: call passes too many arguments", "pass one argument per non-deduced parameter");
	foreach (parameter; formal) {
		if (resolvedLineType(state, parameter) != deduced) continue;
		ecrs.registry.EntityId solved = ecrs.registry.invalidEntity;
		if (returned !is null && returned.type == parameter) solved = resolvedLineType(state, line);
		foreach (typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			if (const argBound = findBinding(state, typed)) solved = bindingType(state, *argBound, typed);
			break;
		}
		if (solved != ecrs.registry.invalidEntity && !pushBinding(state, Binding(parameter, ecrs.registry.invalidEntity, doir.core.resolution.builtinNamed(*state.evaluation, "type"), doir.core.components.semantics.Comptime([solved], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)))
			return Lowered.failed;
	}
	return Lowered.done;
}

private Lowered finalizeCallTailOrBind(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId statement, ecrs.registry.EntityId resultType, ref Yield yield) {
	if (hasTailFlag(*state.evaluation.store, line) && state.inlineDepth == 0) {
		if (!setDetached!(doir.core.components.ast.Flags)(state, statement, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Tail)))
			return Lowered.failed;
		yield.yielded = true;
		yield.returned = true;
		yield.emittedReturn = true;
		return Lowered.done;
	}
	if (resultType == ecrs.registry.invalidEntity || resultType == state.handles.voidType) return Lowered.done;
	return pushBinding(state, Binding(line, statement, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered emitIndirectCall(ref State state, ecrs.registry.EntityId line, ref const Binding target, const(Binding)[] given, size_t depth, ref Yield yield) {
	ecrs.registry.EntityId targetEntity = ecrs.registry.invalidEntity;
	if (target.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
		targetEntity = materializeRuntimeBound(state, line, target);
		if (targetEntity == ecrs.registry.invalidEntity)
			return failLowering(*state.evaluation, line, "WF-ToRuntime: an indirect call requires a runtime function pointer", "convert a comptime function pointer with `std.comptime_to_runtime` first");
	} else {
		targetEntity = materializeOperand(state, line, target);
		if (targetEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	}
	bool indirectVariadic = false;
	size_t fixedCount = given.length;
	if (target.type != ecrs.registry.invalidEntity) {
		const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*state.evaluation.store, doir.core.types.demandThrough(*state.evaluation, target.type));
		if (ptrInfo !is null && ptrInfo.kind == doir.core.components.types.PointerKind.functionPointer
			&& doir.core.types.isRuntimeVariadicFunctionType(*state.evaluation, ptrInfo.pointee)) {
			indirectVariadic = true;
			fixedCount = doir.core.types.runtimeVariadicFixedCount(*state.evaluation, ptrInfo.pointee);
		}
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) runtimeArgs;
	scope(exit) fp.dynarray.free(runtimeArgs);
	foreach (argIndex, ref bound; given) {
		ecrs.registry.EntityId valueEntity = ecrs.registry.invalidEntity;
		if (bound.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
			valueEntity = materializeRuntimeBound(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "WF-ToRuntime: an indirect call passes only runtime values, and this argument is a constant", "convert it with `std.comptime_to_runtime` first");
		} else {
			valueEntity = materializeOperand(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity) return Lowered.failed;
		}
		if (indirectVariadic && argIndex >= fixedCount) {
			valueEntity = promoteVariadicArgument(state, line, valueEntity, bound.type);
			if (valueEntity == ecrs.registry.invalidEntity) return Lowered.failed;
		}
		if (!fp.dynarray.pushBack(runtimeArgs, valueEntity)) return refuseLowering(*state.evaluation);
	}
	immutable resultType = resolvedLineType(state, line);
	immutable statement = emitCallStatement(state, line, targetEntity, resultType, fp.dynarray.slice(runtimeArgs));
	if (statement == ecrs.registry.invalidEntity || !propagateExtraSuccessors(state, line, statement)) return Lowered.failed;
	if (!fp.dynarray.pushBack(state.lowered.indirectCalls, statement))
		return refuseLowering(*state.evaluation);
	immutable done = finalizeCallTailOrBind(state, line, statement, resultType, yield);
	if (done != Lowered.done || yield.yielded || !hasTailFlag(*state.evaluation.store, line)) return done;
	if (const produced = findBinding(state, line)) {
		Binding[1] returned = [*produced];
		return lowerTerminator(state, line, true, returned[], depth, yield);
	}
	return lowerTerminator(state, line, true, null, depth, yield);
}

private bool isCoreAttributeStruct(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(store, typeEntity);
	return attrId !is null && attrId.value >= doir.core.components.types.CoreAttributeId.location
		&& attrId.value <= doir.core.components.types.CoreAttributeId.mangler;
}

private bool checkCopyNotMoveOnly(ref State state, ecrs.registry.EntityId line, ref const Binding operand) {
	if (operand.type == ecrs.registry.invalidEntity) return true;
	immutable flags = doir.core.types.flagsAt(*state.evaluation, operand.type, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.MoveOnly) == 0) return true;
	cast(void) doir.core.evaluation.report(*state.evaluation, line, diagnose.Kind.error,
		"V-Move: cannot copy a `std.types.move_only` value",
		"transfer ownership with `std.move` instead of `std.copy`");
	return false;
}

private ecrs.registry.EntityId loadedStackSlotEntity(ref State state, ecrs.registry.EntityId loweredValue) {
	auto store = state.evaluation.store;
	const loadCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, loweredValue);
	if (loadCall is null || doir.core.types.through(*store, loadCall.callee) != state.handles.pointersLoad)
		return ecrs.registry.invalidEntity;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, loweredValue);
	if (inputs is null || fp.dynarray.size(inputs.related) != 1) return ecrs.registry.invalidEntity;
	immutable slot = inputs.related[0];
	const slotCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, slot);
	if (slotCall is null || doir.core.types.through(*store, slotCall.callee) != state.handles.stackAllocate)
		return ecrs.registry.invalidEntity;
	return slot;
}

private Lowered lowerMove(ref State state, ecrs.registry.EntityId line, ref const Binding operand) {
	immutable resultType = resolvedLineType(state, line) != ecrs.registry.invalidEntity ? resolvedLineType(state, line) : operand.type;
	if (operand.kind == BindingKind.comptime)
		return pushBinding(state, Binding(line, ecrs.registry.invalidEntity, resultType, operand.value, BindingKind.comptime)) ? Lowered.done : Lowered.failed;
	if (state.handles.copy == ecrs.registry.invalidEntity) return Lowered.pending;
	ecrs.registry.EntityId[1] copyArgs = [operand.loweredEntity];
	immutable statement = emitCallStatement(state, line, state.handles.copy, resultType, copyArgs[]);
	if (statement == ecrs.registry.invalidEntity) return Lowered.failed;
	if (!fp.dynarray.pushBack(state.moveSites, MoveSite(statement, operand.loweredEntity, line, false)))
		return refuseLowering(*state.evaluation);
	immutable loadedSlot = loadedStackSlotEntity(state, operand.loweredEntity);
	if (loadedSlot != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(state.moveSites, MoveSite(statement, loadedSlot, line, true)))
		return refuseLowering(*state.evaluation);
	return pushBinding(state, Binding(line, statement, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private size_t findMovedIndex(const(ecrs.registry.EntityId)[] tracked, ecrs.registry.EntityId entity) {
	foreach (i, item; tracked)
		if (item == entity) return i;
	return tracked.length;
}

private bool isMoveTerminatorPath(const(char)[] path) {
	return path == "return" || path == "halt" || path == "unreachable" || path == "jump_to" || path == "jump_table";
}

private size_t findLabelBlock(const(ecrs.registry.EntityId)[] statements, const(size_t)[] blockStarts, ecrs.registry.EntityId labelEntity) {
	foreach (blockIdx, start; blockStarts)
		if (start < statements.length && statements[start] == labelEntity) return blockIdx;
	return blockStarts.length;
}

private void collectJumpSuccessors(ref State state, ecrs.registry.EntityId statement, const(ecrs.registry.EntityId)[] statements, const(size_t)[] blockStarts, ref fp.dynarray.DynamicArray!size_t outSuccs) {
	auto store = state.evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
	if (call is null) return;
	char[256] buffer;
	const path = doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*store, call.callee), buffer);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement);
	const arguments = inputs !is null ? fp.dynarray.slice(inputs.related) : null;
	if ((path == "jump_to" && arguments.length == 1) || (path == "jump_to_if" && arguments.length == 2)) {
		immutable labelIdx = path == "jump_to" ? 0 : 1;
		immutable targetBlock = findLabelBlock(statements, blockStarts, arguments[labelIdx]);
		if (targetBlock < blockStarts.length) cast(void) fp.dynarray.pushBack(outSuccs, targetBlock);
	} else if (path == "jump_table") {
		foreach (i; 1 .. arguments.length) {
			immutable targetBlock = findLabelBlock(statements, blockStarts, arguments[i]);
			if (targetBlock < blockStarts.length) cast(void) fp.dynarray.pushBack(outSuccs, targetBlock);
		}
	}
	if (const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement)) {
		foreach (rawTarget; fp.dynarray.slice(extra.related)) {
			immutable targetBlock = findLabelBlock(statements, blockStarts, rawTarget);
			if (targetBlock < blockStarts.length) cast(void) fp.dynarray.pushBack(outSuccs, targetBlock);
		}
	}
}

private bool buildMoveBasicBlocks(ref State state, const(ecrs.registry.EntityId)[] statements, ref fp.dynarray.DynamicArray!size_t blockStarts) {
	auto store = state.evaluation.store;
	if (statements.length == 0) return true;
	if (!fp.dynarray.pushBack(blockStarts, 0)) return false;
	bool nextStartsBlock = false;
	foreach (i, statement; statements) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
		char[256] buffer;
		const path = call !is null ? doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*store, call.callee), buffer) : null;
		if (i > 0 && (nextStartsBlock || path == "place_label")) {
			if (blockStarts[fp.dynarray.size(blockStarts) - 1] != i && !fp.dynarray.pushBack(blockStarts, i))
				return false;
		}
		nextStartsBlock = isMoveTerminatorPath(path) || path == "jump_to_if"
			|| ecrs.context.hasComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement);
	}
	return true;
}

private bool reportUseAfterMove(ref State state, ecrs.registry.EntityId useStatement, ecrs.registry.EntityId movedEntity) {
	ecrs.registry.EntityId useSource = state.lowered.source;
	if (const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*state.evaluation.store, useStatement))
		if (prov.source != ecrs.registry.invalidEntity) useSource = prov.source;
	ecrs.registry.EntityId moveSource = ecrs.registry.invalidEntity;
	foreach (ref site; fp.dynarray.slice(state.moveSites))
		if (site.movedEntity == movedEntity) { moveSource = site.sourceLine; break; }
	if (moveSource != ecrs.registry.invalidEntity) {
		const doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([moveSource], "value was moved here")];
		cast(void) doir.core.evaluation.report(*state.evaluation, useSource, diagnose.Kind.error, "V-Move: value was already moved by an earlier `std.move`", "use `std.copy` if the original binding is still needed on a reachable path", related[]);
	} else {
		cast(void) doir.core.evaluation.report(*state.evaluation, useSource, diagnose.Kind.error, "V-Move: value was already moved by an earlier `std.move`", "use `std.copy` if the original binding is still needed on a reachable path");
	}
	return false;
}

private bool transferMoveBlock(ref State state, const(ecrs.registry.EntityId)[] statements, size_t start, size_t stop, const(ecrs.registry.EntityId)[] tracked, ulong[] working, bool reportErrors) {
	auto store = state.evaluation.store;
	foreach (index; start .. stop) {
		immutable statement = statements[index];
		immutable defIdx = findMovedIndex(tracked, statement);
		if (defIdx < tracked.length)
			working[defIdx / 64] &= ~(1UL << (defIdx % 64));
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
		immutable isSlotStore = call !is null && doir.core.types.through(*store, call.callee) == state.handles.pointersStore;
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement)) {
			const operands = fp.dynarray.slice(inputs.related);
			foreach (argIdx, operand; operands) {
				if (isSlotStore && argIdx == 0) {
					immutable dstIdx = findMovedIndex(tracked, operand);
					if (dstIdx < tracked.length) working[dstIdx / 64] &= ~(1UL << (dstIdx % 64));
					continue;
				}
				immutable useIdx = findMovedIndex(tracked, operand);
				if (useIdx < tracked.length && (working[useIdx / 64] & (1UL << (useIdx % 64))) != 0)
					if (reportErrors) return reportUseAfterMove(state, statement, operand);
			}
		}
		foreach (ref site; fp.dynarray.slice(state.moveSites)) {
			if (site.statement != statement) continue;
			immutable movedIdx = findMovedIndex(tracked, site.movedEntity);
			if (movedIdx < tracked.length)
				working[movedIdx / 64] |= 1UL << (movedIdx % 64);
		}
	}
	return true;
}

private bool propagateMoveBlockOut(ref State state, size_t blockIdx, size_t blockCount, size_t stop, size_t words, const(ecrs.registry.EntityId)[] statements, const(size_t)[] blockStarts, ref fp.dynarray.DynamicArray!size_t succs, ulong[] inBits, const(ulong)[] outBits) {
	auto store = state.evaluation.store;
	cast(void) fp.dynarray.resize(succs, 0);
	immutable lastStmt = statements[stop - 1];
	collectJumpSuccessors(state, lastStmt, statements, blockStarts, succs);
	const lastCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, lastStmt);
	char[256] buffer;
	const lastPath = lastCall !is null ? doir.core.folding.stdPath(*state.evaluation, doir.core.types.through(*store, lastCall.callee), buffer) : null;
	if (!isMoveTerminatorPath(lastPath) && blockIdx + 1 < blockCount)
		cast(void) fp.dynarray.pushBack(succs, blockIdx + 1);
	bool changed = false;
	foreach (nextIdx; fp.dynarray.slice(succs)) {
		foreach (wordIndex; 0 .. words) {
			immutable merged = inBits[nextIdx * words + wordIndex] | outBits[blockIdx * words + wordIndex];
			if (merged != inBits[nextIdx * words + wordIndex]) {
				inBits[nextIdx * words + wordIndex] = merged;
				changed = true;
			}
		}
	}
	return changed;
}

private bool verifyLoweredMoves(ref State state) {
	auto store = state.evaluation.store;
	const rootBlock = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, state.lowered.root);
	if (rootBlock is null) return true;
	const statements = fp.dynarray.slice(rootBlock.related);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tracked;
	fp.dynarray.DynamicArray!size_t blockStarts, succs;
	fp.dynarray.DynamicArray!ulong inBits, outBits, scratch;
	scope(exit) {
		fp.dynarray.free(tracked);
		fp.dynarray.free(blockStarts);
		fp.dynarray.free(succs);
		fp.dynarray.free(inBits);
		fp.dynarray.free(outBits);
		fp.dynarray.free(scratch);
	}
	foreach (ref site; fp.dynarray.slice(state.moveSites))
		if (findMovedIndex(fp.dynarray.slice(tracked), site.movedEntity) == fp.dynarray.size(tracked))
			if (!fp.dynarray.pushBack(tracked, site.movedEntity)) return false;
	if (!buildMoveBasicBlocks(state, statements, blockStarts)) return false;
	immutable blockCount = fp.dynarray.size(blockStarts);
	immutable words = (fp.dynarray.size(tracked) + 63) / 64;
	if (blockCount == 0 || words == 0) return true;
	if (!fp.dynarray.resize(inBits, blockCount * words) || !fp.dynarray.resize(outBits, blockCount * words) || !fp.dynarray.resize(scratch, words)) return false;
	foreach (ref word; fp.dynarray.slice(inBits)) word = 0;
	foreach (ref word; fp.dynarray.slice(outBits)) word = 0;
	bool changed = true;
	while (changed) {
		changed = false;
		foreach (blockIdx; 0 .. blockCount) {
			immutable start = blockStarts[blockIdx];
			immutable stop = blockIdx + 1 < blockCount ? blockStarts[blockIdx + 1] : statements.length;
			foreach (wordIndex; 0 .. words) scratch[wordIndex] = inBits[blockIdx * words + wordIndex];
			cast(void) transferMoveBlock(state, statements, start, stop, fp.dynarray.slice(tracked), fp.dynarray.slice(scratch), false);
			bool outChanged = false;
			foreach (wordIndex; 0 .. words) {
				if (outBits[blockIdx * words + wordIndex] != scratch[wordIndex]) {
					outBits[blockIdx * words + wordIndex] = scratch[wordIndex];
					outChanged = true;
				}
			}
			if (!outChanged) continue;
			changed = true;
			if (propagateMoveBlockOut(state, blockIdx, blockCount, stop, words, statements, fp.dynarray.slice(blockStarts), succs, fp.dynarray.slice(inBits), fp.dynarray.slice(outBits)))
				changed = true;
		}
	}
	foreach (blockIdx; 0 .. blockCount) {
		immutable start = blockStarts[blockIdx];
		immutable stop = blockIdx + 1 < blockCount ? blockStarts[blockIdx + 1] : statements.length;
		foreach (wordIndex; 0 .. words) scratch[wordIndex] = inBits[blockIdx * words + wordIndex];
		if (!transferMoveBlock(state, statements, start, stop, fp.dynarray.slice(tracked), fp.dynarray.slice(scratch), true))
			return false;
	}
	return true;
}

private const(AggregateOrigin)* findAggregateOrigin(ref const State state, ecrs.registry.EntityId valueEntity) {
	if (valueEntity == ecrs.registry.invalidEntity) return null;
	const origins = fp.dynarray.slice(state.aggregateOrigins);
	for (size_t i = origins.length; i > 0; --i)
		if (origins[i - 1].valueEntity == valueEntity) return &origins[i - 1];
	return null;
}

private bool recordAggregateOrigin(ref State state, ecrs.registry.EntityId valueEntity, ecrs.registry.EntityId backingCell, ecrs.registry.EntityId aggType, bool hasFields, const(Binding)[] fieldBindings) {
	if (valueEntity == ecrs.registry.invalidEntity) return true;
	immutable offset = fp.dynarray.size(state.aggregateFieldBindings);
	if (hasFields) {
		foreach (ref fieldBinding; fieldBindings)
			if (!fp.dynarray.pushBack(state.aggregateFieldBindings, fieldBinding)) return false;
	}
	return fp.dynarray.pushBack(state.aggregateOrigins, AggregateOrigin(valueEntity, backingCell, aggType, hasFields, offset, hasFields ? fieldBindings.length : 0));
}

private ecrs.registry.EntityId ensureAggregateCell(ref State state, ecrs.registry.EntityId line, ref const Binding aggregateBinding, ecrs.registry.EntityId aggType) {
	if (const origin = findAggregateOrigin(state, aggregateBinding.loweredEntity))
		if (origin.backingCell != ecrs.registry.invalidEntity) return origin.backingCell;
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable aggVal = materializeOperand(state, line, aggregateBinding);
	if (aggVal == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId[2] storeArgs = [cell, aggVal];
	if (emitCallStatement(state, line, state.handles.pointersStore, aggType, storeArgs[]) == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	cast(void) recordAggregateOrigin(state, aggregateBinding.loweredEntity, cell, aggType, false, null);
	return cell;
}

private ecrs.registry.EntityId materializeValueForStore(ref State state, ecrs.registry.EntityId line, ref const Binding bound, string errorMessage) {
	if (bound.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
		immutable converted = materializeRuntimeBound(state, line, bound);
		if (converted != ecrs.registry.invalidEntity) return converted;
		cast(void) failLowering(*state.evaluation, line, errorMessage, "convert constants with `std.comptime_to_runtime` first");
		return ecrs.registry.invalidEntity;
	}
	return materializeOperand(state, line, bound);
}

private ecrs.registry.EntityId materializeIndexOperand(ref State state, ecrs.registry.EntityId line, ref const Binding indexBinding) {
	if (indexBinding.kind == BindingKind.comptime) {
		if (indexBinding.value.kind != doir.core.components.semantics.ComptimeKind.integer)
			return ecrs.registry.invalidEntity;
		return emitWordConstant(state, line, indexBinding.value.bits);
	}
	return indexBinding.loweredEntity;
}

private Lowered lowerFieldOf(ref State state, ecrs.registry.EntityId line, const(Binding)[] given) {
	auto store = state.evaluation.store;
	if (given.length != 2 || given[0].kind != BindingKind.runtime)
		return Lowered.pending;
	immutable aggType = doir.core.types.through(*store, given[0].type);
	if (aggType == ecrs.registry.invalidEntity
		|| doir.core.types.shapeOf(*store, aggType) != doir.core.types.Shape.aggregate
		|| isCoreAttributeStruct(*store, aggType))
		return Lowered.pending;
	immutable isUnion = (doir.core.types.flagsAt(*state.evaluation, aggType, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	if (!isUnion && given[1].kind == BindingKind.comptime && given[1].value.kind == doir.core.components.semantics.ComptimeKind.entity) {
		if (const origin = findAggregateOrigin(state, given[0].loweredEntity)) {
			if (origin.hasFields) {
				fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
				scope(exit) fp.dynarray.free(fields);
				immutable targetField = doir.core.types.demandThrough(*state.evaluation, given[1].value.entity);
				if (doir.core.types.fieldsOf(*state.evaluation, aggType, fields)) {
					foreach (fieldIndex, fieldEntity; fp.dynarray.slice(fields)) {
						if (fieldEntity == targetField && fieldIndex < origin.fieldCount) {
							Binding forwarded = state.aggregateFieldBindings[origin.fieldOffset + fieldIndex];
							forwarded.source = line;
							return pushBinding(state, forwarded) ? Lowered.done : Lowered.failed;
						}
					}
				}
			}
		}
	}
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity
		|| state.handles.pointersStore == ecrs.registry.invalidEntity
		|| state.handles.pointersLoadField == ecrs.registry.invalidEntity)
		return Lowered.pending;
	immutable cell = ensureAggregateCell(state, line, given[0], aggType);
	if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable fieldArg = materializeOperand(state, line, given[1]);
	if (fieldArg == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId fieldType = resolvedLineType(state, line);
	if (fieldType == ecrs.registry.invalidEntity
		&& given[1].kind == BindingKind.comptime
		&& given[1].value.kind == doir.core.components.semantics.ComptimeKind.entity)
		fieldType = resolvedLineType(state, given[1].value.entity);
	ecrs.registry.EntityId[2] loadArgs = [cell, fieldArg];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoadField, fieldType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	return pushBinding(state, Binding(line, loaded, fieldType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered tryLowerAggregateProjection(ref State state, ecrs.registry.EntityId line, const(char)[] path, const(char)[] builtinName, const(Binding)[] given) {
	if ((path == "extract_field" || (path.length == 0 && builtinName == "field_of")) && given.length == 2)
		return lowerFieldOf(state, line, given);
	if (path == "insert_field" && given.length == 3)
		return lowerInsertField(state, line, given);
	if (path == "extract_element" && given.length == 2)
		return lowerExtractElement(state, line, given);
	if (path == "insert_element" && given.length == 3)
		return lowerInsertElement(state, line, given);
	return Lowered.pending;
}

// bounded: 16, materializing nested `ComptimeAggregate` values into runtime stack slots
private ecrs.registry.EntityId materializeComptimeAggregate(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId aggType, ecrs.registry.EntityId aggHolder, size_t depth) {
	if (depth >= 16) return ecrs.registry.invalidEntity;
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersLoad == ecrs.registry.invalidEntity
		|| state.handles.pointersStoreField == ecrs.registry.invalidEntity || state.handles.comptimeToRuntime == ecrs.registry.invalidEntity)
		return ecrs.registry.invalidEntity;
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (storeComptimeAggregateIntoCell(state, line, cell, aggType, aggHolder, depth) != Lowered.done)
		return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, aggType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	cast(void) recordAggregateOrigin(state, loaded, cell, aggType, false, null);
	return loaded;
}

// bounded: 16, storing fields of a `ComptimeAggregate` into a runtime aggregate stack cell
private Lowered storeComptimeAggregateIntoCell(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId cell, ecrs.registry.EntityId aggType, ecrs.registry.EntityId aggHolder, size_t depth) {
	auto store = state.evaluation.store;
	const aggComp = ecrs.context.findComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, aggHolder);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (aggComp is null || !doir.core.types.fieldsOf(*state.evaluation, aggType, fields)) return Lowered.pending;
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) itemsCopy;
	scope(exit) fp.dynarray.free(itemsCopy);
	foreach (item; fp.dynarray.slice(aggComp.items))
		if (!fp.dynarray.pushBack(itemsCopy, item)) return refuseLowering(*state.evaluation);
	immutable itemCount = fp.dynarray.size(itemsCopy);
	foreach (fieldIndex, fieldEntity; fp.dynarray.slice(fields)) {
		if (fieldIndex >= itemCount) break;
		immutable item = itemsCopy[fieldIndex];
		if (item.kind == doir.core.components.semantics.ComptimeKind.none) continue;
		immutable fieldType = resolvedLineType(state, fieldEntity);
		ecrs.registry.EntityId runtimeVal = ecrs.registry.invalidEntity;
		if (item.kind == doir.core.components.semantics.ComptimeKind.entity
			&& ecrs.context.hasComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, item.entity)) {
			runtimeVal = materializeComptimeAggregate(state, line, fieldType, item.entity, depth + 1);
		} else {
			immutable holder = createComptimeHolder(state, line, fieldType, item);
			ecrs.registry.EntityId[1] convertArgs = [holder];
			runtimeVal = state.mode == LowerMode.runtime
				? emitCallStatement(state, line, state.handles.comptimeToRuntime, fieldType, convertArgs[])
				: holder;
		}
		immutable fieldHolder = createComptimeHolder(state, line, state.handles.entityType, doir.core.components.semantics.Comptime([fieldEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
		ecrs.registry.EntityId[3] storeArgs = [cell, fieldHolder, runtimeVal];
		if (runtimeVal == ecrs.registry.invalidEntity || fieldHolder == ecrs.registry.invalidEntity
			|| emitCallStatement(state, line, state.handles.pointersStoreField, fieldType, storeArgs[]) == ecrs.registry.invalidEntity)
			return Lowered.failed;
	}
	return Lowered.done;
}

private Lowered initInsertFieldCell(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId cell, ecrs.registry.EntityId aggType, ref const Binding sourceBinding) {
	if (sourceBinding.kind == BindingKind.runtime) {
		ecrs.registry.EntityId[2] initStore = [cell, sourceBinding.loweredEntity];
		return emitCallStatement(state, line, state.handles.pointersStore, aggType, initStore[]) != ecrs.registry.invalidEntity ? Lowered.done : Lowered.failed;
	}
	if (sourceBinding.value.kind != doir.core.components.semantics.ComptimeKind.entity) return Lowered.pending;
	return storeComptimeAggregateIntoCell(state, line, cell, aggType, sourceBinding.value.entity, 0);
}

private void propagateInsertFieldOrigin(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId loaded, ecrs.registry.EntityId cell, ecrs.registry.EntityId aggType, const(Binding)[] given, ecrs.registry.EntityId newVal, ecrs.registry.EntityId fieldType) {
	immutable isUnion = (doir.core.types.flagsAt(*state.evaluation, aggType, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	if (!isUnion && given[0].kind == BindingKind.runtime && given[1].kind == BindingKind.comptime && given[1].value.kind == doir.core.components.semantics.ComptimeKind.entity) {
		if (const origin = findAggregateOrigin(state, given[0].loweredEntity)) {
			if (origin.hasFields) {
				fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
				fp.dynarray.DynamicArray!Binding updated;
				scope(exit) { fp.dynarray.free(fields); fp.dynarray.free(updated); }
				immutable targetField = doir.core.types.demandThrough(*state.evaluation, given[1].value.entity);
				if (doir.core.types.fieldsOf(*state.evaluation, aggType, fields)) {
					foreach (i; 0 .. origin.fieldCount) {
						immutable nextB = (i < fp.dynarray.size(fields) && fields[i] == targetField)
							? Binding(line, newVal, fieldType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)
							: state.aggregateFieldBindings[origin.fieldOffset + i];
						cast(void) fp.dynarray.pushBack(updated, nextB);
					}
					cast(void) recordAggregateOrigin(state, loaded, cell, aggType, true, fp.dynarray.slice(updated));
					return;
				}
			}
		}
	}
	cast(void) recordAggregateOrigin(state, loaded, cell, aggType, false, null);
}

private Lowered lowerInsertField(ref State state, ecrs.registry.EntityId line, const(Binding)[] given) {
	auto store = state.evaluation.store;
	if (given.length != 3 || (given[0].kind == BindingKind.comptime && given[2].kind == BindingKind.comptime))
		return Lowered.pending;
	immutable aggType = doir.core.types.through(*store, given[0].type);
	if (aggType == ecrs.registry.invalidEntity || doir.core.types.shapeOf(*store, aggType) != doir.core.types.Shape.aggregate || isCoreAttributeStruct(*store, aggType))
		return Lowered.pending;
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersStore == ecrs.registry.invalidEntity
		|| state.handles.pointersStoreField == ecrs.registry.invalidEntity || state.handles.pointersLoad == ecrs.registry.invalidEntity)
		return Lowered.pending;
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable copied = initInsertFieldCell(state, line, cell, aggType, given[0]);
	if (copied != Lowered.done) return copied;
	immutable fieldArg = materializeOperand(state, line, given[1]);
	immutable newVal = materializeValueForStore(state, line, given[2], "WF-ToRuntime: `std.insert_field` requires a runtime replacement value");
	if (fieldArg == ecrs.registry.invalidEntity || newVal == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable fieldType = given[2].type;
	ecrs.registry.EntityId[3] replaceArgs = [cell, fieldArg, newVal];
	if (emitCallStatement(state, line, state.handles.pointersStoreField, fieldType, replaceArgs[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, aggType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	propagateInsertFieldOrigin(state, line, loaded, cell, aggType, given, newVal, fieldType);
	return pushBinding(state, Binding(line, loaded, aggType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered lowerExtractElement(ref State state, ecrs.registry.EntityId line, const(Binding)[] given) {
	auto store = state.evaluation.store;
	if (given.length != 2 || (given[0].kind == BindingKind.comptime && given[1].kind == BindingKind.comptime))
		return Lowered.pending;
	immutable containerType = doir.core.types.through(*store, given[0].type);
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, containerType);
	if (ptrInfo is null || (ptrInfo.kind != doir.core.components.types.PointerKind.array && ptrInfo.kind != doir.core.components.types.PointerKind.vector))
		return Lowered.pending;
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersStore == ecrs.registry.invalidEntity
		|| state.handles.pointersLoad == ecrs.registry.invalidEntity || state.handles.pointersElementPointer == ecrs.registry.invalidEntity
		|| state.handles.reinterpretBits == ecrs.registry.invalidEntity)
		return Lowered.pending;
	immutable elemType = doir.core.types.through(*store, ptrInfo.pointee);
	immutable cell = ensureAggregateCell(state, line, given[0], containerType);
	immutable idxEntity = materializeIndexOperand(state, line, given[1]);
	if (cell == ecrs.registry.invalidEntity || idxEntity == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable ptrBits = state.evaluation.targetPointerBits != 0 ? state.evaluation.targetPointerBits : size_t.sizeof * 8;
	immutable elemPtrType = doir.core.types.constructed(*state.evaluation, state.handles.stackAllocate, line, elemType, 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(ptrBits, ptrBits));
	ecrs.registry.EntityId[1] castArgs = [cell];
	immutable basePtr = emitCallStatement(state, line, state.handles.reinterpretBits, elemPtrType, castArgs[]);
	ecrs.registry.EntityId[2] elemPtrArgs = [basePtr, idxEntity];
	immutable slotPtr = emitCallStatement(state, line, state.handles.pointersElementPointer, elemPtrType, elemPtrArgs[]);
	ecrs.registry.EntityId[1] loadArgs = [slotPtr];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, elemType, loadArgs[]);
	if (basePtr == ecrs.registry.invalidEntity || slotPtr == ecrs.registry.invalidEntity || loaded == ecrs.registry.invalidEntity)
		return Lowered.failed;
	return pushBinding(state, Binding(line, loaded, elemType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered lowerInsertElement(ref State state, ecrs.registry.EntityId line, const(Binding)[] given) {
	auto store = state.evaluation.store;
	if (given.length != 3 || (given[0].kind == BindingKind.comptime && given[1].kind == BindingKind.comptime && given[2].kind == BindingKind.comptime))
		return Lowered.pending;
	immutable containerType = doir.core.types.through(*store, given[0].type);
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, containerType);
	if (ptrInfo is null || (ptrInfo.kind != doir.core.components.types.PointerKind.array && ptrInfo.kind != doir.core.components.types.PointerKind.vector))
		return Lowered.pending;
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersStore == ecrs.registry.invalidEntity
		|| state.handles.pointersLoad == ecrs.registry.invalidEntity || state.handles.pointersElementPointer == ecrs.registry.invalidEntity
		|| state.handles.reinterpretBits == ecrs.registry.invalidEntity)
		return Lowered.pending;
	immutable elemType = doir.core.types.through(*store, ptrInfo.pointee);
	immutable cell = emitStackCell(state, line, containerType);
	immutable aggVal = materializeOperand(state, line, given[0]);
	immutable idxEntity = materializeIndexOperand(state, line, given[1]);
	immutable newVal = materializeValueForStore(state, line, given[2], "WF-ToRuntime: `std.insert_element` requires a runtime replacement value");
	if (cell == ecrs.registry.invalidEntity || aggVal == ecrs.registry.invalidEntity || idxEntity == ecrs.registry.invalidEntity || newVal == ecrs.registry.invalidEntity)
		return Lowered.failed;
	ecrs.registry.EntityId[2] initStore = [cell, aggVal];
	if (emitCallStatement(state, line, state.handles.pointersStore, containerType, initStore[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	immutable ptrBits = state.evaluation.targetPointerBits != 0 ? state.evaluation.targetPointerBits : size_t.sizeof * 8;
	immutable elemPtrType = doir.core.types.constructed(*state.evaluation, state.handles.stackAllocate, line, elemType, 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(ptrBits, ptrBits));
	ecrs.registry.EntityId[1] castArgs = [cell];
	immutable basePtr = emitCallStatement(state, line, state.handles.reinterpretBits, elemPtrType, castArgs[]);
	ecrs.registry.EntityId[2] elemPtrArgs = [basePtr, idxEntity];
	immutable slotPtr = emitCallStatement(state, line, state.handles.pointersElementPointer, elemPtrType, elemPtrArgs[]);
	ecrs.registry.EntityId[2] elemStore = [slotPtr, newVal];
	if (basePtr == ecrs.registry.invalidEntity || slotPtr == ecrs.registry.invalidEntity
		|| emitCallStatement(state, line, state.handles.pointersStore, elemType, elemStore[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, containerType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	cast(void) recordAggregateOrigin(state, loaded, cell, containerType, false, null);
	return pushBinding(state, Binding(line, loaded, containerType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private Lowered lowerAggregateConstruct(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId aggType, const(Binding)[] given) {
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersLoad == ecrs.registry.invalidEntity || state.handles.pointersStoreField == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(*state.evaluation, line, "aggregate construction requires `std.stack.allocate`, `std.pointers.store_field`, and `std.pointers.load`");
		return Lowered.pending;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	fp.dynarray.DynamicArray!Binding fieldBindings;
	scope(exit) {
		fp.dynarray.free(fields);
		fp.dynarray.free(fieldBindings);
	}
	if (!doir.core.types.fieldsOf(*state.evaluation, aggType, fields)) return Lowered.failed;
	const fieldSlice = fp.dynarray.slice(fields);
	if (given.length > fieldSlice.length)
		return failLowering(*state.evaluation, line, "TF-Construct: too many field initializers for aggregate construction", "pass one value per field in declaration order");
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	foreach (i, ref bound; given) {
		immutable fieldEntity = fieldSlice[i];
		immutable fieldType = resolvedLineType(state, fieldEntity);
		immutable valueEntity = materializeValueForStore(state, line, bound, "WF-ToRuntime: aggregate construction requires runtime field values");
		if (valueEntity == ecrs.registry.invalidEntity) return Lowered.failed;
		immutable fieldHolder = createComptimeHolder(state, line, state.handles.entityType, doir.core.components.semantics.Comptime([fieldEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
		if (fieldHolder == ecrs.registry.invalidEntity) return Lowered.failed;
		ecrs.registry.EntityId[3] storeArgs = [cell, fieldHolder, valueEntity];
		if (emitCallStatement(state, line, state.handles.pointersStoreField, fieldType, storeArgs[]) == ecrs.registry.invalidEntity)
			return Lowered.failed;
		cast(void) fp.dynarray.pushBack(fieldBindings, Binding(line, valueEntity, fieldType, doir.core.components.semantics.Comptime.init, BindingKind.runtime));
	}
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, aggType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable isUnion = (doir.core.types.flagsAt(*state.evaluation, aggType, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	cast(void) recordAggregateOrigin(state, loaded, cell, aggType, !isUnion && fp.dynarray.size(fieldBindings) == fieldSlice.length, fp.dynarray.slice(fieldBindings));
	return pushBinding(state, Binding(line, loaded, aggType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private ecrs.registry.EntityId promoteVariadicArgument(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId valueEntity, ecrs.registry.EntityId fallbackType) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	immutable rawType = resolvedLineType(state, valueEntity);
	immutable argType = rawType != ecrs.registry.invalidEntity ? rawType : fallbackType;
	if (argType == ecrs.registry.invalidEntity || doir.core.types.shapeOf(*store, argType) != doir.core.types.Shape.base)
		return valueEntity;
	immutable layout = doir.core.types.layoutOf(*evaluation, argType, doir.core.positions.end);
	if (layout.isNull) return valueEntity;
	immutable flags = doir.core.types.flagsAt(*evaluation, argType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Float) != 0 && layout.get.size == 32) {
		if (state.handles.numbersFloatConvert == ecrs.registry.invalidEntity || state.handles.f64Type == ecrs.registry.invalidEntity)
			return valueEntity;
		ecrs.registry.EntityId[1] convArgs = [valueEntity];
		return emitCallStatement(state, line, state.handles.numbersFloatConvert, state.handles.f64Type, convArgs[]);
	}
	if ((flags & doir.core.components.ast.Flags.Float) == 0 && layout.get.size > 0 && layout.get.size < 32) {
		immutable targetInt = (flags & doir.core.components.ast.Flags.Signed) != 0 ? state.handles.i32Type : state.handles.u32Type;
		if (state.handles.numbersWiden == ecrs.registry.invalidEntity || targetInt == ecrs.registry.invalidEntity)
			return valueEntity;
		ecrs.registry.EntityId[1] widenArgs = [valueEntity];
		return emitCallStatement(state, line, state.handles.numbersWiden, targetInt, widenArgs[]);
	}
	return valueEntity;
}

private Lowered appendVariadicRuntimeArgs(ref State state, ecrs.registry.EntityId line, const(Binding)[] extra, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) runtimeArgs) {
	foreach (ref bound; extra) {
		if (fp.dynarray.size(runtimeArgs) >= doir.core.limits.maxPack)
			return failLowering(*state.evaluation, line, "IL-Pack: variadic call exceeds maximum argument count", "pass at most 256 arguments");
		ecrs.registry.EntityId valueEntity = ecrs.registry.invalidEntity;
		if (bound.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
			valueEntity = materializeRuntimeBound(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "WF-ToRuntime: a variadic call passes only runtime values, and this argument is a constant", "convert it with `std.comptime_to_runtime` first");
		} else {
			valueEntity = materializeOperand(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity) return Lowered.failed;
		}
		immutable promoted = promoteVariadicArgument(state, line, valueEntity, bound.type);
		if (promoted == ecrs.registry.invalidEntity) return Lowered.failed;
		if (!fp.dynarray.pushBack(runtimeArgs, promoted)) return refuseLowering(*state.evaluation);
	}
	return Lowered.done;
}

private Lowered emitDirectUserCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(Binding)[] given, ref Yield yield) {
	auto store = state.evaluation.store;
	immutable fnType = functionTypeOf(*state.evaluation, callee);
	ecrs.registry.EntityId[maxFormal] formalBuf;
	immutable formalCount = copyFunctionInputs(*store, fnType, formalBuf[]);
	if (formalCount == fp.pointer.notFound)
		return failLowering(*state.evaluation, line, "L-Lower: callee declares more parameters than core lowering binds", "declare at most thirty-two parameters");
	immutable packType = doir.core.resolution.builtinNamed(*state.evaluation, "pack");
	immutable isVariadic = formalCount > 0 && resolvedLineType(state, formalBuf[formalCount - 1]) == packType
		&& (!doir.core.evaluation.hasBody(*store, callee) || doir.core.types.isRuntimeVariadicFunctionType(*state.evaluation, fnType));
	const formal = formalBuf[0 .. isVariadic ? formalCount - 1 : formalCount];
	immutable deduced = doir.core.resolution.builtinNamed(*state.evaluation, "deduced_type");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) runtimeArgs;
	scope(exit) fp.dynarray.free(runtimeArgs);
	immutable keyStart = fp.dynarray.size(state.lowered.calleeKeys);
	size_t next = 0;
	foreach (parameter; formal) {
		immutable paramType = resolvedLineType(state, parameter);
		if (paramType == deduced) {
			ecrs.registry.EntityId solved = solveDeducedForCall(state, line, fnType, formal, parameter, given);
			if (!fp.dynarray.pushBack(state.lowered.calleeKeys, KeyEntry([parameter], doir.core.components.semantics.Comptime([solved], 0, doir.core.components.semantics.ComptimeKind.entity))))
				return refuseLowering(*state.evaluation);
			continue;
		}
		Binding bound;
		if (next < given.length) bound = given[next++];
		else {
			doir.core.types.demand(*state.evaluation, parameter);
			const defaultVal = doir.core.folding.valueOf(*state.evaluation, parameter);
			if (defaultVal.isNull) return failLowering(*state.evaluation, line, "L-Lower: call passes too few arguments", "pass one argument per parameter");
			immutable defaultType = paramType != ecrs.registry.invalidEntity ? paramType : defaultVal.get.entity;
			immutable fromDefault = !isComptimeParameterType(*state.evaluation, parameter, paramType);
			bound = Binding(parameter, ecrs.registry.invalidEntity, defaultType, defaultVal.get, BindingKind.comptime, fromDefault);
		}
		immutable mustSpecialize = state.mode == LowerMode.runtime ? isComptimeParameterType(*state.evaluation, parameter, paramType) : isNonScalarComptimeParam(*state.evaluation, paramType);
		if (mustSpecialize) {
			if (bound.kind != BindingKind.comptime)
				return failLowering(*state.evaluation, line, "C-Valid: a runtime value reaches a comptime parameter", "pass a comptime value to this parameter");
			if (!fp.dynarray.pushBack(state.lowered.calleeKeys, KeyEntry([parameter], bound.value)))
				return refuseLowering(*state.evaluation);
			continue;
		}
		if (bound.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
			immutable runtimeVal = materializeRuntimeBound(state, line, bound);
			if (runtimeVal == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "WF-ToRuntime: a call that is emitted passes only runtime values, and this argument is a constant", "convert it with `std.comptime_to_runtime` first");
			if (!fp.dynarray.pushBack(runtimeArgs, runtimeVal)) return refuseLowering(*state.evaluation);
			continue;
		}
		immutable operand = materializeOperand(state, line, bound);
		if (operand == ecrs.registry.invalidEntity) return Lowered.failed;
		if (!fp.dynarray.pushBack(runtimeArgs, operand)) return refuseLowering(*state.evaluation);
	}
	if (isVariadic && next < given.length) {
		immutable varStatus = appendVariadicRuntimeArgs(state, line, given[next .. $], runtimeArgs);
		if (varStatus != Lowered.done) return varStatus;
	}
	immutable resultType = resolvedLineType(state, line);
	immutable statement = emitCallStatement(state, line, callee, resultType, fp.dynarray.slice(runtimeArgs));
	if (statement == ecrs.registry.invalidEntity || !propagateExtraSuccessors(state, line, statement)) return Lowered.failed;
	immutable keyCount = fp.dynarray.size(state.lowered.calleeKeys) - keyStart;
	if (!fp.dynarray.pushBack(state.lowered.callees, CalleeReference([statement, callee], keyStart, keyCount)))
		return refuseLowering(*state.evaluation);
	return finalizeCallTailOrBind(state, line, statement, resultType, yield);
}

private ecrs.registry.EntityId solveDeducedForCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId fnType, const(ecrs.registry.EntityId)[] formal, ecrs.registry.EntityId deducedParam, const(Binding)[] given) {
	auto store = state.evaluation.store;
	immutable deduced = doir.core.resolution.builtinNamed(*state.evaluation, "deduced_type");
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	immutable matchesReturn = returned !is null && returned.type == deducedParam;
	ecrs.registry.EntityId solved = matchesReturn ? resolvedLineType(state, line) : ecrs.registry.invalidEntity;
	size_t explicitIndex = 0;
	foreach (typed; formal) {
		if (resolvedLineType(state, typed) == deduced) continue;
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
		if (written !is null && written.type == deducedParam && explicitIndex < given.length) {
			solved = bindingType(state, given[explicitIndex], typed);
			break;
		}
		++explicitIndex;
	}
	return solved;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.machine;
	static import doir.core.parse;
	static import doir.core.semantics;

	private enum testBuiltin = "type : type = {}\nblock : type = {}\nvoid : type = {}\ndeduced_type : type = {}\npack : type = {}\nalias : type = {}\nnamespace : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tbase_type_t : type = (s: pointer_sized, a: pointer_sized) -> type\n\tbase_type : base_type_t\n\tsigned_base_type : base_type_t\n\tfloat_base_type : base_type_t\n\tbfloat_base_type : base_type_t\n\textended_float_base_type : base_type_t\n\tcomptime_base_type : base_type_t\n"
		~ "\t%64 : pointer_sized = 64\n\tpointer_sized : type = base_type(%64, %64)\n"
		~ "\tentity : type = comptime_base_type(%64, %64)\n"
		~ "\tpointer : (T: type) -> type\n\talways_inline : (T: type) -> type\n\tnever_comptime : (T: type) -> type\n"
		~ "\tdisable_lowering_provenance : () -> void\n"
		~ "\tassembler : namespace = {\n\t\tregister : type = comptime_base_type(%64, %64)\n\t\tpin_register : (T: type, value: T, reg: register) -> register\n\t\tshare_register : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private enum testStd = "std : namespace = {\n"
		~ "\tu1 : alias = machine.u1\n\tu64 : alias = machine.u64\n\tpointer_sized : alias = machine.pointer_sized\n"
		~ "\tnothing : void = void()\n"
		~ "\tmeta : namespace = {\n\t\tentity : alias = compiler.entity\n\t}\n"
		~ "\treturn : (T: deduced type, v: T) -> T\n\tblock_result : (T: deduced type, v: T) -> T\n\trun_block : (b: block) -> _\n"
		~ "\tplace_label : () -> meta.entity\n\tjump_to : (l: meta.entity) -> void\n\tjump_to_if : (c: u1, l: meta.entity) -> void\n"
		~ "\tif : (T: deduced type, c: u1, t: block, e: block) -> T\n\twhile : (c: block, b: block) -> void\n"
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: deduced type, v: T) -> T\n"
		~ "\tcomptime_to_runtime_t : type = (T: deduced type, v: T) -> T\n\t_ : type = compiler.never_comptime(comptime_to_runtime_t)\n\tcomptime_to_runtime : comptime_to_runtime_t\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t}\n"
		~ "\tstack : namespace = {\n\t\tallocate : (T: type) -> _\n\t}\n"
		~ "\tpointers : namespace = {\n\t\tload : (T: deduced type, p: T) -> _\n\t\tstore : (T: deduced type, Tv: deduced type, p: T, v: Tv) -> Tv\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId program;
	}

	private void openFixture(ref Fixture fixture, const(char)[] source, const(char)[] extraStd = null) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.program = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, source).get.root;
		fp.string.String stdSource;
		scope(exit) fp.string.free(stdSource);
		if (extraStd.length != 0) {
			assert(fp.string.concatenate(stdSource, testStd[0 .. $ - 2]), "copies base std");
			assert(fp.string.concatenate(stdSource, extraStd), "appends extra std");
			assert(fp.string.concatenate(stdSource, "}\n"), "closes std namespace");
		}
		immutable stdRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, extraStd.length != 0 ? fp.string.slice(stdSource) : testStd).get.root;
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

@system unittest { // value-yielding scalar std.if lowers via std.copy + REG-Share with LoweredFrom provenance
	Fixture fixture;
	openFixture(fixture, "pick : (c: std.u1, a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\tthen_b : block = {\n\t\t_ : _ = std.block_result(a)\n\t}\n"
		~ "\telse_b : block = {\n\t\t_ : _ = std.block_result(b)\n\t}\n"
		~ "\tout : std.u64 = std.if(c, then_b, else_b)\n"
		~ "\t_ : _ = std.return(out)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable pick = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	LoweredFunction lowered;
	scope(exit) free(fixture.store, lowered);
	assert(lowerFunction(fixture.evaluation, pick, null, lowered) == Lowered.done, "pick lowers cleanly");
	assert(lowered.provenanceRecorded, "provenance recorded by default");
	assert(fp.dynarray.size(lowered.parameters) == 3, "three runtime parameters lowered");

	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related);
	size_t copies = 0, shares = 0, labels = 0, returns = 0;
	bool sawThenRole = false, sawJoinRole = false;
	foreach (statement; statements) {
		char[256] buffer;
		char[128] builtinBuf;
		immutable callee = ecrs.context.getComponent!(doir.core.components.ast.Call)(fixture.store, statement).callee;
		const path = doir.core.folding.stdPath(fixture.evaluation, callee, buffer);
		if (path == "copy") ++copies;
		if (doir.core.profile.builtinPath(fixture.evaluation, callee, builtinBuf) == "assembler.share_register") ++shares;
		if (path == "place_label") ++labels;
		if (path == "return") ++returns;
		const provenance = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(fixture.store, statement);
		assert(provenance !is null, "every lowered statement carries LoweredFrom");
		if (provenance.role == doir.core.components.lowering.RegionRole.ifThen) sawThenRole = true;
		if (provenance.role == doir.core.components.lowering.RegionRole.ifJoin) sawJoinRole = true;
	}
	assert(copies == 2, "both branches copy into join register");
	assert(shares == 1, "then-branch shares register with else-branch via REG-Share");
	assert(labels == 2, "then and join labels emitted");
	assert(returns == 1, "single flat return emitted");
	assert(sawThenRole, "then label carries ifThen region role");
	assert(sawJoinRole, "join label carries ifJoin region role");
}

@system unittest { // compiler.disable_lowering_provenance() omits LoweredFrom components cleanly
	Fixture fixture;
	openFixture(fixture, "_ : void = compiler.disable_lowering_provenance()\n"
		~ "add_one : (x: std.u64) -> std.u64 = {\n"
		~ "\tone : std.u64 = 1\n\tone_rt : std.u64 = std.comptime_to_runtime(one)\n"
		~ "\tsum : std.u64 = std.integer.add(x, one_rt)\n"
		~ "\t_ : _ = std.return(sum)\n}\n");
	scope(exit) closeFixture(fixture);

	assert(fixture.evaluation.disableLoweringProvenance, "bootstrap builtin toggled disableLoweringProvenance");
	immutable addOne = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];
	LoweredFunction lowered;
	scope(exit) free(fixture.store, lowered);
	assert(lowerFunction(fixture.evaluation, addOne, null, lowered) == Lowered.done, "add_one lowers cleanly without provenance");
	assert(!lowered.provenanceRecorded, "provenanceRecorded is false");
	assert(ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(fixture.store, lowered.root) is null, "root has no LoweredFrom");
	foreach (statement; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related))
		assert(ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(fixture.store, statement) is null, "no statement carries LoweredFrom");
}

@system unittest { // while loops record loopHeader/loopBackEdge/loopExit roles and direct callees are tracked
	Fixture fixture;
	openFixture(fixture, "u64_ptr : type = compiler.pointer(std.u64)\n"
		~ "helper : (v: std.u64) -> std.u64 = {\n\t_ : _ = std.return(v)\n}\n"
		~ "loop_it : (n: std.u64) -> std.u64 = {\n"
		~ "\tcell : u64_ptr = std.stack.allocate(std.u64)\n\t_ : std.u64 = std.pointers.store(cell, n)\n"
		~ "\tcond : block = {\n\t\tc : std.u64 = std.pointers.load(cell)\n\t\tg : std.u1 = std.integer.is_less(c, n)\n\t\t_ : _ = std.block_result(g)\n\t}\n"
		~ "\tbody : block = {\n\t\tc : std.u64 = std.pointers.load(cell)\n\t\tx : std.u64 = helper(c)\n\t\t_ : std.u64 = std.pointers.store(cell, x)\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
		~ "\t_ : void = std.while(cond, body)\n\tr : std.u64 = std.pointers.load(cell)\n\t_ : _ = std.return(r)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable helper = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[1];
	immutable loopIt = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[2];
	LoweredFunction lowered;
	scope(exit) free(fixture.store, lowered);
	assert(lowerFunction(fixture.evaluation, loopIt, null, lowered) == Lowered.done, "loop_it lowers cleanly");
	assert(fp.dynarray.size(lowered.callees) == 1, "one direct callee recorded");
	assert(lowered.callees[0].routine == helper, "callee points to helper");
	bool sawHeader = false, sawBackEdge = false, sawExit = false;
	foreach (statement; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related)) {
		const provenance = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(fixture.store, statement);
		assert(provenance !is null, "loop statement has provenance");
		if (provenance.role == doir.core.components.lowering.RegionRole.loopHeader) sawHeader = true;
		if (provenance.role == doir.core.components.lowering.RegionRole.loopBackEdge) sawBackEdge = true;
		if (provenance.role == doir.core.components.lowering.RegionRole.loopExit) sawExit = true;
	}
	assert(sawHeader, "loop header role recorded");
	assert(sawBackEdge, "loop back-edge role recorded");
	assert(sawExit, "loop exit role recorded");

	// Allocation refusal cleans up all partial detached entities cleanly.
	LoweredFunction refused;
	auto previous = fp.testing.limitAllocations(2);
	immutable outcome = lowerFunction(fixture.evaluation, loopIt, null, refused);
	fp.testing.restoreAllocator(previous);
	assert(outcome == Lowered.failed, "refused lowering reports failure");
	assert(fixture.evaluation.refused, "evaluation.refused is set");
	assert(refused.root == ecrs.registry.invalidEntity, "partial detached entities were cleaned up");
	fixture.evaluation.refused = false;
}

@system unittest { // explicit share_register aliases its first operand and pin_register lowers as a directive returning the register
	Fixture fixture;
	openFixture(fixture, "pinned : (a: std.u64, b: std.u64) -> std.u64 = {\n"
		~ "\treg : compiler.assembler.register = 3\n"
		~ "\tgot : compiler.assembler.register = compiler.assembler.pin_register(std.u64, a, reg)\n"
		~ "\tshared : std.u64 = compiler.assembler.share_register(a, b)\n"
		~ "\t_ : compiler.assembler.register = compiler.assembler.pin_register(std.u64, shared, got)\n"
		~ "\t_ : _ = std.return(shared)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable pinned = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	LoweredFunction lowered;
	scope(exit) free(fixture.store, lowered);
	assert(lowerFunction(fixture.evaluation, pinned, null, lowered) == Lowered.done, "pinned lowers cleanly");
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related);
	size_t pins = 0, shares = 0;
	ecrs.registry.EntityId returnedArg = ecrs.registry.invalidEntity;
	foreach (statement; statements) {
		char[256] pathBuf;
		char[128] builtinBuf;
		immutable callee = ecrs.context.getComponent!(doir.core.components.ast.Call)(fixture.store, statement).callee;
		const builtin = doir.core.profile.builtinPath(fixture.evaluation, callee, builtinBuf);
		if (builtin == "assembler.pin_register") ++pins;
		if (builtin == "assembler.share_register") ++shares;
		if (doir.core.folding.stdPath(fixture.evaluation, callee, pathBuf) == "return")
			returnedArg = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, statement).related[0];
	}
	assert(pins == 2, "both pin_register directives lowered");
	assert(shares == 1, "explicit share_register directive lowered");
	assert(returnedArg == lowered.parameters[0], "share_register result aliases first operand entity");
	static assert(ecrs.registry.hasRemapEntities!KeyEntry, "KeyEntry implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!CalleeReference, "CalleeReference implements remapEntities");
	static assert(ecrs.registry.hasRemapEntities!LoweredFunction, "LoweredFunction implements remapEntities");
}

@system unittest { // CFG-Edge: ExtraSuccessor labels propagate onto lowered statements with remapped detached label entities
	Fixture fixture;
	openFixture(fixture, "unwind_demo : (x: std.u64) -> std.u64 = {\n"
		~ "\tone : std.u64 = 1\n\tone_rt : std.u64 = std.comptime_to_runtime(one)\n"
		~ "\tsum : std.u64 = std.integer.add(x, one_rt)\n"
		~ "\tlanding : std.meta.entity = std.place_label()\n"
		~ "\t_ : _ = std.return(sum)\n}\n");
	scope(exit) closeFixture(fixture);

	immutable fnEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related[0];
	const bodyStmts = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fnEntity).related);
	immutable sumStmt = bodyStmts[2];
	immutable landingStmt = bodyStmts[3];
	auto extra = ecrs.context.ensureComponent!(doir.core.components.lowering.ExtraSuccessor)(fixture.store, sumStmt);
	assert(extra !is null, "creates ExtraSuccessor component");
	assert(fp.dynarray.pushBack(extra.related, landingStmt), "attaches ExtraSuccessor landing label");

	LoweredFunction lowered;
	scope(exit) free(fixture.store, lowered);
	assert(lowerFunction(fixture.evaluation, fnEntity, null, lowered) == Lowered.done, "lowers function with ExtraSuccessor");
	const statements = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, lowered.root).related);
	ecrs.registry.EntityId loweredLabel = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId loweredTarget = ecrs.registry.invalidEntity;
	foreach (statement; statements) {
		char[256] pathBuf;
		immutable callee = ecrs.context.getComponent!(doir.core.components.ast.Call)(fixture.store, statement).callee;
		if (doir.core.folding.stdPath(fixture.evaluation, callee, pathBuf) == "place_label")
			loweredLabel = statement;
		if (const propagated = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(fixture.store, statement)) {
			assert(fp.dynarray.size(propagated.related) == 1, "one ExtraSuccessor propagated");
			loweredTarget = propagated.related[0];
		}
	}
	assert(loweredLabel != ecrs.registry.invalidEntity, "lowered landing label exists");
	assert(loweredTarget == loweredLabel, "ExtraSuccessor target remapped to detached lowered label");
}

@system unittest { // runtime F-Default materializes comptime_to_runtime and per-parameter comptime stage specializes only the comptime parameter
	Fixture fixture;
	openFixture(fixture,
		"add_default : (x: std.u64, y: std.u64 = 7) -> std.u64 = {\n"
		~ "\tsum : std.u64 = std.integer.add(x, y)\n\t_ : _ = std.return(sum)\n}\n"
		~ "scale_ct : (n: comptime std.u64, x: std.u64) -> std.u64 = {\n"
		~ "\tn_rt : std.u64 = std.comptime_to_runtime(n)\n"
		~ "\tout : std.u64 = std.integer.add(x, n_rt)\n\t_ : _ = std.return(out)\n}\n"
		~ "caller : (v: std.u64) -> std.u64 = {\n"
		~ "\ta : std.u64 = add_default(v)\n"
		~ "\tk : std.u64 = 3\n"
		~ "\tb : std.u64 = scale_ct(k, a)\n"
		~ "\t_ : _ = std.return(b)\n}\n");
	scope(exit) closeFixture(fixture);

	const progEntries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.program).related);
	immutable scaleCt = progEntries[1];
	immutable caller = progEntries[2];
	LoweredFunction loweredCaller;
	scope(exit) free(fixture.store, loweredCaller);
	assert(lowerFunction(fixture.evaluation, caller, null, loweredCaller) == Lowered.done, "caller with runtime F-Default and comptime parameter lowers cleanly");
	assert(fp.dynarray.size(loweredCaller.callees) == 2, "caller emits both add_default and scale_ct calls");
	assert(loweredCaller.callees[1].routine == scaleCt, "second call targets scale_ct");
	assert(loweredCaller.callees[1].keyCount == 1, "scale_ct call records one specialization key for n");
	const keySlice = fp.dynarray.slice(loweredCaller.calleeKeys)[loweredCaller.callees[1].keyStart .. loweredCaller.callees[1].keyStart + loweredCaller.callees[1].keyCount];
	assert(keySlice[0].value.bits == 3, "specialization key binds n = 3");

	LoweredFunction loweredScale;
	scope(exit) free(fixture.store, loweredScale);
	assert(lowerFunction(fixture.evaluation, scaleCt, keySlice, loweredScale) == Lowered.done, "scale_ct lowers with specialized comptime parameter n");
	assert(fp.dynarray.size(loweredScale.parameters) == 1, "scale_ct keeps only runtime parameter x");
}

@system unittest { // recursive never_comptime helper inside std lowers as a direct call in comptime mode without infinite self-inlining
	Fixture fixture;
	openFixture(fixture, "ok : std.u64 = 1\n",
		"\trec_t : type = (n: u64) -> u64\n"
		~ "\t_ : type = compiler.never_comptime(rec_t)\n"
		~ "\trec : rec_t = {\n"
		~ "\t\tzero : u64 = 0\n"
		~ "\t\tone : u64 = 1\n"
		~ "\t\tmore : u1 = integer.is_less(zero, n)\n"
		~ "\t\tdone_b : block = { _ : _ = block_result(zero) ; }\n"
		~ "\t\tstep_b : block = {\n"
		~ "\t\t\tprev : u64 = integer.add(n, one)\n"
		~ "\t\t\tsub : u64 = rec(prev)\n"
		~ "\t\t\t_ : _ = block_result(sub)\n"
		~ "\t\t}\n"
		~ "\t\tout : u64 = if(more, step_b, done_b)\n"
		~ "\t\t_ : _ = return(out)\n"
		~ "\t}\n");
	scope(exit) closeFixture(fixture);

	immutable stdLevel = fp.dynarray.slice(fixture.evaluation.levels)[1];
	const stdTop = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, stdLevel).related);
	const stdEntries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, stdTop[0]).related);
	immutable recFn = stdEntries[$ - 1];
	LoweredFunction loweredRec;
	scope(exit) free(fixture.store, loweredRec);
	assert(lowerFunction(fixture.evaluation, recFn, null, loweredRec, ecrs.registry.invalidEntity, null, LowerMode.comptime) == Lowered.done, "recursive std emitter helper lowers without infinite inlining");
	assert(fp.dynarray.size(loweredRec.callees) == 1, "recursive call lowers as one direct call");
	assert(loweredRec.callees[0].routine == recFn, "direct call targets rec itself");
}
