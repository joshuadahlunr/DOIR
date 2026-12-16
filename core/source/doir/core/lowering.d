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
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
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
enum size_t maxFormal = 32;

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
	if (fp.string.startsWith(path, "integer.") || fp.string.startsWith(path, "float.") || fp.string.startsWith(path, "would_overflow.") || fp.string.startsWith(path, "vector.") || fp.string.startsWith(path, "atomics."))
		return true;
	if (fp.string.startsWith(path, "pointers.") || fp.string.startsWith(path, "stack."))
		return path != "pointers.read_only";
	if (fp.string.startsWith(path, "variadic."))
		return path != "variadic.available";
	static immutable string[23] exact = [
		"return", "block_result", "run_block", "if", "while", "for",
		"place_label", "jump_to", "jump_to_if", "jump_table", "halt",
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
	Yield yield;
	immutable result = lowerBlockEntity(state, routine, 0, RegionMode.functionBody, yield);
	if (result != Lowered.done) return abortLowering(evaluation, lowered, result);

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
	foreach (i; 0 .. entryCount) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, program).related[i];
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, entry)) continue;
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
	if (fp.string.startsWith(path, "os.") || path == "diagnostics.assert" || path == "halt")
		return doir.core.components.lowering.EffectKind.osEffect;
	if (path == "pointers.load_volatile" || path == "pointers.store_volatile")
		return doir.core.components.lowering.EffectKind.volatileIo;
	if (fp.string.startsWith(path, "atomics."))
		return doir.core.components.lowering.EffectKind.atomic;
	if (path == "pointers.store" || path == "pointers.store_field" || path == "stack.store" || path == "stack.push" || path == "stack.pop")
		return doir.core.components.lowering.EffectKind.memoryWrite;
	if (path == "pointers.load" || path == "pointers.load_field" || path == "stack.load")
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
	ecrs.registry.EntityId numbersFloatConvert = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId numbersWiden = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId returnOp = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId u1Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId i32Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId u32Type = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId f64Type = ecrs.registry.invalidEntity;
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
	fp.dynarray.DynamicArray!ExternLevelCache externLevels;
	size_t dynamicDepth;
	size_t inlineDepth;
	InlineReturnTarget* inlineTarget = null;
	LowerMode mode = LowerMode.runtime;
	bool recordProvenance = true;
}

private void freeState(ref State state) {
	fp.dynarray.free(state.bindings);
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
	handles.bitwiseNot = findStd(evaluation, "bitwise_not");
	handles.copy = findStd(evaluation, "copy");
	handles.comptimeToRuntime = findStd(evaluation, "comptime_to_runtime");
	handles.shareRegister = findCompiler(evaluation, "assembler", "share_register");
	handles.stackAllocate = findStd(evaluation, "stack", "allocate");
	handles.pointersLoad = findStd(evaluation, "pointers", "load");
	handles.pointersStore = findStd(evaluation, "pointers", "store");
	handles.pointersLoadField = findStd(evaluation, "pointers", "load_field");
	handles.pointersStoreField = findStd(evaluation, "pointers", "store_field");
	handles.numbersFloatConvert = findStd(evaluation, "numbers", "float_convert");
	handles.numbersWiden = findStd(evaluation, "numbers", "widen");
	handles.returnOp = findStd(evaluation, "return");
	if (handles.returnOp == ecrs.registry.invalidEntity)
		handles.returnOp = findCompiler(evaluation, "return");
	handles.u1Type = findMachineBaseType(evaluation, targetHost, "u1");
	handles.i32Type = findMachineBaseType(evaluation, targetHost, "i32");
	handles.u32Type = findMachineBaseType(evaluation, targetHost, "u32");
	handles.f64Type = findMachineBaseType(evaluation, targetHost, "f64");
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

private bool propagateExtraSuccessors(ref State state, ecrs.registry.EntityId source, ecrs.registry.EntityId statement) {
	auto store = state.evaluation.store;
	const existing = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, source);
	if (existing is null || fp.dynarray.size(existing.related) == 0) return true;
	doir.core.components.lowering.ExtraSuccessor copied;
	bool ownsCopied = true;
	scope(exit) if (ownsCopied) copied.finalize();
	foreach (rawTarget; fp.dynarray.slice(existing.related)) {
		ecrs.registry.EntityId mapped = doir.core.types.through(*store, rawTarget);
		if (const bound = findBinding(state, rawTarget)) {
			if (bound.loweredEntity != ecrs.registry.invalidEntity) mapped = bound.loweredEntity;
			else if (bound.kind == BindingKind.comptime && bound.value.kind == doir.core.components.semantics.ComptimeKind.entity) mapped = bound.value.entity;
		} else if (const boundThrough = findBinding(state, mapped)) {
			if (boundThrough.loweredEntity != ecrs.registry.invalidEntity) mapped = boundThrough.loweredEntity;
			else if (boundThrough.kind == BindingKind.comptime && boundThrough.value.kind == doir.core.components.semantics.ComptimeKind.entity) mapped = boundThrough.value.entity;
		}
		if (!fp.dynarray.pushBack(copied.related, mapped)) {
			state.evaluation.refused = true;
			return false;
		}
	}
	if (!ecrs.context.setComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, statement, copied)) {
		state.evaluation.refused = true;
		return false;
	}
	ownsCopied = false;
	if (!doir.core.evaluation.wrote!(doir.core.components.lowering.ExtraSuccessor)(*state.evaluation, statement)) {
		state.evaluation.refused = true;
		return false;
	}
	return true;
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

private bool isComptimeParameterType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameterType) {
	if (parameterType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, parameterType) == doir.core.types.Shape.function_) return true;
	return (doir.core.types.flagsAt(evaluation, parameterType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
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
			|| (state.mode == LowerMode.runtime ? isComptimeParameterType(*state.evaluation, paramType) : isNonScalarComptimeParam(*state.evaluation, paramType));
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
		if (!pushBinding(state, Binding(entry, label, state.handles.labelType, doir.core.components.semantics.Comptime([label], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.label)))
			return false;
	}
	return true;
}


// --- helpers: lowering walk --------------------------------------------------

// bounded: `maxDepth`, checked on every nested entry
private Lowered lowerBlockEntity(ref State state, ecrs.registry.EntityId blockEntity, size_t depth, RegionMode mode, ref Yield yield) {
	if (depth >= maxDepth) {
		doir.core.evaluation.pending(*state.evaluation, state.lowered.source, "lowering nested blocks deeper than maxDepth");
		return Lowered.pending;
	}
	auto store = state.evaluation.store;
	if (!doir.core.evaluation.read(*state.evaluation, state.reads, blockEntity)) return Lowered.failed;
	if (state.mode == LowerMode.runtime && state.evaluation.demand.runBlockPasses !is null && ecrs.context.hasComponent!(doir.core.components.types.BlockPasses)(*store, blockEntity)) {
		if (!state.evaluation.demand.runBlockPasses(state.evaluation.demand.blockPassesContext, *state.evaluation, blockEntity))
			return Lowered.failed;
	}
	if (!precreateLabels(state, blockEntity)) return Lowered.failed;
	immutable entryCount = fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related);
	foreach (i; 0 .. entryCount) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, blockEntity).related[i];
		if (!doir.core.evaluation.read(*state.evaluation, state.reads, entry)) return Lowered.failed;
		doir.core.types.demand(*state.evaluation, entry);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			if (!pushBinding(state, Binding(entry, ecrs.registry.invalidEntity, resolvedLineType(state, entry), doir.core.components.semantics.Comptime([entry], 0, doir.core.components.semantics.ComptimeKind.entity), BindingKind.comptime)))
				return Lowered.failed;
			continue;
		}
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, entry)) {
				if (state.evaluation.pendingAt != ecrs.registry.invalidEntity) return Lowered.pending;
				return Lowered.failed;
			}
			const found = lookUpValueOrOperand(state, entry);
			if (!found.isNull) {
				Binding bound = found.get;
				bound.source = entry;
				if (!pushBinding(state, bound)) return Lowered.failed;
			}
			continue;
		}
		immutable loweredLine = lowerLine(state, entry, depth, mode, yield);
		if (loweredLine != Lowered.done || yield.yielded) return loweredLine;
	}
	return Lowered.done;
}

// bounded: `maxDepth`, through `lowerBlockEntries`
private Lowered lowerLine(ref State state, ecrs.registry.EntityId line, size_t depth, RegionMode mode, ref Yield yield) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	ecrs.registry.EntityId callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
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
		return emitIndirectCall(state, line, indirectTarget, given, yield);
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
private Lowered dispatchLoweredCall(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(char)[] builtinName, const(Binding)[] given, bool hasRuntime, size_t depth, RegionMode mode, ref Yield yield) {
	if (path == "place_label") return placePrecreatedLabel(state, line);
	immutable isReturnOp = path == "return" || (path.length == 0 && builtinName == "return");
	immutable isBlockResultOp = path == "block_result" || (path.length == 0 && builtinName == "block_result");
	if (isReturnOp || isBlockResultOp) return lowerTerminator(state, line, isReturnOp, given, yield);
	if (path == "run_block" && given.length == 1) return spliceBlock(state, line, given[0], depth, RegionMode.directSplice, yield);
	if (path == "if" && given.length == 3) return lowerIf(state, line, given[0 .. 3], depth, yield);
	if (path == "while" && given.length == 2) return lowerWhile(state, line, given[0 .. 2], depth);
	if (path == "for" && given.length == 4) return lowerFor(state, line, given[0 .. 4], depth);
	if (path == "comptime_to_runtime" && given.length == 1) return lowerToRuntime(state, line, callee, given[0]);
	if (path.length == 0 && builtinName == "field_of" && given.length == 2) {
		immutable fieldResult = lowerFieldOf(state, line, given);
		if (fieldResult != Lowered.pending) return fieldResult;
	}
	immutable outcome = lowerCallOrFold(state, line, callee, path, given, hasRuntime, depth, mode, yield);
	if (outcome != Lowered.done || yield.yielded || !hasTailFlag(*state.evaluation.store, line)) return outcome;
	if (const produced = findBinding(state, line)) {
		Binding[1] returned = [*produced];
		return lowerTerminator(state, line, true, returned[], yield);
	}
	return lowerTerminator(state, line, true, null, yield);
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

private Lowered lowerTerminator(ref State state, ecrs.registry.EntityId line, bool isReturn, const(Binding)[] given, ref Yield yield) {
	yield.yielded = true;
	yield.returned = isReturn;
	if (given.length == 1) yield.value = given[0];
	if (!isReturn) return Lowered.done;
	if (state.inlineDepth > 0) return lowerInlineReturn(state, line, given, yield);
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
	immutable emitted = emitCallStatement(state, line, state.handles.returnOp, state.handles.voidType, operands[0 .. count]);
	return emitted == ecrs.registry.invalidEntity ? Lowered.failed : Lowered.done;
}

private Lowered lowerInlineReturn(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, ref Yield yield) {
	if (state.inlineTarget is null || state.dynamicDepth == 0) return Lowered.done;
	auto target = state.inlineTarget;
	immutable hasValue = given.length == 1 && !(given[0].kind == BindingKind.comptime && given[0].value.kind == doir.core.components.semantics.ComptimeKind.none);
	if (hasValue && target.resultType != ecrs.registry.invalidEntity && target.resultType != state.handles.voidType) {
		immutable copied = emitJoinAssign(state, line, given[0], target.resultType, target.joinEntity, target.joinCell);
		if (copied != Lowered.done) return copied;
	}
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
	immutable holder = createComptimeHolder(state, line, resultType, operand.value);
	if (holder == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[1] operands = [holder];
	immutable statement = emitCallStatement(state, line, callee, resultType, operands[]);
	if (statement == ecrs.registry.invalidEntity) return Lowered.failed;
	return pushBinding(state, Binding(line, statement, resultType, doir.core.components.semantics.Comptime.init, BindingKind.runtime)) ? Lowered.done : Lowered.failed;
}

private bool isEffectfulHook(const(char)[] path) {
	return fp.string.startsWith(path, "meta.ir.")
		|| fp.string.startsWith(path, "meta.builder.")
		|| fp.string.startsWith(path, "meta.attributes.")
		|| path == "diagnostics.assert"
		|| path == "diagnostics.info" || path == "diagnostics.warning" || path == "diagnostics.error"
		|| path == "attributes.mark" || path == "attributes.set" || path == "meta.types.set_attribute_id"
		|| path == "meta.types.always_comptime" || path == "meta.types.never_comptime"
		|| path == "meta.types.union" || path == "meta.types.packed"
		|| path == "meta.functions.always_inline" || path == "meta.functions.never_inline"
		|| path == "meta.functions.always_inline_recursively" || path == "meta.functions.mark_terminator"
		|| path == "meta.functions.runtime_variadic" || path == "functions.runtime_variadic"
		|| path == "functions.mark_terminator" || path == "pointers.read_only";
}

private bool isPerExecutionPrimitive(const(char)[] path, LowerMode mode) {
	if (fp.string.startsWith(path, "stack.") || fp.string.startsWith(path, "os.")) return true;
	if (fp.string.startsWith(path, "variadic.") && path != "variadic.available") return true;
	if (mode == LowerMode.comptime && (fp.string.startsWith(path, "meta.ir.") || fp.string.startsWith(path, "meta.builder.") || fp.string.startsWith(path, "attributes.") || fp.string.startsWith(path, "meta.attributes.") || fp.string.startsWith(path, "diagnostics.") || fp.string.startsWith(path, "meta.source_location."))) return true;
	return mode == LowerMode.runtime && fp.string.startsWith(path, "pointers.") && path != "pointers.read_only" && path != "pointers.null";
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
		|| builtin == "assembler.callee_saved_at" || builtin == "assembler.stack_offset";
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
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, entry);
		if (call is null) continue;
		immutable called = doir.core.types.through(*evaluation.store, call.callee);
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
		fp.dynarray.free(fresh.entries);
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
private ExternResolution resolveExternDefinition(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee) {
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
		if (matches == 1)
			return verifyExternMatch(*evaluation, line, callee, found, levels[index]);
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
	if (path == "integer.max" || path == "integer.min") return "wide_int_binary";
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
	immutable bound = resolveExternDefinition(state, line, callee);
	final switch (bound.status) {
		case ExternLookup.failed: return Lowered.failed;
		case ExternLookup.bound:
			if (bound.isEmitter) return emitFlatPrimitive(state, line, callee, path, given);
			if (shouldInlineCallee(state, bound.definition, given))
				return inlineUserCall(state, line, bound.definition, given, depth, mode);
			return emitDirectUserCall(state, line, bound.definition, given, yield);
		case ExternLookup.notFound: break;
	}
	// Backends need not define `std.stack.allocate_aligned` separately when they provide `std.stack.allocate`.
	if (path == "stack.allocate_aligned" && findTargetStd(*evaluation, state.targetHost, "stack.allocate") != ecrs.registry.invalidEntity)
		return emitFlatPrimitive(state, line, callee, path, given);
	if (isVariadicRuntimeOp(path)) {
		if (findMachineVaList(*evaluation, state.targetHost) == ecrs.registry.invalidEntity)
			return failLowering(*evaluation, line, "T-Optional: the active target backend does not provide `machine.va_list` for `std.variadic.*`", "query `std.variadic.available()` first or build for a target that defines `machine.va_list`");
		return emitFlatPrimitive(state, line, callee, path, given);
	}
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
	immutable inlineBody = state.mode == LowerMode.runtime && (flags & doir.core.components.ast.Flags.Inline) != 0
		&& (flags & doir.core.components.ast.Flags.AlwaysComptime) == 0 && doir.core.evaluation.hasBody(*store, callee)
		&& !isIntrinsicPrimitive(path);
	if (!hasRuntime && !deferHook && !neverComptime && !inlineBody && !isHostExternal && !isComptimeOrderedUserCall(state, line, callee, path, flags) && !isPerExecutionPrimitive(path, state.mode)) {
		immutable folded = foldCallLine(state, line, given, false);
		if (folded != Lowered.pending) return folded;
	}
	if (state.mode == LowerMode.runtime && state.targetHost != ecrs.registry.invalidEntity)
		return lowerTargetCall(state, line, callee, path, given, depth, mode, yield);
	if (isIntrinsicPrimitive(path)) return emitFlatPrimitive(state, line, callee, path, given);
	if (fp.string.startsWith(path, "os.")) return emitFlatCall(state, line, callee, given);
	if (path.length != 0 && doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null)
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
		case doir.core.folding.Folding.pending: return Lowered.pending;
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
	immutable typeHolder = createComptimeHolder(state, line, doir.core.resolution.builtinNamed(*state.evaluation, "type"), doir.core.components.semantics.Comptime([resultType], 0, doir.core.components.semantics.ComptimeKind.entity));
	if (typeHolder == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[2] copyArgs = [typeHolder, operandEntity];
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

// bounded: `maxDepth`, through `lowerLoopBody`
private Lowered lowerWhile(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth) {
	immutable resultType = resolvedLineType(state, line);
	if (resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType) {
		doir.core.evaluation.pending(*state.evaluation, line, "value-yielding `std.while` loops wait for Phase 10");
		return Lowered.pending;
	}
	return lowerLoopCore(state, line, ecrs.registry.invalidEntity, given[0], ecrs.registry.invalidEntity, given[1], depth);
}

// bounded: `maxDepth`, through `lowerLoopCore`
private Lowered lowerFor(ref State state, ecrs.registry.EntityId line, const(Binding)[] given, size_t depth) {
	immutable resultType = resolvedLineType(state, line);
	if (resultType != ecrs.registry.invalidEntity && resultType != state.handles.voidType) {
		doir.core.evaluation.pending(*state.evaluation, line, "value-yielding `std.for` loops wait for Phase 10");
		return Lowered.pending;
	}
	Yield initYield;
	immutable initialized = spliceBlock(state, line, given[0], depth, RegionMode.directSplice, initYield);
	if (initialized != Lowered.done) return initialized;
	return lowerLoopCore(state, line, ecrs.registry.invalidEntity, given[1], given[2].value.entity, given[3], depth);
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
		if (given.length != 2 || given[1].kind != BindingKind.comptime || given[1].value.kind != doir.core.components.semantics.ComptimeKind.entity)
			return failLowering(*evaluation, line, "F-Pack: `std.variadic.arg` requires a comptime type as its second argument", "pass the runtime value type to read, such as `std.numbers.i32`");
		immutable argType = doir.core.types.demandThrough(*evaluation, given[1].value.entity);
		immutable shape = doir.core.types.shapeOf(*evaluation.store, argType);
		immutable alwaysCt = (doir.core.types.flagsAt(*evaluation, argType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
		if (shape == doir.core.types.Shape.none || shape == doir.core.types.Shape.function_ || argType == state.handles.voidType || alwaysCt)
			return failLowering(*evaluation, line, "F-Pack: `std.variadic.arg` requires a concrete runtime value type", "pass a scalar, pointer, vector, or aggregate type");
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

private Lowered emitFlatPrimitive(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given) {
	if (path == "jump_table") return emitJumpTableStatement(state, line, callee, given);
	if (path == "stack.allocate_aligned") {
		if (given.length < 2 || given[1].kind != BindingKind.comptime || given[1].value.kind != doir.core.components.semantics.ComptimeKind.integer)
			return failLowering(*state.evaluation, line, "MEM-Stack: `std.stack.allocate_aligned` requires a comptime integer alignment in bytes", "pass a power-of-two byte alignment such as 16, 32, or 64");
		immutable reqAlign = given[1].value.bits;
		if (reqAlign == 0 || (reqAlign & (reqAlign - 1)) != 0 || reqAlign > uint.max)
			return failLowering(*state.evaluation, line, "MEM-Stack: stack allocation alignment must be a positive power of two", "pass a power-of-two byte alignment such as 16, 32, or 64");
	}
	if (isVariadicRuntimeOp(path)) {
		immutable checked = validateVariadicPrimitive(state, line, path, given);
		if (checked != Lowered.done) return checked;
	}
	immutable allowComptime = state.mode == LowerMode.comptime || path == "stack.allocate" || path == "stack.allocate_aligned" || path == "stack.allocate_array" || path == "copy" || path == "pointers.load_field" || path == "pointers.store_field" || path == "types.field_pointer" || path == "pointers.null";
	fp.dynarray.DynamicArray!Binding materialized;
	scope(exit) fp.dynarray.free(materialized);
	foreach (argIndex, ref bound; given) {
		Binding entry = bound;
		immutable keepComptime = allowComptime || (path == "variadic.arg" && argIndex == 1);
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

private bool shouldInlineCallee(ref State state, ecrs.registry.EntityId callee, const(Binding)[] given) {
	auto evaluation = state.evaluation;
	auto store = evaluation.store;
	immutable fnType = functionTypeOf(*evaluation, callee);
	if (fnType == ecrs.registry.invalidEntity) return true;
	immutable flags = doir.core.types.flagsAt(*evaluation, fnType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.RuntimeVariadic) != 0) return false;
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
	char[256] buffer;
	const stdName = doir.core.folding.stdPath(*evaluation, callee, buffer);
	if (stdName.length != 0 && !fp.string.startsWith(stdName, "emulated.") && !fp.string.startsWith(stdName, "os.")
		&& !fp.string.startsWith(stdName, "passes.") && !fp.string.startsWith(stdName, "optimize."))
		return true;
	if ((flags & doir.core.components.ast.Flags.Inline) != 0) return true;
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
	Yield inner;
	immutable lowered = lowerBlockEntity(state, callee, depth + 1, mode, inner);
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
			const defaultVal = doir.core.folding.valueOf(*state.evaluation, parameter);
			if (defaultVal.isNull) return failLowering(*state.evaluation, line, "L-Lower: call passes too few arguments", "pass one argument per parameter without a default");
			if (!pushBinding(state, Binding(parameter, ecrs.registry.invalidEntity, defaultVal.get.entity, defaultVal.get, BindingKind.comptime))) return Lowered.failed;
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

private Lowered emitIndirectCall(ref State state, ecrs.registry.EntityId line, ref const Binding target, const(Binding)[] given, ref Yield yield) {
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
		return lowerTerminator(state, line, true, returned[], yield);
	}
	return lowerTerminator(state, line, true, null, yield);
}

private bool isCoreAttributeStruct(ref const ecrs.context.Context store, ecrs.registry.EntityId typeEntity) {
	const attrId = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(store, typeEntity);
	return attrId !is null && attrId.value >= doir.core.components.types.CoreAttributeId.location
		&& attrId.value <= doir.core.components.types.CoreAttributeId.unwindLsda;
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
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity
		|| state.handles.pointersStore == ecrs.registry.invalidEntity
		|| state.handles.pointersLoadField == ecrs.registry.invalidEntity)
		return Lowered.pending;
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	immutable aggVal = materializeOperand(state, line, given[0]);
	if (aggVal == ecrs.registry.invalidEntity) return Lowered.failed;
	ecrs.registry.EntityId[2] storeArgs = [cell, aggVal];
	if (emitCallStatement(state, line, state.handles.pointersStore, aggType, storeArgs[]) == ecrs.registry.invalidEntity)
		return Lowered.failed;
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

private Lowered lowerAggregateConstruct(ref State state, ecrs.registry.EntityId line, ecrs.registry.EntityId aggType, const(Binding)[] given) {
	if (state.handles.stackAllocate == ecrs.registry.invalidEntity || state.handles.pointersLoad == ecrs.registry.invalidEntity || state.handles.pointersStoreField == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(*state.evaluation, line, "aggregate construction requires `std.stack.allocate`, `std.pointers.store_field`, and `std.pointers.load`");
		return Lowered.pending;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*state.evaluation, aggType, fields)) return Lowered.failed;
	const fieldSlice = fp.dynarray.slice(fields);
	if (given.length > fieldSlice.length)
		return failLowering(*state.evaluation, line, "TF-Construct: too many field initializers for aggregate construction", "pass one value per field in declaration order");
	immutable cell = emitStackCell(state, line, aggType);
	if (cell == ecrs.registry.invalidEntity) return Lowered.failed;
	foreach (i, ref bound; given) {
		immutable fieldEntity = fieldSlice[i];
		immutable fieldType = resolvedLineType(state, fieldEntity);
		ecrs.registry.EntityId valueEntity = ecrs.registry.invalidEntity;
		if (bound.kind == BindingKind.comptime && state.mode == LowerMode.runtime) {
			valueEntity = materializeRuntimeBound(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity)
				return failLowering(*state.evaluation, line, "WF-ToRuntime: aggregate construction requires runtime field values", "convert constants with `std.comptime_to_runtime` first");
		} else {
			valueEntity = materializeOperand(state, line, bound);
			if (valueEntity == ecrs.registry.invalidEntity) return Lowered.failed;
		}
		immutable fieldHolder = createComptimeHolder(state, line, state.handles.entityType, doir.core.components.semantics.Comptime([fieldEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
		if (fieldHolder == ecrs.registry.invalidEntity) return Lowered.failed;
		ecrs.registry.EntityId[3] storeArgs = [cell, fieldHolder, valueEntity];
		if (emitCallStatement(state, line, state.handles.pointersStoreField, fieldType, storeArgs[]) == ecrs.registry.invalidEntity)
			return Lowered.failed;
	}
	ecrs.registry.EntityId[1] loadArgs = [cell];
	immutable loaded = emitCallStatement(state, line, state.handles.pointersLoad, aggType, loadArgs[]);
	if (loaded == ecrs.registry.invalidEntity) return Lowered.failed;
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
			const defaultVal = doir.core.folding.valueOf(*state.evaluation, parameter);
			if (defaultVal.isNull) return failLowering(*state.evaluation, line, "L-Lower: call passes too few arguments", "pass one argument per parameter");
			bound = Binding(parameter, ecrs.registry.invalidEntity, defaultVal.get.entity, defaultVal.get, BindingKind.comptime);
		}
		immutable mustSpecialize = state.mode == LowerMode.runtime ? isComptimeParameterType(*state.evaluation, paramType) : isNonScalarComptimeParam(*state.evaluation, paramType);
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
		~ "\tlogical_not : (a: u1) -> u1\n\tcopy : (T: type, v: T) -> T\n"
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
