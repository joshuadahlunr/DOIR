/// Speculative compile-time validity probe (`C-Compiles`): powers `std.compiles(probe)` and `compiler.compiles(probe)`.
/// Evaluates a `block` in the caller's lexical scope and active specialization under a full rollback sandbox, returning `compiles` (1) if the block is well-formed, `fails` (0) if any semantic, typing, primitive-domain, or comptime error occurs, or `perSpecialization` when the probe depends on an unbound generic type parameter of an enclosing function.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// ProbeContext context;
/// assert(probeBlock(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, context) == ProbeResult.fails);
/// ---
module doir.core.compiles;

static import doir.core.bootstrap;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.limits;
static import doir.core.logs;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.semantics;
static import doir.core.std.memory;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.typing;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import doir.core.parse;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Outcome of speculatively probing a `block` for `std.compiles` / `compiler.compiles` (`C-Compiles`).
enum ProbeResult : ubyte {
	compiles, /// The probe block compiled cleanly; `compiles` evaluates to `1`.
	fails, /// The probe block failed semantic, typing, primitive-domain, or comptime validation; `compiles` evaluates to `0`.
	perSpecialization, /// The probe depends on an unbound generic parameter of an enclosing function; defer until specialization.
	refused, /// Host allocation refusal (`evaluation.refused` is set).
}

/// Callback looking up an enclosing comptime value for `entity` during a `compiles` probe; returns empty `Nullable` if runtime or unbound.
alias ComptimeLookupHook = std.typecons.Nullable!(doir.core.components.semantics.Comptime) function(void* context, ecrs.registry.EntityId entity) @nogc nothrow;

/// Optional enclosing specialization bindings forwarded to `probeBlock` (`C-Compiles`).
struct ProbeContext {
	void* context = null; /// Borrowed caller context passed to lookup callbacks.
	doir.core.evaluation.TypeHook resolveType = null; /// Resolves a formal type parameter to its concrete bound type; returns input unchanged if unbound.
	ComptimeLookupHook lookupComptime = null; /// Looks up an enclosing comptime value for an entity, or null.
	doir.core.evaluation.TypeHook lookupRuntimeType = null; /// Looks up an enclosing runtime binding's concrete type, or null.
	ecrs.registry.EntityId targetHost = ecrs.registry.invalidEntity; /// Active target host root when invoked from lowering, or `invalidEntity`.
	bool inRuntimeVariadic = false; /// True when the enclosing function carries `Flags.RuntimeVariadic`.
}


// --- public entry point ------------------------------------------------------

// bounded: `evaluation.chainLimit`, checked on entry
/// Speculatively checks whether `block` compiles cleanly in the current scope and specialization (`C-Compiles`).
/// All diagnostics, store mutations, effect-log entries, created entities, evaluation states, layouts, and comptime memory writes produced during the probe are rolled back before returning.
///
/// Params:
///   evaluation = Active evaluation state.
///   site = Call entity of `std.compiles` or `compiler.compiles`.
///   block = Candidate `block` entity to probe.
///   probeContext = Enclosing specialization bindings and target context.
///   depth = Current probe / inlining nesting depth.
///
/// Returns: `ProbeResult.compiles`, `ProbeResult.fails`, `ProbeResult.perSpecialization`, or `ProbeResult.refused`.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// ProbeContext context;
/// assert(probeBlock(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, context) == ProbeResult.fails);
/// ---
ProbeResult probeBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId block, ProbeContext probeContext, size_t depth = 0) {
	if (evaluation.store is null || block == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (depth > evaluation.chainLimit) return ProbeResult.fails;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, block)) return ProbeResult.fails;

	SandboxState sandbox;
	if (!enterSandbox(sandbox, evaluation, block))
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
	scope(exit) leaveSandbox(sandbox);

	ProbeFrame frame;
	scope(exit) fp.dynarray.free(frame.bound);
	fp.dynarray.DynamicArray!ActiveBody activeBodies;
	scope(exit) fp.dynarray.free(activeBodies);
	ProbeRunner runner = ProbeRunner(&evaluation, &sandbox, &probeContext, &frame, &activeBodies, site, block, depth);
	installProbeHooks(sandbox, runner);

	doir.core.components.semantics.Comptime ignoredYield;
	immutable outcome = walkProbeBlock(runner, block, depth, ignoredYield);
	if (evaluation.refused) return ProbeResult.refused;
	if (outcome != ProbeResult.compiles) return outcome;
	if (fp.dynarray.size(evaluation.diagnostics) > sandbox.savedDiagnostics) return ProbeResult.fails;
	if (!sandbox.savedPoisoned && evaluation.poisoned) return ProbeResult.fails;
	return ProbeResult.compiles;
}


// --- sandbox state and rollback ----------------------------------------------

private struct SavedOuterEntity {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime comptime;
	doir.core.components.ast.Alias aliasValue;
	doir.core.components.ast.TypeOf typeOf;
	doir.core.components.ast.Call call;
	doir.core.components.ast.TypeDefinition typeDef;
	bool hadComptime = false;
	bool hadAlias = false;
	bool hadTypeOf = false;
	bool hadCall = false;
	bool hadTypeDef = false;
	bool hadFuncInputs = false;
}

/// Rollback snapshot capturing every store, evaluation, diagnostic, and comptime-memory mutation made inside a sandboxed run (`C-Compiles`, `evaluateScratch`).
/// Enter with `enterSandbox` and pair unconditionally with `scope(exit) leaveSandbox(sandbox)`.
struct SandboxState {
	doir.core.evaluation.Evaluation* evaluation = null; /// Active evaluation state; borrowed.
	ecrs.registry.EntityId probeRoot = ecrs.registry.invalidEntity; /// Subtree root isolated by this sandbox.
	ecrs.registry.EntityId sandboxOwner = ecrs.registry.invalidEntity; /// Synthetic log-owner entity removed on rollback.
	doir.core.evaluation.WriteLog sandboxWrites; /// Component writes recorded while the sandbox is active; owned.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) createdEntities; /// Entities created inside the sandbox and deleted on rollback; owned.
	fp.dynarray.DynamicArray!SavedOuterEntity savedOuter; /// Pre-sandbox snapshots of outer entities touched by `probeBlock`; owned.
	fp.dynarray.DynamicArray!(doir.core.evaluation.State) savedStates; /// Saved dense evaluation state table; owned.
	doir.core.evaluation.QueryStateFrame* savedQueryStates = null; /// Saved active query state frame pointer; borrowed.
	doir.core.evaluation.QueryStateFrame sandboxQueryStates; /// Isolated query state frame when nested inside a query; owned.
	fp.dynarray.DynamicArray!(doir.core.evaluation.CachedLayout) savedLayouts; /// Saved aggregate layout cache; owned.
	doir.core.std.memory.ComptimeMemory sandboxMemory; /// Isolated comptime memory heap freed on rollback; owned.
	doir.core.evaluation.WriteLog* savedWrites = null; /// Saved outer write log pointer; borrowed.
	ecrs.registry.EntityId savedLogOwner = ecrs.registry.invalidEntity; /// Saved outer log-owner entity.
	doir.core.evaluation.DemandHooks savedDemand; /// Saved outer demand hooks.
	doir.core.evaluation.TypeHook savedTypeHook = null; /// Saved outer type resolution hook.
	void* savedTypeContext = null; /// Saved outer type hook context; borrowed.
	doir.core.evaluation.TypeHook savedBindingTypeHook = null; /// Saved outer binding-type hook.
	void* savedBindingTypeContext = null; /// Saved outer binding-type hook context; borrowed.
	doir.core.std.memory.ComptimeMemory* savedActiveMemory = null; /// Saved outer active comptime memory pointer; borrowed.
	size_t savedDiagnostics = 0; /// Diagnostic count on sandbox entry.
	size_t savedFiles = 0; /// Registered file count on sandbox entry.
	size_t savedImports = 0; /// Registered import count on sandbox entry.
	size_t savedLocalTypeMemos = 0; /// Local type memo count on sandbox entry.
	size_t savedNamedAttributeIds = 0; /// Named attribute id count on sandbox entry.
	ulong savedNextAttributeId = 0; /// Next user attribute id on sandbox entry.
	ulong savedSteps = 0; /// Evaluation step counter on sandbox entry.
	size_t savedFreshUniques = 0; /// Unique type discriminator counter on sandbox entry.
	size_t savedStoreMutations = 0; /// Store mutation counter on sandbox entry.
	uint savedTargetSensitivity = 0; /// Target sensitivity mask on sandbox entry.
	ecrs.registry.EntityId savedSensitivitySite = ecrs.registry.invalidEntity; /// First target-sensitive site on sandbox entry.
	ecrs.registry.EntityId savedPendingAt = ecrs.registry.invalidEntity; /// Pending declaration entity on sandbox entry.
	string savedPendingReason = null; /// Pending reason string on sandbox entry.
	uint savedNameIndexEpoch = 0; /// Name-index invalidation epoch on sandbox entry.
	bool savedCheckTerminators = false; /// Terminator checking flag on sandbox entry.
	bool savedRequireEntryTerminator = false; /// Entry terminator requirement on sandbox entry.
	bool savedPoisoned = false; /// Poisoned flag on sandbox entry.
	bool savedDisableLoweringProvenance = false; /// Lowering provenance disable flag on sandbox entry.
	ecrs.registry.EntityId savedRewriteRoot = ecrs.registry.invalidEntity; /// Active rewrite root on sandbox entry.
}

private struct ProbeBound {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime value;
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	bool hasValue = false;
}

private struct ProbeFrame {
	fp.dynarray.DynamicArray!ProbeBound bound;
	ProbeFrame* parent = null;
}

private struct ActiveBody {
	ecrs.registry.EntityId callee = ecrs.registry.invalidEntity;
	size_t signatureHash = 0;
}

private struct ProbeRunner {
	doir.core.evaluation.Evaluation* evaluation = null;
	SandboxState* sandbox = null;
	ProbeContext* outerContext = null;
	ProbeFrame* frame = null;
	fp.dynarray.DynamicArray!ActiveBody* activeBodies = null;
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId probeRoot = ecrs.registry.invalidEntity;
	size_t baseDepth = 0;
}

/// Enters a full-rollback evaluation sandbox rooted at `probeRoot` (`C-Compiles`).
/// Pair every successful call with `scope(exit) leaveSandbox(sandbox)` to roll back all store writes, created entities, diagnostics, evaluation states, layouts, and comptime memory.
///
/// Params:
///   sandbox = Sandbox state to initialize.
///   evaluation = Active evaluation state.
///   probeRoot = Subtree root evaluated inside this sandbox.
///
/// Returns: True on success, or false on allocation refusal (`evaluation.refused` is set).
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = ecrs.context.addEntity(store);
/// SandboxState sandbox;
/// assert(enterSandbox(sandbox, evaluation, root));
/// leaveSandbox(sandbox);
/// assert(evaluation.writes is null);
/// ---
bool enterSandbox(ref SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId probeRoot) {
	auto store = evaluation.store;
	sandbox.evaluation = &evaluation;
	sandbox.probeRoot = probeRoot;
	sandbox.sandboxOwner = ecrs.context.addEntity(*store);
	if (sandbox.sandboxOwner == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return false;
	}
	sandbox.savedQueryStates = evaluation.activeQueryStates;
	immutable copiedStates = evaluation.activeQueryStates !is null
		? doir.core.evaluation.copyQueryStates(sandbox.sandboxQueryStates, *evaluation.activeQueryStates)
		: copyStates(sandbox.savedStates, fp.dynarray.slice(evaluation.states));
	if (!copiedStates || !copyLayouts(sandbox.savedLayouts, fp.dynarray.slice(evaluation.layouts))) {
		ecrs.context.removeEntity(*store, sandbox.sandboxOwner);
		doir.core.evaluation.free(sandbox.sandboxQueryStates);
		fp.dynarray.free(sandbox.savedStates);
		fp.dynarray.free(sandbox.savedLayouts);
		evaluation.refused = true;
		return false;
	}
	saveEvaluationFields(sandbox, evaluation);
	if (sandbox.savedQueryStates !is null)
		evaluation.activeQueryStates = &sandbox.sandboxQueryStates;
	evaluation.writes = &sandbox.sandboxWrites;
	evaluation.logOwner = sandbox.sandboxOwner;
	evaluation.activeComptimeMemory = &sandbox.sandboxMemory;
	evaluation.checkTerminators = false;
	evaluation.requireEntryTerminator = false;
	evaluation.rewriteRoot = sandbox.probeRoot;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	evaluation.demand = doir.core.evaluation.DemandHooks(
		&sandbox,
		&sandboxEnsureEvaluated,
		&sandboxCreateEntity,
		&sandboxRecordRead,
		null,
		null,
		null,
		null,
		null,
		&sandboxIndexBlock,
		null,
		null,
	);
	return true;
}

private void saveEvaluationFields(ref SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation) {
	sandbox.savedWrites = evaluation.writes;
	sandbox.savedLogOwner = evaluation.logOwner;
	sandbox.savedDemand = evaluation.demand;
	sandbox.savedTypeHook = evaluation.typeHook;
	sandbox.savedTypeContext = evaluation.typeContext;
	sandbox.savedBindingTypeHook = evaluation.bindingTypeHook;
	sandbox.savedBindingTypeContext = evaluation.bindingTypeContext;
	sandbox.savedActiveMemory = evaluation.activeComptimeMemory;
	sandbox.savedDiagnostics = fp.dynarray.size(evaluation.diagnostics);
	sandbox.savedFiles = fp.dynarray.size(evaluation.files);
	sandbox.savedImports = fp.dynarray.size(evaluation.imports);
	sandbox.savedLocalTypeMemos = fp.dynarray.size(evaluation.localTypeMemos);
	sandbox.savedNamedAttributeIds = fp.dynarray.size(evaluation.namedAttributeIds);
	sandbox.savedNextAttributeId = evaluation.nextAttributeId;
	sandbox.savedSteps = evaluation.steps;
	sandbox.savedFreshUniques = evaluation.freshUniques;
	sandbox.savedStoreMutations = evaluation.storeMutations;
	sandbox.savedTargetSensitivity = evaluation.targetSensitivity;
	sandbox.savedSensitivitySite = evaluation.sensitivitySite;
	sandbox.savedPendingAt = evaluation.pendingAt;
	sandbox.savedPendingReason = evaluation.pendingReason;
	sandbox.savedNameIndexEpoch = evaluation.nameIndexEpoch;
	sandbox.savedCheckTerminators = evaluation.checkTerminators;
	sandbox.savedRequireEntryTerminator = evaluation.requireEntryTerminator;
	sandbox.savedPoisoned = evaluation.poisoned;
	sandbox.savedDisableLoweringProvenance = evaluation.disableLoweringProvenance;
	sandbox.savedRewriteRoot = evaluation.rewriteRoot;
}

private void installProbeHooks(ref SandboxState sandbox, ref ProbeRunner runner) {
	auto evaluation = sandbox.evaluation;
	evaluation.typeHook = &probeTypeHook;
	evaluation.typeContext = &runner;
	evaluation.bindingTypeHook = &probeBindingTypeHook;
	evaluation.bindingTypeContext = &runner;
}

/// Rolls back every store write, created entity, diagnostic, evaluation state, layout, and comptime allocation performed since `enterSandbox` and releases `sandbox`.
///
/// Params:
///   sandbox = Active sandbox entered with `enterSandbox`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = ecrs.context.addEntity(store);
/// SandboxState sandbox;
/// assert(enterSandbox(sandbox, evaluation, root));
/// leaveSandbox(sandbox);
/// assert(evaluation.writes is null);
/// ---
void leaveSandbox(ref SandboxState sandbox) {
	auto evaluation = sandbox.evaluation;
	auto store = evaluation.store;

	rollbackSandboxWrites(*store, sandbox);
	restoreOuterEntities(*store, sandbox);
	foreach (entity; fp.dynarray.slice(sandbox.createdEntities))
		if (entity != ecrs.registry.invalidEntity) ecrs.context.removeEntity(*store, entity);
	if (sandbox.sandboxOwner != ecrs.registry.invalidEntity)
		ecrs.context.removeEntity(*store, sandbox.sandboxOwner);

	auto diagnostics = fp.dynarray.slice(evaluation.diagnostics);
	if (diagnostics.length > sandbox.savedDiagnostics) {
		foreach (ref diagnostic; diagnostics[sandbox.savedDiagnostics .. $])
			doir.core.diagnostics.free(diagnostic);
		cast(void) fp.dynarray.removeLast(evaluation.diagnostics, diagnostics.length - sandbox.savedDiagnostics);
	}
	truncateSandboxTables(sandbox, *evaluation);
	restoreEvaluationFields(sandbox, *evaluation);
	doir.core.evaluation.free(sandbox.sandboxQueryStates);
	doir.core.std.memory.free(sandbox.sandboxMemory);
	doir.core.evaluation.free(sandbox.sandboxWrites);
	fp.dynarray.free(sandbox.savedOuter);
	fp.dynarray.free(sandbox.createdEntities);
	fp.dynarray.free(sandbox.savedStates);
	fp.dynarray.free(sandbox.savedLayouts);
}

private void truncateSandboxTables(ref const SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation) {
	immutable extraAttrIds = fp.dynarray.size(evaluation.namedAttributeIds);
	if (extraAttrIds > sandbox.savedNamedAttributeIds)
		cast(void) fp.dynarray.removeLast(evaluation.namedAttributeIds, extraAttrIds - sandbox.savedNamedAttributeIds);
	auto files = fp.dynarray.slice(evaluation.files);
	if (files.length > sandbox.savedFiles) {
		foreach (ref file; files[sandbox.savedFiles .. $]) {
			fp.string.free(file.path);
			fp.string.free(file.text);
		}
		cast(void) fp.dynarray.removeLast(evaluation.files, files.length - sandbox.savedFiles);
	}
	auto imports = fp.dynarray.slice(evaluation.imports);
	if (imports.length > sandbox.savedImports) {
		foreach (ref entry; imports[sandbox.savedImports .. $])
			fp.string.free(entry.path);
		cast(void) fp.dynarray.removeLast(evaluation.imports, imports.length - sandbox.savedImports);
	}
	auto memos = fp.dynarray.slice(evaluation.localTypeMemos);
	if (memos.length > sandbox.savedLocalTypeMemos) {
		foreach (ref memo; memos[sandbox.savedLocalTypeMemos .. $])
			fp.dynarray.free(memo.arguments);
		cast(void) fp.dynarray.removeLast(evaluation.localTypeMemos, memos.length - sandbox.savedLocalTypeMemos);
	}
	evaluation.useIndex.valid = false;
}

private bool snapshotOuterEntity(ref SandboxState sandbox, ecrs.registry.EntityId entity) {
	auto store = sandbox.evaluation.store;
	if (containsEntity(fp.dynarray.slice(sandbox.createdEntities), entity)
		|| isInsideSubtree(*store, entity, sandbox.probeRoot))
		return true;
	foreach (ref existing; fp.dynarray.slice(sandbox.savedOuter))
		if (existing.entity == entity) return true;

	SavedOuterEntity snapshot;
	snapshot.entity = entity;
	if (const existingComptime = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, entity)) {
		snapshot.hadComptime = true;
		snapshot.comptime = *existingComptime;
	}
	if (const existingAlias = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, entity)) {
		snapshot.hadAlias = true;
		snapshot.aliasValue = *existingAlias;
	}
	if (const existingType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity)) {
		snapshot.hadTypeOf = true;
		snapshot.typeOf = *existingType;
	}
	if (const existingCall = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity)) {
		snapshot.hadCall = true;
		snapshot.call = *existingCall;
	}
	if (const existingDef = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, entity)) {
		snapshot.hadTypeDef = true;
		snapshot.typeDef = *existingDef;
	}
	snapshot.hadFuncInputs = ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	if (!fp.dynarray.pushBack(sandbox.savedOuter, snapshot)) {
		sandbox.evaluation.refused = true;
		return false;
	}
	return true;
}

private void restoreOuterEntities(ref ecrs.context.Context store, ref SandboxState sandbox) {
	foreach_reverse (ref snapshot; fp.dynarray.slice(sandbox.savedOuter)) {
		if (snapshot.hadComptime)
			cast(void) ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(store, snapshot.entity, snapshot.comptime);
		else if (ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.Comptime)(store, snapshot.entity);

		if (snapshot.hadAlias)
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Alias)(store, snapshot.entity, snapshot.aliasValue);
		else if (ecrs.context.hasComponent!(doir.core.components.ast.Alias)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.Alias)(store, snapshot.entity);

		if (snapshot.hadTypeOf)
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, snapshot.entity, snapshot.typeOf);
		else if (ecrs.context.hasComponent!(doir.core.components.ast.TypeOf)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.TypeOf)(store, snapshot.entity);

		if (snapshot.hadCall)
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.Call)(store, snapshot.entity, snapshot.call);
		else if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.Call)(store, snapshot.entity);

		if (snapshot.hadTypeDef)
			cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, snapshot.entity, snapshot.typeDef);
		else if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.TypeDefinition)(store, snapshot.entity);

		if (!snapshot.hadFuncInputs && ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, snapshot.entity))
			cast(void) ecrs.context.removeComponent!(doir.core.components.ast.FunctionInputs)(store, snapshot.entity);
	}
}

private void restoreEvaluationFields(ref SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation) {
	if (sandbox.savedQueryStates !is null)
		evaluation.activeQueryStates = sandbox.savedQueryStates;
	else
		restoreSandboxStates(sandbox, evaluation);
	restoreSandboxLayouts(sandbox, evaluation);
	evaluation.writes = sandbox.savedWrites;
	evaluation.logOwner = sandbox.savedLogOwner;
	evaluation.demand = sandbox.savedDemand;
	evaluation.typeHook = sandbox.savedTypeHook;
	evaluation.typeContext = sandbox.savedTypeContext;
	evaluation.bindingTypeHook = sandbox.savedBindingTypeHook;
	evaluation.bindingTypeContext = sandbox.savedBindingTypeContext;
	evaluation.activeComptimeMemory = sandbox.savedActiveMemory;
	evaluation.nextAttributeId = sandbox.savedNextAttributeId;
	evaluation.steps = sandbox.savedSteps;
	evaluation.freshUniques = sandbox.savedFreshUniques;
	evaluation.storeMutations = sandbox.savedStoreMutations;
	evaluation.targetSensitivity = sandbox.savedTargetSensitivity;
	evaluation.sensitivitySite = sandbox.savedSensitivitySite;
	evaluation.pendingAt = sandbox.savedPendingAt;
	evaluation.pendingReason = sandbox.savedPendingReason;
	evaluation.nameIndexEpoch = sandbox.savedNameIndexEpoch;
	evaluation.checkTerminators = sandbox.savedCheckTerminators;
	evaluation.requireEntryTerminator = sandbox.savedRequireEntryTerminator;
	evaluation.poisoned = sandbox.savedPoisoned;
	evaluation.disableLoweringProvenance = sandbox.savedDisableLoweringProvenance;
	evaluation.rewriteRoot = sandbox.savedRewriteRoot;
}

private void rollbackSandboxWrites(ref ecrs.context.Context store, ref SandboxState sandbox) {
	immutable formerComp = ecrs.registry.componentId!(doir.core.types.FormerResults)();
	immutable specComp = ecrs.registry.componentId!(doir.core.components.types.BoundSpecializations)();
	immutable flagsLogComp = ecrs.registry.componentId!(doir.core.components.effects.FlagsLog)();
	immutable alignLogComp = ecrs.registry.componentId!(doir.core.components.effects.AlignmentLog)();
	immutable onLogComp = ecrs.registry.componentId!(doir.core.components.effects.OnLog)();
	immutable overloadsLogComp = ecrs.registry.componentId!(doir.core.components.effects.OverloadsLog)();
	immutable attrLogComp = ecrs.registry.componentId!(doir.core.components.effects.AttributesLog)();
	const created = fp.dynarray.slice(sandbox.createdEntities);
	const written = fp.dynarray.slice(sandbox.sandboxWrites.items);

	foreach_reverse (ref item; written) {
		if (item.component == formerComp) {
			pruneFormerResults(store, item.entity, created, sandbox.probeRoot);
			continue;
		}
		if (item.component == specComp) {
			pruneBoundSpecializations(store, item.entity, created);
			continue;
		}
		if (item.component == attrLogComp) {
			doir.core.logs.removeOwnerEntries!(doir.core.components.effects.AttributesLog)(store, item.entity, item.component, sandbox.sandboxOwner);
			continue;
		}
		immutable isLogComp = item.component == flagsLogComp || item.component == alignLogComp
			|| item.component == onLogComp || item.component == overloadsLogComp;
		immutable isLocal = containsEntity(created, item.entity) || isInsideSubtree(store, item.entity, sandbox.probeRoot);
		if (isLocal || isLogComp) {
			if (item.strip !is null) item.strip(store, item.entity, item.component, sandbox.sandboxOwner);
		}
	}
}

private void pruneFormerResults(ref ecrs.context.Context store, ecrs.registry.EntityId former, const(ecrs.registry.EntityId)[] created, ecrs.registry.EntityId probeRoot) {
	if (!ecrs.context.hasComponent!(doir.core.types.FormerResults)(store, former)) return;
	auto results = &ecrs.context.getForWriting!(doir.core.types.FormerResults)(store, former);
	size_t kept = 0;
	auto entries = fp.dynarray.slice(results.entries);
	foreach (i; 0 .. entries.length) {
		const held = fp.dynarray.slice(entries[i].related);
		bool dropEntry = false;
		foreach (entity; held)
			if (containsEntity(created, entity) || isInsideSubtree(store, entity, probeRoot)) {
				dropEntry = true;
				break;
			}
		if (dropEntry) {
			entries[i].finalize();
			continue;
		}
		if (kept != i) entries[kept] = entries[i];
		++kept;
	}
	if (kept < entries.length) cast(void) fp.dynarray.removeLast(results.entries, entries.length - kept);
}

private void pruneBoundSpecializations(ref ecrs.context.Context store, ecrs.registry.EntityId owner, const(ecrs.registry.EntityId)[] created) {
	if (!ecrs.context.hasComponent!(doir.core.components.types.BoundSpecializations)(store, owner)) return;
	auto table = &ecrs.context.getForWriting!(doir.core.components.types.BoundSpecializations)(store, owner);
	size_t kept = 0;
	auto items = fp.dynarray.slice(table.items);
	foreach (i; 0 .. items.length) {
		if (containsEntity(created, items[i].specialized)) {
			items[i].finalize();
			continue;
		}
		if (kept != i) items[kept] = items[i];
		++kept;
	}
	if (kept < items.length) cast(void) fp.dynarray.removeLast(table.items, items.length - kept);
}


// --- sandbox demand hooks ----------------------------------------------------

private ecrs.registry.EntityId sandboxCreateEntity(void* rawContext, ecrs.registry.EntityId origin) {
	cast(void) origin;
	auto sandbox = cast(SandboxState*) rawContext;
	immutable created = ecrs.context.addEntity(*sandbox.evaluation.store);
	if (created == ecrs.registry.invalidEntity || !fp.dynarray.pushBack(sandbox.createdEntities, created)) {
		if (created != ecrs.registry.invalidEntity) ecrs.context.removeEntity(*sandbox.evaluation.store, created);
		sandbox.evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return created;
}

private bool sandboxEnsureEvaluated(void* rawContext, ecrs.registry.EntityId declaration) {
	auto sandbox = cast(SandboxState*) rawContext;
	auto evaluation = sandbox.evaluation;
	if (isInsideSubtree(*evaluation.store, declaration, sandbox.probeRoot)
		|| containsEntity(fp.dynarray.slice(sandbox.createdEntities), declaration))
		return doir.core.semantics.evaluate(*evaluation, declaration, null);
	return callOuterEnsureEvaluated(*sandbox, declaration);
}

private bool sandboxRecordRead(void* rawContext, ecrs.registry.EntityId entity) {
	auto sandbox = cast(SandboxState*) rawContext;
	if (sandbox.savedDemand.recordRead is null || entity == ecrs.registry.invalidEntity || entity == sandbox.sandboxOwner)
		return true;
	auto store = sandbox.evaluation.store;
	if (isInsideSubtree(*store, entity, sandbox.probeRoot)
		|| containsEntity(fp.dynarray.slice(sandbox.createdEntities), entity))
		return true;
	return sandbox.savedDemand.recordRead(sandbox.savedDemand.context, entity);
}

private bool callOuterEnsureEvaluated(ref SandboxState sandbox, ecrs.registry.EntityId declaration) {
	auto evaluation = sandbox.evaluation;
	doir.core.evaluation.DemandHooks innerDemand;
	innerDemand = evaluation.demand;
	doir.core.evaluation.WriteLog* innerWrites;
	innerWrites = evaluation.writes;
	immutable innerOwner = evaluation.logOwner;
	immutable innerTypeHook = evaluation.typeHook;
	void* innerTypeContext;
	innerTypeContext = evaluation.typeContext;
	immutable innerBindingHook = evaluation.bindingTypeHook;
	void* innerBindingContext;
	innerBindingContext = evaluation.bindingTypeContext;
	doir.core.std.memory.ComptimeMemory* innerMemory;
	innerMemory = evaluation.activeComptimeMemory;
	immutable innerRewriteRoot = evaluation.rewriteRoot;
	immutable innerCheckTerm = evaluation.checkTerminators;
	immutable innerReqEntry = evaluation.requireEntryTerminator;
	evaluation.demand = sandbox.savedDemand;
	evaluation.writes = sandbox.savedWrites;
	evaluation.logOwner = sandbox.savedLogOwner;
	evaluation.typeHook = sandbox.savedTypeHook;
	evaluation.typeContext = sandbox.savedTypeContext;
	evaluation.bindingTypeHook = sandbox.savedBindingTypeHook;
	evaluation.bindingTypeContext = sandbox.savedBindingTypeContext;
	evaluation.activeComptimeMemory = sandbox.savedActiveMemory;
	evaluation.rewriteRoot = sandbox.savedRewriteRoot;
	evaluation.checkTerminators = sandbox.savedCheckTerminators;
	evaluation.requireEntryTerminator = sandbox.savedRequireEntryTerminator;
	scope(exit) {
		evaluation.demand = innerDemand;
		evaluation.writes = innerWrites;
		evaluation.logOwner = innerOwner;
		evaluation.typeHook = innerTypeHook;
		evaluation.typeContext = innerTypeContext;
		evaluation.bindingTypeHook = innerBindingHook;
		evaluation.bindingTypeContext = innerBindingContext;
		evaluation.activeComptimeMemory = innerMemory;
		evaluation.rewriteRoot = innerRewriteRoot;
		evaluation.checkTerminators = innerCheckTerm;
		evaluation.requireEntryTerminator = innerReqEntry;
	}
	if (sandbox.savedDemand.ensureEvaluated !is null)
		return sandbox.savedDemand.ensureEvaluated(sandbox.savedDemand.context, declaration);
	return doir.core.semantics.evaluate(*evaluation, declaration, null);
}

private bool sandboxIndexBlock(void* rawContext, ecrs.registry.EntityId block, size_t depth) {
	auto sandbox = cast(SandboxState*) rawContext;
	auto evaluation = sandbox.evaluation;
	if (isInsideSubtree(*evaluation.store, block, sandbox.probeRoot)
		|| containsEntity(fp.dynarray.slice(sandbox.createdEntities), block))
		return doir.core.resolution.buildBlockIndex(*evaluation, block, depth);
	doir.core.evaluation.DemandHooks innerDemand;
	innerDemand = evaluation.demand;
	doir.core.evaluation.WriteLog* innerWrites;
	innerWrites = evaluation.writes;
	immutable innerOwner = evaluation.logOwner;
	evaluation.demand = sandbox.savedDemand;
	evaluation.writes = sandbox.savedWrites;
	evaluation.logOwner = sandbox.savedLogOwner;
	scope(exit) {
		evaluation.demand = innerDemand;
		evaluation.writes = innerWrites;
		evaluation.logOwner = innerOwner;
	}
	if (sandbox.savedDemand.indexBlock !is null)
		return sandbox.savedDemand.indexBlock(sandbox.savedDemand.context, block, depth);
	return doir.core.resolution.buildBlockIndex(*evaluation, block, depth);
}

private ecrs.registry.EntityId probeTypeHook(void* rawContext, ecrs.registry.EntityId typeEntity) {
	auto runner = cast(ProbeRunner*) rawContext;
	auto store = runner.evaluation.store;
	ecrs.registry.EntityId resolved = doir.core.types.through(*store, typeEntity);
	for (auto frame = runner.frame; frame !is null; frame = frame.parent) {
		foreach_reverse (ref item; fp.dynarray.slice(frame.bound)) {
			if (item.entity == resolved && item.hasValue
				&& item.value.kind == doir.core.components.semantics.ComptimeKind.entity
				&& item.value.entity != ecrs.registry.invalidEntity)
				return doir.core.types.through(*store, item.value.entity);
		}
	}
	if (runner.outerContext.resolveType !is null)
		return doir.core.types.through(*store, runner.outerContext.resolveType(runner.outerContext.context, resolved));
	if (runner.sandbox.savedTypeHook !is null)
		return doir.core.types.through(*store, runner.sandbox.savedTypeHook(runner.sandbox.savedTypeContext, resolved));
	return resolved;
}

private ecrs.registry.EntityId probeBindingTypeHook(void* rawContext, ecrs.registry.EntityId entity) {
	auto runner = cast(ProbeRunner*) rawContext;
	auto store = runner.evaluation.store;
	immutable resolved = doir.core.types.through(*store, entity);
	for (auto frame = runner.frame; frame !is null; frame = frame.parent) {
		foreach_reverse (ref item; fp.dynarray.slice(frame.bound)) {
			if ((item.entity == entity || item.entity == resolved) && item.type != ecrs.registry.invalidEntity)
				return doir.core.types.through(*store, item.type);
		}
	}
	if (runner.outerContext.lookupRuntimeType !is null) {
		immutable fromOuter = runner.outerContext.lookupRuntimeType(runner.outerContext.context, resolved);
		if (fromOuter != ecrs.registry.invalidEntity) return doir.core.types.through(*store, fromOuter);
	}
	if (runner.sandbox.savedBindingTypeHook !is null)
		return runner.sandbox.savedBindingTypeHook(runner.sandbox.savedBindingTypeContext, resolved);
	return ecrs.registry.invalidEntity;
}


// --- probe block walker ------------------------------------------------------

// bounded: `doir.core.limits.maxNesting`, checked on entry
private ProbeResult walkProbeBlock(ref ProbeRunner runner, ecrs.registry.EntityId block, size_t depth, ref doir.core.components.semantics.Comptime blockYield) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (depth > doir.core.limits.maxNesting || depth > evaluation.chainLimit) return ProbeResult.fails;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, block)) return ProbeResult.fails;

	immutable diagBefore = fp.dynarray.size(evaluation.diagnostics);
	if (!doir.core.resolution.buildBlockIndex(*evaluation, block, 0))
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
	if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) deferred;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) walked;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped;
	scope(exit) {
		fp.dynarray.free(deferred);
		fp.dynarray.free(walked);
		fp.dynarray.free(skipped);
	}

	const blockComp = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (blockComp is null) return ProbeResult.compiles;
	immutable count = fp.dynarray.size(blockComp.related);
	foreach (i; 0 .. count) {
		immutable entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related[i];
		immutable stepOutcome = probeStatement(runner, entity, depth, deferred, walked, skipped, blockYield);
		if (stepOutcome != ProbeResult.compiles) return stepOutcome;
	}
	foreach (pendingBlock; fp.dynarray.slice(deferred)) {
		if (containsEntity(fp.dynarray.slice(walked), pendingBlock) || containsEntity(fp.dynarray.slice(skipped), pendingBlock))
			continue;
		doir.core.components.semantics.Comptime unusedYield;
		immutable nested = walkProbeBlock(runner, pendingBlock, depth + 1, unusedYield);
		if (nested != ProbeResult.compiles) return nested;
	}
	return ProbeResult.compiles;
}

// bounded: `doir.core.limits.maxNesting`, through `walkProbeBlock`
private ProbeResult probeStatement(ref ProbeRunner runner, ecrs.registry.EntityId entity, size_t depth, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) deferred, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) walked, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped, ref doir.core.components.semantics.Comptime blockYield) {
	if (!snapshotOuterEntity(*runner.sandbox, entity)) return ProbeResult.refused;
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable diagBefore = fp.dynarray.size(evaluation.diagnostics);

	if (!doir.core.resolution.resolveDeclaration(*evaluation, entity, null)
		|| !doir.core.bootstrap.reserveBuiltinType(*evaluation, entity)
		|| !doir.core.profile.allowed(*evaluation, entity))
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
	if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;

	if (isBlockValueEntity(*evaluation, entity)) {
		if (!fp.dynarray.pushBack(deferred, entity)) { evaluation.refused = true; return ProbeResult.refused; }
		return ProbeResult.compiles;
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity))
		return probeStructuredDeclaration(runner, entity, depth);

	final switch (doir.core.bootstrap.fold(*evaluation, entity, null)) {
		case doir.core.bootstrap.Folded.folded: return ProbeResult.compiles;
		case doir.core.bootstrap.Folded.failed: return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
		case doir.core.bootstrap.Folded.pending: return ProbeResult.perSpecialization;
		case doir.core.bootstrap.Folded.notBootstrap: break;
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, entity)
		&& !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entity))
		return probeLiteral(runner, entity);
	if (ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entity))
		return probeCall(runner, entity, depth, walked, skipped, blockYield);
	return probeNonCallDeclaration(runner, entity);
}

// bounded: `doir.core.limits.maxNesting`, through `walkProbeBlock`
private ProbeResult probeStructuredDeclaration(ref ProbeRunner runner, ecrs.registry.EntityId entity, size_t depth) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (doir.core.types.shapeOf(*store, entity) == doir.core.types.Shape.aggregate) {
		immutable diagBefore = fp.dynarray.size(evaluation.diagnostics);
		const layout = doir.core.types.layoutOf(*evaluation, entity);
		if (evaluation.refused) return ProbeResult.refused;
		if (layout.isNull || fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;
		return ProbeResult.compiles;
	}
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
		doir.core.components.semantics.Comptime ignored;
		return walkProbeBlock(runner, entity, depth + 1, ignored);
	}
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	if (typed !is null && doir.core.types.shapeOf(*store, doir.core.types.through(*store, typed.type)) == doir.core.types.Shape.function_) {
		if (functionTypeHasGenericParams(*evaluation, doir.core.types.through(*store, typed.type)))
			return ProbeResult.compiles;
		doir.core.components.semantics.Comptime ignored;
		return walkProbeBlock(runner, entity, depth + 1, ignored);
	}
	return ProbeResult.compiles;
}

private ProbeResult probeLiteral(ref ProbeRunner runner, ecrs.registry.EntityId entity) {
	auto evaluation = runner.evaluation;
	final switch (doir.core.typing.typeLiteral(*evaluation, entity)) {
		case doir.core.typing.Typed.typed:
			const value = doir.core.folding.valueOf(*evaluation, entity);
			immutable resolvedType = resolvedDeclaredType(*evaluation, entity);
			if (!value.isNull) {
				if (!recordProbeBound(runner, entity, resolvedType, value.get, ValuePresence.hasValue))
					return ProbeResult.refused;
			} else if (resolvedType != ecrs.registry.invalidEntity) {
				if (!recordProbeBound(runner, entity, resolvedType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly))
					return ProbeResult.refused;
			}
			return ProbeResult.compiles;
		case doir.core.typing.Typed.failed: return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
		case doir.core.typing.Typed.perSpecialization: return ProbeResult.perSpecialization;
		case doir.core.typing.Typed.pending: return ProbeResult.fails;
		case doir.core.typing.Typed.notACall: return ProbeResult.compiles;
	}
}

private ProbeResult probeNonCallDeclaration(ref ProbeRunner runner, ecrs.registry.EntityId entity) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(*store, entity))
		return ProbeResult.compiles;
	if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity))
		return ProbeResult.compiles;
	if (const refVal = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entity)) {
		return probeValueReference(runner, entity, refVal.name);
	}
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	immutable isValueless = flags !is null && (flags.flags & doir.core.components.ast.Flags.Valueless) != 0;
	if (isValueless && !doir.core.types.isExternDataDeclaration(*store, entity)) {
		const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
		immutable resolved = typed is null ? ecrs.registry.invalidEntity : resolveEffectiveType(*evaluation, typed.type);
		immutable isFnProto = resolved != ecrs.registry.invalidEntity && doir.core.types.shapeOf(*store, resolved) == doir.core.types.Shape.function_;
		if (!isFnProto) return ProbeResult.fails;
	}
	return ProbeResult.compiles;
}

private ProbeResult probeValueReference(ref ProbeRunner runner, ecrs.registry.EntityId entity, doir.core.strings.StringId nameId) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable found = doir.core.resolution.lookup(*evaluation, entity, nameId, null);
	if (found.outcome != doir.core.resolution.Outcome.found)
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
	immutable target = doir.core.types.through(*store, found.entity);
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, target) && isBlockValueEntity(*evaluation, target))
		return recordProbeBound(runner, entity, doir.core.resolution.builtinNamed(*evaluation, "block"), doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity), ValuePresence.hasValue)
			? ProbeResult.compiles : ProbeResult.refused;
	immutable targetType = effectiveValueType(*evaluation, target);
	if (targetType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(*evaluation, targetType)) return ProbeResult.perSpecialization;
	immutable declared = resolvedDeclaredType(*evaluation, entity);
	if (declared != ecrs.registry.invalidEntity) {
		if (isGenericTypeParam(*evaluation, declared)) return ProbeResult.perSpecialization;
		if (!doir.core.types.equivalent(*evaluation, declared, targetType)) return ProbeResult.fails;
	}
	const foundVal = lookupProbeComptime(runner, target);
	immutable finalType = declared != ecrs.registry.invalidEntity ? declared : targetType;
	if (!foundVal.isNull)
		return recordProbeBound(runner, entity, finalType, foundVal.get, ValuePresence.hasValue) ? ProbeResult.compiles : ProbeResult.refused;
	return recordProbeBound(runner, entity, finalType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly) ? ProbeResult.compiles : ProbeResult.refused;
}


// --- call probing, comptime folding, and generic body validation -------------

// bounded: `doir.core.limits.maxNesting`, through `probeControlCall` / `probeGenericCallee`
private ProbeResult probeCall(ref ProbeRunner runner, ecrs.registry.EntityId entity, size_t depth, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) walked, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped, ref doir.core.components.semantics.Comptime blockYield) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable diagBefore = fp.dynarray.size(evaluation.diagnostics);

	final switch (doir.core.typing.typeCall(*evaluation, entity, null)) {
		case doir.core.typing.Typed.typed: break;
		case doir.core.typing.Typed.failed: return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
		case doir.core.typing.Typed.perSpecialization: return ProbeResult.perSpecialization;
		case doir.core.typing.Typed.pending: return ProbeResult.fails;
		case doir.core.typing.Typed.notACall: return ProbeResult.compiles;
	}
	if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;
	if (!doir.core.semantics.checkCallSemantics(*evaluation, entity, null))
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
	if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;

	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null) return ProbeResult.compiles;
	immutable callee = doir.core.types.through(*store, call.callee);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	const arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);

	char[256] stdBuffer;
	const stdName = doir.core.folding.stdPath(*evaluation, callee, stdBuffer);
	char[128] builtinBuffer;
	const builtinName = stdName.length == 0 ? doir.core.profile.builtinPath(*evaluation, callee, builtinBuffer) : null;

	if (stdName == "compiles" || builtinName == "compiles")
		return probeNestedCompiles(runner, entity, callee, arguments, depth, skipped);
	if (stdName == "if" || stdName == "run_block" || stdName == "block_result" || stdName == "return" || builtinName == "block_result" || builtinName == "return")
		return probeControlCall(runner, entity, stdName.length != 0 ? stdName : builtinName, arguments, depth, walked, skipped, blockYield);
	if (stdName == "meta.entity_of" || builtinName == "entity_of")
		return probeEntityOf(runner, entity, arguments);

	return probeRegularCall(runner, entity, callee, stdName, arguments, depth);
}

// bounded: `evaluation.chainLimit`, through `walkProbeBlock`
private ProbeResult probeNestedCompiles(ref ProbeRunner runner, ecrs.registry.EntityId entity, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] arguments, size_t depth, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped) {
	if (arguments.length != 1) return ProbeResult.fails;
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	ecrs.registry.EntityId targetBlock = doir.core.types.through(*store, arguments[0]);
	const boundArg = lookupProbeComptime(runner, arguments[0]);
	if (!boundArg.isNull && boundArg.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundArg.get.entity != ecrs.registry.invalidEntity)
		targetBlock = doir.core.types.through(*store, boundArg.get.entity);
	if (!containsEntity(fp.dynarray.slice(skipped), targetBlock))
		if (!fp.dynarray.pushBack(skipped, targetBlock)) { evaluation.refused = true; return ProbeResult.refused; }

	ProbeContext nestedContext;
	nestedContext.context = &runner;
	nestedContext.resolveType = &probeTypeHook;
	nestedContext.lookupComptime = &runnerLookupComptime;
	nestedContext.lookupRuntimeType = &probeBindingTypeHook;
	nestedContext.targetHost = runner.outerContext.targetHost;
	nestedContext.inRuntimeVariadic = runner.outerContext.inRuntimeVariadic;

	immutable nested = probeBlock(*evaluation, entity, targetBlock, nestedContext, depth + 1);
	if (nested == ProbeResult.perSpecialization || nested == ProbeResult.refused) return nested;
	immutable resultType = returnTypeOfCallee(*evaluation, callee);
	immutable bits = nested == ProbeResult.compiles ? 1UL : 0UL;
	immutable value = doir.core.components.semantics.Comptime([resultType], bits, doir.core.components.semantics.ComptimeKind.integer);
	return commitProbeComptime(runner, entity, resultType, value) ? ProbeResult.compiles : ProbeResult.refused;
}

// bounded: `doir.core.limits.maxNesting`, through `walkProbeBlock`
private ProbeResult probeControlCall(ref ProbeRunner runner, ecrs.registry.EntityId entity, const(char)[] opName, const(ecrs.registry.EntityId)[] arguments, size_t depth, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) walked, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) skipped, ref doir.core.components.semantics.Comptime blockYield) {
	auto evaluation = runner.evaluation;
	if (opName == "block_result" || opName == "return") {
		if (arguments.length == 1) {
			const yieldedValue = lookupProbeComptime(runner, arguments[0]);
			if (!yieldedValue.isNull) blockYield = yieldedValue.get;
		}
		return ProbeResult.compiles;
	}
	if (opName == "run_block") {
		if (arguments.length != 1) return ProbeResult.fails;
		immutable target = resolveBlockArg(runner, arguments[0]);
		if (target == ecrs.registry.invalidEntity) return ProbeResult.fails;
		if (!containsEntity(fp.dynarray.slice(walked), target) && !fp.dynarray.pushBack(walked, target)) { evaluation.refused = true; return ProbeResult.refused; }
		doir.core.components.semantics.Comptime yielded;
		immutable nestedOutcome = walkProbeBlock(runner, target, depth + 1, yielded);
		if (nestedOutcome != ProbeResult.compiles) return nestedOutcome;
		return bindBranchResult(runner, entity, yielded);
	}
	if (arguments.length != 3) return ProbeResult.fails;
	immutable thenBlock = resolveBlockArg(runner, arguments[1]);
	immutable elseBlock = resolveBlockArg(runner, arguments[2]);
	if (thenBlock == ecrs.registry.invalidEntity || elseBlock == ecrs.registry.invalidEntity) return ProbeResult.fails;
	const condVal = lookupProbeComptime(runner, arguments[0]);
	if (!condVal.isNull && condVal.get.kind == doir.core.components.semantics.ComptimeKind.integer) {
		immutable taken = condVal.get.bits != 0 ? thenBlock : elseBlock;
		immutable untaken = condVal.get.bits != 0 ? elseBlock : thenBlock;
		if (!containsEntity(fp.dynarray.slice(skipped), untaken) && !fp.dynarray.pushBack(skipped, untaken)) { evaluation.refused = true; return ProbeResult.refused; }
		if (!containsEntity(fp.dynarray.slice(walked), taken) && !fp.dynarray.pushBack(walked, taken)) { evaluation.refused = true; return ProbeResult.refused; }
		doir.core.components.semantics.Comptime yielded;
		immutable branchOutcome = walkProbeBlock(runner, taken, depth + 1, yielded);
		if (branchOutcome != ProbeResult.compiles) return branchOutcome;
		return bindBranchResult(runner, entity, yielded);
	}
	if (!containsEntity(fp.dynarray.slice(walked), thenBlock) && !fp.dynarray.pushBack(walked, thenBlock)) { evaluation.refused = true; return ProbeResult.refused; }
	if (!containsEntity(fp.dynarray.slice(walked), elseBlock) && !fp.dynarray.pushBack(walked, elseBlock)) { evaluation.refused = true; return ProbeResult.refused; }
	doir.core.components.semantics.Comptime unusedA, unusedB;
	immutable thenRes = walkProbeBlock(runner, thenBlock, depth + 1, unusedA);
	if (thenRes != ProbeResult.compiles) return thenRes;
	immutable elseRes = walkProbeBlock(runner, elseBlock, depth + 1, unusedB);
	if (elseRes != ProbeResult.compiles) return elseRes;
	immutable resultType = resolvedDeclaredType(*evaluation, entity);
	return recordProbeBound(runner, entity, resultType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly) ? ProbeResult.compiles : ProbeResult.refused;
}

private ProbeResult probeEntityOf(ref ProbeRunner runner, ecrs.registry.EntityId entity, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length != 1) return ProbeResult.fails;
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	ecrs.registry.EntityId target = doir.core.types.through(*store, arguments[0]);
	const boundVal = lookupProbeComptime(runner, arguments[0]);
	if (!boundVal.isNull && boundVal.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundVal.get.entity != ecrs.registry.invalidEntity)
		target = doir.core.types.through(*store, boundVal.get.entity);
	else
		target = probeTypeHook(&runner, target);
	immutable entityType = doir.core.resolution.compilerNamed(*evaluation, "entity");
	immutable value = doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity);
	return commitProbeComptime(runner, entity, entityType, value) ? ProbeResult.compiles : ProbeResult.refused;
}

// bounded: `evaluation.chainLimit`, through `probeGenericCallee`
private ProbeResult probeRegularCall(ref ProbeRunner runner, ecrs.registry.EntityId entity, ecrs.registry.EntityId callee, const(char)[] stdName, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable flags = doir.core.folding.calleeFlags(*evaluation, entity);
	immutable isAlwaysComptime = (flags & doir.core.components.ast.Flags.AlwaysComptime) != 0;
	immutable isNeverComptime = (flags & (doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.RuntimeVariadic)) != 0;

	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) comptimeArgs;
	scope(exit) fp.dynarray.free(comptimeArgs);
	immutable gatherStatus = gatherComptimeArguments(runner, stdName, arguments, comptimeArgs);
	if (gatherStatus == GatherStatus.refused) return ProbeResult.refused;
	if (gatherStatus == GatherStatus.perSpecialization) return ProbeResult.perSpecialization;

	if (gatherStatus == GatherStatus.allComptime && !isNeverComptime && !isPerExecutionStdOp(stdName)) {
		doir.core.components.semantics.Comptime foldedVal;
		immutable diagBefore = fp.dynarray.size(evaluation.diagnostics);
		final switch (doir.core.folding.foldCallWith(*evaluation, entity, entity, fp.dynarray.slice(comptimeArgs), foldedVal)) {
			case doir.core.folding.Folding.folded:
				if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;
				immutable resultType = resolvedDeclaredType(*evaluation, entity);
				return commitProbeComptime(runner, entity, resultType, foldedVal) ? ProbeResult.compiles : ProbeResult.refused;
			case doir.core.folding.Folding.failed:
				return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;
			case doir.core.folding.Folding.notACall:
				return ProbeResult.compiles;
			case doir.core.folding.Folding.pending:
				if (fp.dynarray.size(evaluation.diagnostics) > diagBefore) return ProbeResult.fails;
				break;
		}
	}

	if (stdName == "comptime_to_runtime") {
		if (gatherStatus != GatherStatus.allComptime) return ProbeResult.fails;
		immutable destType = resolvedDeclaredType(*evaluation, entity);
		return recordProbeBound(runner, entity, destType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly) ? ProbeResult.compiles : ProbeResult.refused;
	}
	if (isAlwaysComptime && gatherStatus != GatherStatus.allComptime)
		return ProbeResult.fails;

	immutable domainResult = checkPrimitiveDomain(runner, entity, callee, stdName, arguments);
	if (domainResult != ProbeResult.compiles) return domainResult;

	if (doir.core.evaluation.hasBody(*store, callee) && calleeNeedsSpecializationCheck(*evaluation, callee)) {
		immutable bodyCheck = probeGenericCallee(runner, entity, callee, arguments, depth);
		if (bodyCheck != ProbeResult.compiles) return bodyCheck;
	}
	immutable resultType = resolvedDeclaredType(*evaluation, entity);
	return recordProbeBound(runner, entity, resultType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly) ? ProbeResult.compiles : ProbeResult.refused;
}


// --- polymorphic callee body validation --------------------------------------

// bounded: `evaluation.chainLimit` and `activeBodies` cycle guard
private ProbeResult probeGenericCallee(ref ProbeRunner runner, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] arguments, size_t depth) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (depth + 1 > evaluation.chainLimit) return ProbeResult.fails;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, callee))
		return evaluation.refused ? ProbeResult.refused : ProbeResult.fails;

	const calleeTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (calleeTypeComp is null) return ProbeResult.compiles;
	immutable functionType = doir.core.types.through(*store, calleeTypeComp.type);
	const paramInputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType);
	if (paramInputs is null) return ProbeResult.compiles;

	ProbeFrame innerFrame;
	innerFrame.parent = null;
	scope(exit) fp.dynarray.free(innerFrame.bound);
	size_t sigHash = cast(size_t) callee;
	immutable boundOutcome = populateCalleeFrame(runner, callEntity, functionType, fp.dynarray.slice(paramInputs.related), arguments, innerFrame, sigHash);
	if (boundOutcome != ProbeResult.compiles) return boundOutcome;

	foreach (ref entry; fp.dynarray.slice(*runner.activeBodies))
		if (entry.callee == callee && entry.signatureHash == sigHash) return ProbeResult.compiles;
	if (!fp.dynarray.pushBack(*runner.activeBodies, ActiveBody(callee, sigHash))) {
		evaluation.refused = true;
		return ProbeResult.refused;
	}
	scope(exit) cast(void) fp.dynarray.removeLast(*runner.activeBodies, 1);

	ProbeFrame* savedFrame;
	savedFrame = runner.frame;
	runner.frame = &innerFrame;
	scope(exit) runner.frame = savedFrame;

	doir.core.components.semantics.Comptime ignoredYield;
	return walkProbeBlock(runner, callee, depth + 1, ignoredYield);
}

private ProbeResult populateCalleeFrame(ref ProbeRunner runner, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, const(ecrs.registry.EntityId)[] arguments, ref ProbeFrame innerFrame, ref size_t sigHash) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(*evaluation, "type");
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(*evaluation, "deduced_type");
	immutable packBuiltin = doir.core.resolution.builtinNamed(*evaluation, "pack");

	size_t argIndex = 0;
	foreach (parameter; parameters) {
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		immutable writtenType = written is null ? ecrs.registry.invalidEntity : doir.core.types.through(*store, written.type);
		if (writtenType == deducedBuiltin) continue;
		if (writtenType == packBuiltin && packBuiltin != ecrs.registry.invalidEntity) break;
		if (argIndex >= arguments.length) break;
		immutable argument = arguments[argIndex++];
		if (writtenType == typeBuiltin) {
			immutable concreteType = resolveTypeArgument(runner, argument);
			if (concreteType == ecrs.registry.invalidEntity) return ProbeResult.fails;
			if (isGenericTypeParam(*evaluation, concreteType)) return ProbeResult.perSpecialization;
			sigHash = mixHash(sigHash, cast(size_t) concreteType);
			immutable ctVal = doir.core.components.semantics.Comptime([concreteType], 0, doir.core.components.semantics.ComptimeKind.entity);
			if (!fp.dynarray.pushBack(innerFrame.bound, ProbeBound(parameter, ctVal, typeBuiltin, true))) { evaluation.refused = true; return ProbeResult.refused; }
			continue;
		}
		immutable argType = effectiveValueType(*evaluation, argument);
		if (argType == ecrs.registry.invalidEntity) return ProbeResult.fails;
		if (isGenericTypeParam(*evaluation, argType)) return ProbeResult.perSpecialization;
		sigHash = mixHash(sigHash, cast(size_t) argType);
		const ctArg = lookupProbeComptime(runner, argument);
		if (!fp.dynarray.pushBack(innerFrame.bound, ProbeBound(parameter, ctArg.isNull ? doir.core.components.semantics.Comptime.init : ctArg.get, argType, !ctArg.isNull))) {
			evaluation.refused = true;
			return ProbeResult.refused;
		}
		if (writtenType != ecrs.registry.invalidEntity && isDeducedParam(*evaluation, writtenType, deducedBuiltin)) {
			if (!hasFrameBinding(innerFrame, writtenType)) {
				immutable deducedVal = doir.core.components.semantics.Comptime([argType], 0, doir.core.components.semantics.ComptimeKind.entity);
				if (!fp.dynarray.pushBack(innerFrame.bound, ProbeBound(writtenType, deducedVal, typeBuiltin, true))) { evaluation.refused = true; return ProbeResult.refused; }
			}
		}
	}
	const retComp = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	if (retComp !is null && isDeducedParam(*evaluation, doir.core.types.through(*store, retComp.type), deducedBuiltin)) {
		immutable retParam = doir.core.types.through(*store, retComp.type);
		if (!hasFrameBinding(innerFrame, retParam)) {
			immutable destType = resolvedDeclaredType(*evaluation, callEntity);
			if (destType != ecrs.registry.invalidEntity && !isGenericTypeParam(*evaluation, destType)) {
				sigHash = mixHash(sigHash, cast(size_t) destType);
				immutable deducedVal = doir.core.components.semantics.Comptime([destType], 0, doir.core.components.semantics.ComptimeKind.entity);
				if (!fp.dynarray.pushBack(innerFrame.bound, ProbeBound(retParam, deducedVal, typeBuiltin, true))) { evaluation.refused = true; return ProbeResult.refused; }
			}
		}
	}
	return ProbeResult.compiles;
}


// --- primitive domain checks (N-Kind, MEM-*, N-Convert, F-Pack) --------------

private ProbeResult checkPrimitiveDomain(ref ProbeRunner runner, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId callee, const(char)[] path, const(ecrs.registry.EntityId)[] arguments) {
	if (path.length == 0) return ProbeResult.compiles;
	auto evaluation = runner.evaluation;
	if (fp.string.startsWith(path, "integer."))
		return checkIntegerPrimitive(*evaluation, path, arguments);
	if (fp.string.startsWith(path, "float."))
		return checkFloatPrimitive(*evaluation, arguments);
	if (path == "bitwise_and" || path == "bitwise_or" || path == "bitwise_xor" || path == "bitwise_not"
		|| path == "shift_left" || path == "shift_right") {
		if (doir.core.evaluation.hasBody(*evaluation.store, callee)) {
			const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee);
			if (typed !is null && (doir.core.types.flagsAt(*evaluation, doir.core.types.through(*evaluation.store, typed.type), doir.core.positions.end) & doir.core.components.ast.Flags.Inline) != 0)
				return ProbeResult.compiles;
		}
		return checkIntegerScalarOperand(*evaluation, arguments);
	}
	if (path == "logical_and" || path == "logical_or" || path == "logical_not")
		return checkIntegerScalarOperand(*evaluation, arguments);
	if (fp.string.startsWith(path, "pointers."))
		return checkPointerPrimitive(runner, callEntity, path, arguments);
	if (path == "numbers.widen" || path == "numbers.truncate" || path == "numbers.float_convert")
		return checkConversionPrimitive(*evaluation, callEntity, path, arguments);
	if (path == "reinterpret_bits")
		return checkReinterpretPrimitive(*evaluation, callEntity, arguments);
	if (path == "stack.allocate")
		return checkStackAllocatePrimitive(runner, arguments);
	if (fp.string.startsWith(path, "variadic.") && path != "variadic.available")
		return checkVariadicPrimitive(runner, path, arguments);
	if (fp.string.startsWith(path, "vector."))
		return checkVectorPrimitive(*evaluation, arguments);
	if (path == "types.field_pointer")
		return checkFieldPointerPrimitive(*evaluation, arguments);
	return ProbeResult.compiles;
}

private ProbeResult checkIntegerPrimitive(ref doir.core.evaluation.Evaluation evaluation, const(char)[] path, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length == 0) return ProbeResult.fails;
	immutable operandType = effectiveValueType(evaluation, arguments[0]);
	if (operandType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, operandType)) return ProbeResult.perSpecialization;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, operandType);
	immutable isComparison = path == "integer.is_equal" || path == "integer.is_not_equal"
		|| path == "integer.is_less" || path == "integer.is_less_equal"
		|| path == "integer.is_greater" || path == "integer.is_greater_equal";
	if (isComparison && shape == doir.core.types.Shape.pointer) return ProbeResult.compiles;
	if (shape != doir.core.types.Shape.base) return ProbeResult.fails;
	immutable flags = doir.core.types.flagsAt(evaluation, operandType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Float) != 0 || (flags & doir.core.components.ast.Flags.Integer) == 0)
		return ProbeResult.fails;
	return ProbeResult.compiles;
}

private ProbeResult checkIntegerScalarOperand(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length == 0) return ProbeResult.fails;
	immutable operandType = effectiveValueType(evaluation, arguments[0]);
	if (operandType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, operandType)) return ProbeResult.perSpecialization;
	if (doir.core.types.shapeOf(*evaluation.store, operandType) != doir.core.types.Shape.base) return ProbeResult.fails;
	immutable flags = doir.core.types.flagsAt(evaluation, operandType, doir.core.positions.end);
	if ((flags & doir.core.components.ast.Flags.Float) != 0 || (flags & doir.core.components.ast.Flags.Integer) == 0)
		return ProbeResult.fails;
	return ProbeResult.compiles;
}

private ProbeResult checkFloatPrimitive(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length == 0) return ProbeResult.fails;
	immutable operandType = effectiveValueType(evaluation, arguments[0]);
	if (operandType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, operandType)) return ProbeResult.perSpecialization;
	if (doir.core.types.shapeOf(*evaluation.store, operandType) != doir.core.types.Shape.base) return ProbeResult.fails;
	immutable flags = doir.core.types.flagsAt(evaluation, operandType, doir.core.positions.end);
	return (flags & doir.core.components.ast.Flags.Float) != 0 ? ProbeResult.compiles : ProbeResult.fails;
}

private ProbeResult checkPointerPrimitive(ref ProbeRunner runner, ecrs.registry.EntityId callEntity, const(char)[] path, const(ecrs.registry.EntityId)[] arguments) {
	auto evaluation = runner.evaluation;
	if (path == "pointers.null") return ProbeResult.compiles;
	if (arguments.length == 0) return ProbeResult.fails;
	immutable ptrType = effectiveValueType(*evaluation, arguments[0]);
	if (ptrType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(*evaluation, ptrType)) return ProbeResult.perSpecialization;
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, ptrType);
	if (ptrInfo is null || ptrInfo.kind != doir.core.components.types.PointerKind.pointer) return ProbeResult.fails;
	immutable pointee = resolveEffectiveType(*evaluation, ptrInfo.pointee);
	if (path == "pointers.store" || path == "pointers.store_volatile") {
		immutable ptrFlags = doir.core.types.flagsAt(*evaluation, ptrType, doir.core.positions.end);
		if ((ptrFlags & doir.core.components.ast.Flags.ReadOnly) != 0) return ProbeResult.fails;
		if (arguments.length < 2) return ProbeResult.fails;
		immutable valType = effectiveValueType(*evaluation, arguments[1]);
		if (valType == ecrs.registry.invalidEntity) return ProbeResult.fails;
		if (isGenericTypeParam(*evaluation, valType)) return ProbeResult.perSpecialization;
		if (!doir.core.types.equivalent(*evaluation, pointee, valType)) return ProbeResult.fails;
		if (arguments.length >= 3 && !isValidProbeAlignment(runner, arguments[2])) return ProbeResult.fails;
	} else if (path == "pointers.load" || path == "pointers.load_volatile") {
		immutable destType = resolvedDeclaredType(*evaluation, callEntity);
		if (destType != ecrs.registry.invalidEntity && !isGenericTypeParam(*evaluation, destType)
			&& !doir.core.types.equivalent(*evaluation, pointee, destType))
			return ProbeResult.fails;
		if (arguments.length >= 2 && !isValidProbeAlignment(runner, arguments[1])) return ProbeResult.fails;
	}
	return ProbeResult.compiles;
}

private bool isValidProbeAlignment(ref ProbeRunner runner, ecrs.registry.EntityId alignmentArgument) {
	const alignVal = lookupProbeComptime(runner, alignmentArgument);
	if (alignVal.isNull || alignVal.get.kind != doir.core.components.semantics.ComptimeKind.integer) return false;
	immutable reqAlign = alignVal.get.bits;
	return reqAlign == 0 || ((reqAlign & (reqAlign - 1)) == 0 && reqAlign <= uint.max);
}

private ProbeResult checkConversionPrimitive(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callEntity, const(char)[] path, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length != 1) return ProbeResult.fails;
	immutable fromType = effectiveValueType(evaluation, arguments[0]);
	immutable toType = resolvedDeclaredType(evaluation, callEntity);
	if (fromType == ecrs.registry.invalidEntity || toType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, fromType) || isGenericTypeParam(evaluation, toType)) return ProbeResult.perSpecialization;
	if (doir.core.types.shapeOf(*evaluation.store, fromType) != doir.core.types.Shape.base
		|| doir.core.types.shapeOf(*evaluation.store, toType) != doir.core.types.Shape.base)
		return ProbeResult.fails;
	auto fromLayout = doir.core.types.layoutOf(evaluation, fromType);
	auto toLayout = doir.core.types.layoutOf(evaluation, toType);
	if (fromLayout.isNull || toLayout.isNull) return ProbeResult.fails;
	immutable fromFloat = (doir.core.types.flagsAt(evaluation, fromType, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
	immutable toFloat = (doir.core.types.flagsAt(evaluation, toType, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
	if (path == "numbers.float_convert")
		return (fromFloat || toFloat) ? ProbeResult.compiles : ProbeResult.fails;
	if (fromFloat || toFloat) return ProbeResult.fails;
	if (path == "numbers.widen") return toLayout.get.size >= fromLayout.get.size ? ProbeResult.compiles : ProbeResult.fails;
	return toLayout.get.size <= fromLayout.get.size ? ProbeResult.compiles : ProbeResult.fails;
}

private ProbeResult checkReinterpretPrimitive(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callEntity, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length != 1) return ProbeResult.fails;
	immutable fromType = effectiveValueType(evaluation, arguments[0]);
	immutable toType = resolvedDeclaredType(evaluation, callEntity);
	if (fromType == ecrs.registry.invalidEntity || toType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, fromType) || isGenericTypeParam(evaluation, toType)) return ProbeResult.perSpecialization;
	auto fromLayout = doir.core.types.layoutOf(evaluation, fromType);
	auto toLayout = doir.core.types.layoutOf(evaluation, toType);
	if (fromLayout.isNull || toLayout.isNull) return ProbeResult.fails;
	return fromLayout.get.size == toLayout.get.size ? ProbeResult.compiles : ProbeResult.fails;
}

private ProbeResult checkStackAllocatePrimitive(ref ProbeRunner runner, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length == 0) return ProbeResult.fails;
	auto evaluation = runner.evaluation;
	immutable elemType = resolveTypeArgument(runner, arguments[0]);
	if (elemType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(*evaluation, elemType)) return ProbeResult.perSpecialization;
	immutable shape = doir.core.types.shapeOf(*evaluation.store, elemType);
	immutable voidType = doir.core.resolution.builtinNamed(*evaluation, "void");
	immutable alwaysCt = (doir.core.types.flagsAt(*evaluation, elemType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
	if (shape == doir.core.types.Shape.none || shape == doir.core.types.Shape.function_ || elemType == voidType || alwaysCt)
		return ProbeResult.fails;
	if (arguments.length >= 2 && !isValidProbeAlignment(runner, arguments[1]))
		return ProbeResult.fails;
	return ProbeResult.compiles;
}

private ProbeResult checkVariadicPrimitive(ref ProbeRunner runner, const(char)[] path, const(ecrs.registry.EntityId)[] arguments) {
	auto evaluation = runner.evaluation;
	if (path == "variadic.start" && !runner.outerContext.inRuntimeVariadic) return ProbeResult.fails;
	if (arguments.length == 0) return ProbeResult.fails;
	immutable ptrType = effectiveValueType(*evaluation, arguments[0]);
	if (ptrType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, ptrType);
	if (ptrInfo is null || ptrInfo.kind != doir.core.components.types.PointerKind.pointer) return ProbeResult.fails;
	return ProbeResult.compiles;
}

private ProbeResult checkVectorPrimitive(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length == 0) return ProbeResult.fails;
	immutable vecType = effectiveValueType(evaluation, arguments[0]);
	if (vecType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, vecType)) return ProbeResult.perSpecialization;
	const info = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, vecType);
	return (info !is null && info.kind == doir.core.components.types.PointerKind.vector) ? ProbeResult.compiles : ProbeResult.fails;
}

private ProbeResult checkFieldPointerPrimitive(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] arguments) {
	if (arguments.length != 2) return ProbeResult.fails;
	immutable ptrType = effectiveValueType(evaluation, arguments[0]);
	if (ptrType == ecrs.registry.invalidEntity) return ProbeResult.fails;
	if (isGenericTypeParam(evaluation, ptrType)) return ProbeResult.perSpecialization;
	const ptrInfo = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, ptrType);
	if (ptrInfo is null || ptrInfo.kind != doir.core.components.types.PointerKind.pointer) return ProbeResult.fails;
	immutable recordType = resolveEffectiveType(evaluation, ptrInfo.pointee);
	return doir.core.types.shapeOf(*evaluation.store, recordType) == doir.core.types.Shape.aggregate ? ProbeResult.compiles : ProbeResult.fails;
}


// --- small helpers -----------------------------------------------------------

private enum ValuePresence : ubyte { runtimeOnly, hasValue }
private enum GatherStatus : ubyte { allComptime, hasRuntime, perSpecialization, refused }

private std.typecons.Nullable!(doir.core.components.semantics.Comptime) runnerLookupComptime(void* rawContext, ecrs.registry.EntityId entity) {
	auto runner = cast(ProbeRunner*) rawContext;
	return lookupProbeComptime(*runner, entity);
}

private std.typecons.Nullable!(doir.core.components.semantics.Comptime) lookupProbeComptime(ref ProbeRunner runner, ecrs.registry.EntityId entity) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable resolved = doir.core.types.through(*store, entity);
	for (auto frame = runner.frame; frame !is null; frame = frame.parent) {
		foreach_reverse (ref item; fp.dynarray.slice(frame.bound)) {
			if (item.entity == entity || item.entity == resolved)
				return item.hasValue ? typeof(return)(item.value) : typeof(return).init;
		}
	}
	if (runner.outerContext.lookupComptime !is null) {
		const outerVal = runner.outerContext.lookupComptime(runner.outerContext.context, resolved);
		if (!outerVal.isNull) return outerVal;
	}
	if (isGenericTypeParam(*evaluation, resolved)) {
		immutable mapped = probeTypeHook(&runner, resolved);
		if (mapped != resolved)
			return typeof(return)(doir.core.components.semantics.Comptime([mapped], 0, doir.core.components.semantics.ComptimeKind.entity));
		return typeof(return).init;
	}
	return doir.core.folding.valueOf(*evaluation, resolved);
}

private GatherStatus gatherComptimeArguments(ref ProbeRunner runner, const(char)[] stdName, const(ecrs.registry.EntityId)[] arguments, ref fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) values) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	immutable entityFirstArg = stdName == "attributes.has" || stdName == "attributes.mark" || stdName == "attributes.set"
		|| stdName == "attributes.get" || stdName == "targets.compile_for" || stdName == "functions.address" || stdName == "functions.bind_arguments";
	foreach (i, argument; arguments) {
		if (entityFirstArg && i == 0) {
			immutable target = doir.core.types.through(*store, argument);
			if (!fp.dynarray.pushBack(values, doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity))) {
				evaluation.refused = true;
				return GatherStatus.refused;
			}
			continue;
		}
		const found = lookupProbeComptime(runner, argument);
		if (found.isNull) {
			immutable resolved = doir.core.types.through(*store, argument);
			if (isGenericTypeParam(*evaluation, resolved)) return GatherStatus.perSpecialization;
			return GatherStatus.hasRuntime;
		}
		if (!fp.dynarray.pushBack(values, found.get)) {
			evaluation.refused = true;
			return GatherStatus.refused;
		}
	}
	return GatherStatus.allComptime;
}

private bool recordProbeBound(ref ProbeRunner runner, ecrs.registry.EntityId entity, ecrs.registry.EntityId typeEntity, doir.core.components.semantics.Comptime value, ValuePresence presence) {
	if (!fp.dynarray.pushBack(runner.frame.bound, ProbeBound(entity, value, typeEntity, presence == ValuePresence.hasValue))) {
		runner.evaluation.refused = true;
		return false;
	}
	return true;
}

private bool commitProbeComptime(ref ProbeRunner runner, ecrs.registry.EntityId entity, ecrs.registry.EntityId typeEntity, doir.core.components.semantics.Comptime value) {
	auto evaluation = runner.evaluation;
	auto store = evaluation.store;
	if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, entity, value)
		|| !doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(*evaluation, entity)) {
		evaluation.refused = true;
		return false;
	}
	if (value.kind == doir.core.components.semantics.ComptimeKind.entity && value.entity != ecrs.registry.invalidEntity && value.entity != entity) {
		const written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, entity);
		immutable placeholder = written !is null && evaluation.strings !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
		immutable isTypeDest = typeEntity == doir.core.resolution.builtinNamed(*evaluation, "type");
		immutable isFnDest = typeEntity != ecrs.registry.invalidEntity && doir.core.types.shapeOf(*store, typeEntity) == doir.core.types.Shape.function_;
		if (placeholder || isTypeDest || isFnDest || doir.core.modifiers.isOverloadSet(*store, value.entity)) {
			if (!ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, entity, doir.core.components.ast.Alias([value.entity]))
				|| !doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(*evaluation, entity)) {
				evaluation.refused = true;
				return false;
			}
		}
	}
	return recordProbeBound(runner, entity, typeEntity, value, ValuePresence.hasValue);
}

private ProbeResult bindBranchResult(ref ProbeRunner runner, ecrs.registry.EntityId entity, ref const doir.core.components.semantics.Comptime yielded) {
	immutable resultType = resolvedDeclaredType(*runner.evaluation, entity);
	if (yielded.kind != doir.core.components.semantics.ComptimeKind.none || yielded.entity != ecrs.registry.invalidEntity)
		return commitProbeComptime(runner, entity, resultType, yielded) ? ProbeResult.compiles : ProbeResult.refused;
	return recordProbeBound(runner, entity, resultType, doir.core.components.semantics.Comptime.init, ValuePresence.runtimeOnly) ? ProbeResult.compiles : ProbeResult.refused;
}

private ecrs.registry.EntityId resolveBlockArg(ref ProbeRunner runner, ecrs.registry.EntityId argument) {
	auto store = runner.evaluation.store;
	ecrs.registry.EntityId candidate = doir.core.types.through(*store, argument);
	const boundVal = lookupProbeComptime(runner, argument);
	if (!boundVal.isNull && boundVal.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundVal.get.entity != ecrs.registry.invalidEntity)
		candidate = doir.core.types.through(*store, boundVal.get.entity);
	return ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, candidate) ? candidate : ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId resolveTypeArgument(ref ProbeRunner runner, ecrs.registry.EntityId argument) {
	const boundVal = lookupProbeComptime(runner, argument);
	if (!boundVal.isNull && boundVal.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundVal.get.entity != ecrs.registry.invalidEntity)
		return resolveEffectiveType(*runner.evaluation, boundVal.get.entity);
	return resolveEffectiveType(*runner.evaluation, argument);
}

private ecrs.registry.EntityId resolveEffectiveType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId resolved = doir.core.types.demandThrough(evaluation, entity);
	if (evaluation.typeHook !is null)
		resolved = doir.core.types.through(*evaluation.store, evaluation.typeHook(evaluation.typeContext, resolved));
	return resolved;
}

private ecrs.registry.EntityId resolvedDeclaredType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	if (typed is null) return ecrs.registry.invalidEntity;
	return resolveEffectiveType(evaluation, typed.type);
}

private ecrs.registry.EntityId effectiveValueType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (evaluation.bindingTypeHook !is null) {
		immutable bound = evaluation.bindingTypeHook(evaluation.bindingTypeContext, entity);
		if (bound != ecrs.registry.invalidEntity) return resolveEffectiveType(evaluation, bound);
	}
	immutable target = doir.core.types.through(*evaluation.store, entity);
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, target);
	if (typed !is null) return resolveEffectiveType(evaluation, typed.type);
	if (doir.core.types.shapeOf(*evaluation.store, target) != doir.core.types.Shape.none)
		return doir.core.resolution.builtinNamed(evaluation, "type");
	return ecrs.registry.invalidEntity;
}

private ecrs.registry.EntityId returnTypeOfCallee(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto store = evaluation.store;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (typed is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.demandThrough(evaluation, typed.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	return returned is null ? ecrs.registry.invalidEntity : resolveEffectiveType(evaluation, returned.type);
}

private bool isGenericTypeParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	auto store = evaluation.store;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, typeEntity);
	if (parent is null || doir.core.types.shapeOf(*store, parent.parent) != doir.core.types.Shape.function_) return false;
	const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typeEntity);
	if (written is null) return false;
	immutable target = doir.core.types.through(*store, written.type);
	return target == doir.core.resolution.builtinNamed(evaluation, "type")
		|| target == doir.core.resolution.builtinNamed(evaluation, "deduced_type");
}

private bool isDeducedParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId paramEntity, ecrs.registry.EntityId deducedBuiltin) {
	if (deducedBuiltin == ecrs.registry.invalidEntity) return false;
	const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, paramEntity);
	return written !is null && doir.core.types.through(*evaluation.store, written.type) == deducedBuiltin;
}

private bool functionTypeHasGenericParams(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId functionType) {
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, functionType);
	if (inputs is null) return false;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	immutable deducedBuiltin = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	foreach (parameter; fp.dynarray.slice(inputs.related)) {
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, parameter);
		if (written is null) continue;
		immutable resolved = doir.core.types.through(*evaluation.store, written.type);
		if (resolved == typeBuiltin || resolved == deducedBuiltin) return true;
	}
	return false;
}

private bool calleeNeedsSpecializationCheck(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee);
	if (typed is null) return false;
	return functionTypeHasGenericParams(evaluation, doir.core.types.through(*evaluation.store, typed.type));
}

private bool isBlockValueEntity(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) return false;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
	if (typed is null || evaluation.strings is null) return false;
	immutable typeEntity = doir.core.types.through(*store, typed.type);
	if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(*store, typeEntity)) return false;
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, typeEntity);
	return named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "block";
}

private bool isPerExecutionStdOp(const(char)[] path) {
	return fp.string.startsWith(path, "stack.") || fp.string.startsWith(path, "os.")
		|| (fp.string.startsWith(path, "variadic.") && path != "variadic.available")
		|| (fp.string.startsWith(path, "pointers.") && path != "pointers.null");
}

private bool isInsideSubtree(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId root) {
	if (entity == root) return true;
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 4) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
		if (cursor == root) return true;
	}
	return false;
}

private bool containsEntity(const(ecrs.registry.EntityId)[] items, ecrs.registry.EntityId target) {
	foreach (item; items)
		if (item == target) return true;
	return false;
}

private bool hasFrameBinding(ref const ProbeFrame frame, ecrs.registry.EntityId entity) {
	foreach (ref item; fp.dynarray.slice(frame.bound))
		if (item.entity == entity) return true;
	return false;
}

private size_t mixHash(size_t seed, size_t value) {
	return cast(size_t) ((cast(ulong) seed * 1_099_511_628_211UL) ^ cast(ulong) value);
}

private bool copyStates(ref fp.dynarray.DynamicArray!(doir.core.evaluation.State) destination, const(doir.core.evaluation.State)[] source) {
	if (source.length == 0) return true;
	if (!fp.dynarray.reserve(destination, source.length)) return false;
	foreach (item; source)
		if (!fp.dynarray.pushBack(destination, item)) return false;
	return true;
}

private bool copyLayouts(ref fp.dynarray.DynamicArray!(doir.core.evaluation.CachedLayout) destination, const(doir.core.evaluation.CachedLayout)[] source) {
	if (source.length == 0) return true;
	if (!fp.dynarray.reserve(destination, source.length)) return false;
	foreach (ref item; source)
		if (!fp.dynarray.pushBack(destination, item)) return false;
	return true;
}

private void restoreSandboxStates(ref SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation) {
	const saved = fp.dynarray.slice(sandbox.savedStates);
	auto current = fp.dynarray.slice(evaluation.states);
	immutable slotsPerEntity = doir.core.evaluation.questionCount;
	const created = fp.dynarray.slice(sandbox.createdEntities);
	foreach (slotIndex; 0 .. current.length) {
		immutable entity = cast(ecrs.registry.EntityId) (slotIndex / slotsPerEntity);
		immutable savedState = slotIndex < saved.length ? saved[slotIndex] : doir.core.evaluation.State.unasked;
		immutable isLocal = containsEntity(created, entity) || isInsideSubtree(*evaluation.store, entity, sandbox.probeRoot);
		if (isLocal || current[slotIndex] == doir.core.evaluation.State.failed)
			current[slotIndex] = savedState;
	}
}

private void restoreSandboxLayouts(ref SandboxState sandbox, ref doir.core.evaluation.Evaluation evaluation) {
	const saved = fp.dynarray.slice(sandbox.savedLayouts);
	auto current = fp.dynarray.slice(evaluation.layouts);
	foreach (entityIndex; 0 .. current.length)
		current[entityIndex] = entityIndex < saved.length ? saved[entityIndex] : doir.core.evaluation.CachedLayout.init;
	if (current.length > saved.length)
		cast(void) fp.dynarray.removeLast(evaluation.layouts, current.length - saved.length);
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	private enum probeBuiltinText = "type : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\nblock : type = {}\nvoid : type = {}\n_ : type = {}\n"
		~ "compiler : namespace = {\n\tentity : type = {}\n\tbase_type : type\n\tsigned_base_type : type\n\tfloat_base_type : type\n\tpointer : type\n\talways_comptime : type\n"
		~ "\t%1b : u64 = 1\n\t%8b : u64 = 8\n\t%64b : u64 = 64\n\tbit : type = base_type(%1b, %1b)\n\tbyte : type = base_type(%8b, %8b)\n\tu64 : type = base_type(%64b, %64b)\n"
		~ "\treturn : (T: deduced type, value: T) -> T\n\tblock_result : (T: deduced type, value: T) -> T\n\tcompiles_t : type = (probe: block) -> bit\n\t_ : type = always_comptime(compiles_t)\n\tcompiles : compiles_t\n}\n";

	private enum probeStdText = "%1 : std.u64 = 1\n%8 : std.u64 = 8\n%64 : std.u64 = 64\n"
		~ "std : namespace = {\n\tu1 : type = compiler.base_type(%1, %1)\n\tu8 : type = compiler.base_type(%8, %8)\n\tu64 : type = compiler.base_type(%64, %64)\n\tf64 : type = compiler.float_base_type(%64, %64)\n\tnull_terminated_string : type = compiler.pointer(u8)\n"
		~ "\treturn : (T: deduced type, value: T) -> T\n\tblock_result : (T: deduced type, value: T) -> T\n\tif : (condition: u1, then: block, else: block) -> _\n"
		~ "\tcompiles_t : type = (probe: block) -> u1\n\t_ : type = compiler.always_comptime(compiles_t)\n\tcompiles : compiles_t\n"
		~ "\tdiagnostics : namespace = {\n\t\tassert : (condition: u1, message: null_terminated_string)\n\t}\n"
		~ "\tbitwise_and : (T: deduced type, a: T, b: T) -> T\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t}\n"
		~ "\tfloat : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t}\n}\n";

	private struct ProbeFixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId root;
	}

	private void setUpProbe(ref ProbeFixture fixture, const(char)[] source) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		const parsedRoot = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, source);
		assert(!parsedRoot.isNull, "parse probe source");
		assert(parsedRoot.get.errors == 0, "probe source has zero syntax errors");
		fixture.root = parsedRoot.get.root;
		const parsedStd = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, probeStdText);
		assert(!parsedStd.isNull, "parse probe std");
		assert(parsedStd.get.errors == 0, "probe std has zero syntax errors");
		const parsedBuiltin = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, probeBuiltinText);
		assert(!parsedBuiltin.isNull, "parse probe builtin");
		assert(parsedBuiltin.get.errors == 0, "probe builtin has zero syntax errors");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "add program level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, parsedStd.get.root), "add std level");
		assert(doir.core.evaluation.addLevel(fixture.evaluation, parsedBuiltin.get.root), "add builtin level");
		assert(doir.core.evaluation.evaluateFile!((ref activeEvaluation, declaration) => doir.core.semantics.evaluate(activeEvaluation, declaration, null))(fixture.evaluation, fixture.root), "evaluate probe fixture");
	}

	private void tearDownProbe(ref ProbeFixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	@system unittest {
		// Valid, failing, domain-mismatch, assert-failing, and nested compiles probes fold cleanly with zero leaked diagnostics.
		enum source = "Pair : type = { a : std.u64 ; b : std.u64 ; }\n"
			~ "p_ok : block = { x : std.u64 = 10 ; y : std.u64 = 20 ; s : std.u64 = std.integer.add(x, y) ; }\n"
			~ "p_undef : block = { x : std.u64 = no_such_symbol ; }\n"
			~ "p_lit : block = { x : std.u8 = 999 ; }\n"
			~ "p_mismatch : block = { a : std.u64 = 1 ; b : std.f64 = 2.0 ; s : std.u64 = std.integer.add(a, b) ; }\n"
			~ "p_kind : block = { a : std.f64 = 1.0 ; b : std.f64 = 2.0 ; s : std.f64 = std.integer.add(a, b) ; }\n"
			~ "p_assert : block = { z : std.u1 = 0 ; m : std.null_terminated_string = \"nope\" ; _ : void = std.diagnostics.assert(z, m) ; }\n"
			~ "p_div0 : block = { a : std.u64 = 10 ; b : std.u64 = 0 ; c : std.u64 = std.integer.divide(a, b) ; }\n"
			~ "p_nested : block = { inner : block = { bad : std.u8 = 300 ; } ; r : std.u1 = std.compiles(inner) ; msg : std.null_terminated_string = \"nested\" ; _ : void = std.diagnostics.assert(r, msg) ; }\n"
			~ "r_ok : std.u1 = std.compiles(p_ok)\n"
			~ "r_undef : std.u1 = std.compiles(p_undef)\n"
			~ "r_lit : std.u1 = std.compiles(p_lit)\n"
			~ "r_mismatch : std.u1 = std.compiles(p_mismatch)\n"
			~ "r_kind : std.u1 = std.compiles(p_kind)\n"
			~ "r_assert : std.u1 = std.compiles(p_assert)\n"
			~ "r_div0 : std.u1 = std.compiles(p_div0)\n"
			~ "r_nested : std.u1 = std.compiles(p_nested)\n"
			~ "r_compiler : compiler.bit = compiler.compiles(p_ok)\n";

		ProbeFixture fixture;
		setUpProbe(fixture, source);
		scope(exit) tearDownProbe(fixture);

		assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "compiles probes leak zero diagnostics");
		assert(!fixture.evaluation.poisoned, "compiles probes never poison evaluation");

		const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related);
		immutable ulong[9] expected = [1, 0, 0, 0, 0, 0, 0, 0, 1];
		foreach (index, want; expected) {
			const answer = doir.core.folding.valueOf(fixture.evaluation, entries[9 + index]);
			assert(!answer.isNull, "compiles result folded");
			assert(answer.get.kind == doir.core.components.semantics.ComptimeKind.integer, "compiles result is integer");
			assert(answer.get.bits == want, "compiles result matches expected 0/1");
		}
	}

	@system unittest {
		// Compiles probes inside comptime generic functions evaluate per specialization and splice std.if cleanly.
		enum source = "Pair : type = { a : std.u64 ; b : std.u64 ; }\n"
			~ "can_int_add_t : type = (T: type) -> std.u1\n"
			~ "can_int_add : can_int_add_t = {\n"
			~ "\tp : block = {\n"
			~ "\t\ta : T = 1\n"
			~ "\t\tb : T = 2\n"
			~ "\t\ts : T = std.integer.add(a, b)\n"
			~ "\t}\n"
			~ "\tok : std.u1 = std.compiles(p)\n"
			~ "\t_ : _ = std.return(ok)\n"
			~ "}\n"
			~ "ok_u64 : std.u1 = can_int_add(std.u64)\n"
			~ "ok_f64 : std.u1 = can_int_add(std.f64)\n"
			~ "ok_pair : std.u1 = can_int_add(Pair)\n";

		ProbeFixture fixture;
		setUpProbe(fixture, source);
		scope(exit) tearDownProbe(fixture);

		assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "generic compiles probes leak zero diagnostics");
		const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related);
		const u64Answer = doir.core.folding.valueOf(fixture.evaluation, entries[3]);
		const f64Answer = doir.core.folding.valueOf(fixture.evaluation, entries[4]);
		const pairAnswer = doir.core.folding.valueOf(fixture.evaluation, entries[5]);
		assert(!u64Answer.isNull, "u64 specialization folded");
		assert(u64Answer.get.bits == 1, "u64 supports integer add");
		assert(!f64Answer.isNull, "f64 specialization folded");
		assert(f64Answer.get.bits == 0, "f64 rejects integer literal and integer add");
		assert(!pairAnswer.isNull, "Pair specialization folded");
		assert(pairAnswer.get.bits == 0, "Pair rejects integer literal and integer add");
	}

	@system unittest {
		// Side effects applied to outer types inside a compiles probe (such as compiler.always_comptime and compiler.pointer) roll back completely.
		enum source = "OuterPair : type = { tag : std.u8 ; value : std.u64 ; }\n"
			~ "p_mod : block = {\n"
			~ "\t_ : type = compiler.always_comptime(OuterPair)\n"
			~ "\tp : type = compiler.pointer(OuterPair)\n"
			~ "}\n"
			~ "ok : std.u1 = std.compiles(p_mod)\n";

		ProbeFixture fixture;
		setUpProbe(fixture, source);
		scope(exit) tearDownProbe(fixture);

		assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "modifier rollback probe leaks zero diagnostics");
		const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related);
		const okAnswer = doir.core.folding.valueOf(fixture.evaluation, entries[2]);
		assert(!okAnswer.isNull, "modifier probe folded");
		assert(okAnswer.get.bits == 1, "modifier probe succeeds");
		immutable flags = doir.core.types.flagsAt(fixture.evaluation, entries[0], doir.core.positions.end);
		assert((flags & doir.core.components.ast.Flags.AlwaysComptime) == 0, "OuterPair always_comptime flag rolled back");
		const layout = doir.core.types.layoutOf(fixture.evaluation, entries[0]);
		assert(!layout.isNull, "OuterPair layout computed");
		assert(layout.get.size == 128, "OuterPair layout intact (128 bits)");
	}
}
