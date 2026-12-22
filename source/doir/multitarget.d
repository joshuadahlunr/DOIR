/// Multi-target liveness (`T-Live`), target bridges (`T-Bridge`, `T-Order`), bundle isolation (`O-Bundle`), and `T-Split` query-sharing metrics (`roadmap.md` Phase 14).
/// `analyzeLiveness` folds every declaration's `On`/`OnLog` target set with its enclosing scope (`Live(e) = Live(parent(e)) ∩ on(e)`), reporting declarations live on no target.
/// `analyzeBridges` validates every cross-target direct call: rejecting calls across bundled slices (`O-Bundle`), calls whose callee lives on several targets (`T-Bridge`), and calls lacking `compiler_impl.bridges.<peer>.call` or `compiler_impl.export_entry`, while recording resolved `BridgeCall` sites and non-host `ExportedEntry` routines for `doir.emit`.
///
/// Examples:
/// ---
/// MultiTargetPlan plan;
/// scope(exit) free(plan);
/// assert(plan.targetCount == 0);
/// ---
module doir.multitarget;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.emit;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.tower;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// `T-Split` query-sharing metrics for one build (`roadmap.md` Phase 14).
struct TargetStats {
	size_t targetCount = 0; /// Number of targets compiled in this build.
	size_t sharedEvaluatedOnce = 0; /// Declarations in shared levels evaluated once and reused across targets.
	size_t perTargetEvaluated = 0; /// Target-dependent declaration evaluations run per target.
}

/// Effective target liveness mask recorded for one declaration (`T-Live`).
struct LiveEntry {
	mixin ecrs.relation.Relates!"declaration";
	ulong targets = 0; /// Bitmask of target indices in `tower.targets` where `declaration` is live.
}

/// Resolved cross-target direct call (`T-Bridge`).
struct BridgeCall {
	mixin ecrs.relation.Relates!("callSite", "callee", "hook");
	size_t callerTarget = 0; /// Target index in `tower.targets` of the calling target.
	size_t calleeTarget = 0; /// Target index in `tower.targets` of the called target.
}

/// Routine exported across a target boundary through `compiler_impl.export_entry` (`T-Bridge`).
struct ExportedEntry {
	mixin ecrs.relation.Relates!"routine";
	size_t targetIndex = 0; /// Target index in `tower.targets` exporting `routine`.
}

/// Build-wide multi-target liveness, bridge resolution, and non-host export table (`T-Live`, `T-Bridge`, `O-Bundle`).
struct MultiTargetPlan {
	fp.dynarray.DynamicArray!LiveEntry liveness; /// Effective `Live(e)` masks for declarations inside the subject; owned.
	fp.dynarray.DynamicArray!BridgeCall bridges; /// Resolved cross-target call sites; owned.
	fp.dynarray.DynamicArray!ExportedEntry exports; /// Routines exported by targets for cross-target calls; owned.
	ulong allTargetsMask = 0; /// Bitmask covering every target in `tower.targets`.
	size_t targetCount = 0; /// Number of targets in `tower.targets`.
	bool bundled = false; /// True when the tower declares an `O-Bundle`.
}

/// Active-target callback state passed to `doir.core.lowering.threadEffectOrder` and `doir.core.emit.StandaloneHooks.resolveBridgeHook`.
struct BridgeContext {
	const(MultiTargetPlan)* plan = null; /// Borrowed multi-target plan.
	const(ecrs.context.Context)* store = null; /// Borrowed store for `LoweredFrom` lookup.
	size_t activeTarget = 0; /// Target index in `tower.targets` currently being lowered or emitted.
}


// --- lifecycle and queries ---------------------------------------------------

/// Releases every buffer owned by `plan`, leaving it empty.
///
/// Params:
///   plan = Multi-target plan to free.
/// Examples:
/// ---
/// MultiTargetPlan plan;
/// free(plan);
/// assert(plan.liveness.isNull);
/// ---
void free(ref MultiTargetPlan plan) {
	fp.dynarray.free(plan.liveness);
	fp.dynarray.free(plan.bridges);
	fp.dynarray.free(plan.exports);
	plan = MultiTargetPlan.init;
}

/// Returns the effective target bitmask for `declaration` (`T-Live`), defaulting to `plan.allTargetsMask` when `declaration` carries no restriction.
///
/// Params:
///   plan = Populated multi-target plan.
///   declaration = Declaration entity to query.
///
/// Returns: Bitmask of target indices in `tower.targets` where `declaration` is live.
/// Examples:
/// ---
/// static import ecrs.registry;
/// MultiTargetPlan plan;
/// plan.allTargetsMask = 3;
/// assert(liveMaskOf(plan, ecrs.registry.EntityId(1)) == 3);
/// ---
ulong liveMaskOf(ref const MultiTargetPlan plan, ecrs.registry.EntityId declaration) {
	foreach (ref item; fp.dynarray.slice(plan.liveness))
		if (item.declaration == declaration) return item.targets;
	return plan.allTargetsMask;
}

/// Finds the resolved `BridgeCall` for source call entity `callSite` when emitting `callerTarget`, or null if the call stays within `callerTarget`.
///
/// Params:
///   plan = Populated multi-target plan.
///   callSite = Original AST call statement entity.
///   callerTarget = Target index of the caller.
///
/// Returns: Matching `BridgeCall` pointer, or null.
/// Examples:
/// ---
/// static import ecrs.registry;
/// MultiTargetPlan plan;
/// assert(findBridge(plan, ecrs.registry.invalidEntity, 0) is null);
/// ---
const(BridgeCall)* findBridge(ref const MultiTargetPlan plan, ecrs.registry.EntityId callSite, size_t callerTarget) {
	foreach (ref item; fp.dynarray.slice(plan.bridges))
		if (item.callSite == callSite && item.callerTarget == callerTarget) return &item;
	return null;
}

/// Appends every routine exported on `targetIndex` into `outRoutines`; returns false on allocation refusal.
///
/// Params:
///   plan = Populated multi-target plan.
///   targetIndex = Target index in `tower.targets`.
///   outRoutines = Destination array cleared and filled with exported routine entities.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import fp.dynarray;
/// MultiTargetPlan plan;
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) routines;
/// scope(exit) fp.dynarray.free(routines);
/// assert(exportsForTarget(plan, 0, routines));
/// assert(fp.dynarray.size(routines) == 0);
/// ---
bool exportsForTarget(ref const MultiTargetPlan plan, size_t targetIndex, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) outRoutines) {
	fp.dynarray.clear(outRoutines);
	foreach (ref item; fp.dynarray.slice(plan.exports))
		if (item.targetIndex == targetIndex && !fp.dynarray.pushBack(outRoutines, item.routine))
			return false;
	return true;
}

// wrapper: matches `doir.core.lowering.BridgePredicate` callback signature
/// Callback matching `doir.core.lowering.BridgePredicate`: returns true when `callSite` crosses a target boundary from `BridgeContext.activeTarget` (`T-Order`).
///
/// Params:
///   rawContext = Pointer to an active `BridgeContext`.
///   callSite = Source or lowered call statement entity.
///   callee = Resolved callee routine entity.
///
/// Returns: True when `callSite` is a `T-Bridge` call from the active target.
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(!isBridgeCallCallback(null, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// ---
bool isBridgeCallCallback(void* rawContext, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) {
	return resolveBridgeEntry(rawContext, callSite, callee) !is null;
}

/// Callback matching `doir.core.emit.StandaloneHooks.resolveBridgeHook`: returns `compiler_impl.bridges.<peer>.call` for a cross-target call, or `invalidEntity` for same-target calls (`T-Bridge`).
///
/// Params:
///   rawContext = Pointer to an active `BridgeContext`.
///   callSite = Lowered call statement entity.
///   callee = Resolved callee routine entity.
///
/// Returns: Bridge call hook entity, or `ecrs.registry.invalidEntity`.
/// Examples:
/// ---
/// static import ecrs.registry;
/// assert(resolveBridgeHookCallback(null, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId resolveBridgeHookCallback(void* rawContext, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) {
	const entry = resolveBridgeEntry(rawContext, callSite, callee);
	return entry is null ? ecrs.registry.invalidEntity : entry.hook;
}


// --- analysis ----------------------------------------------------------------

/// Computes effective `Live(e)` masks for every declaration inside `subjectRoot` (`T-Live`), reporting unknown targets and declarations whose effective target intersection is empty.
/// Returns false only on allocation refusal; semantic errors are reported to `evaluation`.
///
/// Params:
///   plan = Plan cleared and populated with liveness masks.
///   tower = Finished build tower.
///   evaluation = Active build evaluation receiving `T-Live` diagnostics.
///   subjectRoot = Root entity of the evaluated subject file.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.tower;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.tower.Tower tower;
/// scope(exit) doir.tower.free(tower);
/// MultiTargetPlan plan;
/// scope(exit) free(plan);
/// assert(analyzeLiveness(plan, tower, evaluation, ecrs.context.addEntity(store)));
/// ---
bool analyzeLiveness(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subjectRoot) {
	free(plan);
	plan.targetCount = fp.dynarray.size(tower.targets);
	plan.allTargetsMask = plan.targetCount == 0 ? 0UL : (plan.targetCount >= 64 ? ~0UL : ((1UL << plan.targetCount) - 1UL));
	plan.bundled = tower.bundled;
	if (plan.targetCount == 0 || subjectRoot == ecrs.registry.invalidEntity) return true;
	return walkLivenessBlock(plan, tower, evaluation, subjectRoot, plan.allTargetsMask, ecrs.registry.invalidEntity, 0);
}

/// Validates every direct call in `subjectRoot` against `plan.liveness` (`T-Bridge`, `O-Bundle`), rejecting cross-slice bundle calls, multi-target callees, and missing bridges or `export_entry` hooks, and recording valid `BridgeCall` and `ExportedEntry` items.
/// Returns false only on allocation refusal; diagnostics are reported to `evaluation`.
///
/// Params:
///   plan = Plan previously populated by `analyzeLiveness`.
///   tower = Finished build tower.
///   evaluation = Active build evaluation receiving `T-Bridge` / `O-Bundle` diagnostics.
///   subjectRoot = Root entity of the evaluated subject file.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.tower;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.tower.Tower tower;
/// scope(exit) doir.tower.free(tower);
/// MultiTargetPlan plan;
/// scope(exit) free(plan);
/// assert(analyzeBridges(plan, tower, evaluation, ecrs.context.addEntity(store)));
/// ---
bool analyzeBridges(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subjectRoot) {
	if (plan.targetCount <= 1 || subjectRoot == ecrs.registry.invalidEntity) return true;
	ulong topLevelMask = 0;
	if (evaluation.program == subjectRoot) {
		if (tower.bundled) {
			foreach (sliceLevel; fp.dynarray.slice(tower.bundleSlices)) {
				immutable targetIndex = doir.tower.targetIndexOf(tower, tower.levels[sliceLevel].root);
				if (targetIndex != fp.pointer.notFound && targetIndex < 64) topLevelMask |= 1UL << targetIndex;
			}
		} else if (tower.host < fp.dynarray.size(tower.levels)) {
			immutable hostIndex = doir.tower.targetIndexOf(tower, tower.levels[tower.host].root);
			if (hostIndex != fp.pointer.notFound && hostIndex < 64) topLevelMask = 1UL << hostIndex;
		}
	}
	immutable rootBlock = subjectRoot;
	return walkBridgeBlock(plan, tower, evaluation, rootBlock, topLevelMask, 0, subjectRoot);
}


// --- internal helpers: liveness ----------------------------------------------

private const(BridgeCall)* resolveBridgeEntry(void* rawContext, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee) {
	if (rawContext is null) return null;
	auto context = cast(BridgeContext*) rawContext;
	if (context.plan is null) return null;
	ecrs.registry.EntityId sourceCall = callSite;
	if (context.store !is null && callSite != ecrs.registry.invalidEntity) {
		if (const prov = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*context.store, callSite))
			if (prov.source != ecrs.registry.invalidEntity) sourceCall = prov.source;
	}
	if (const direct = findBridge(*context.plan, sourceCall, context.activeTarget))
		return direct;
	if (callee != ecrs.registry.invalidEntity) {
		foreach (ref item; fp.dynarray.slice(context.plan.bridges))
			if (item.callee == callee && item.callerTarget == context.activeTarget) return &item;
	}
	return null;
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private bool walkLivenessBlock(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ulong parentMask, ecrs.registry.EntityId restrictingParent, size_t depth) {
	if (depth >= doir.core.limits.maxNesting) return true;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return true;
	foreach (declaration; fp.dynarray.slice(entries.related)) {
		bool explicitRestriction;
		explicitRestriction = false;
		ulong ownMask;
		ownMask = plan.allTargetsMask;
		if (!readOwnTargetMask(tower, evaluation, declaration, ownMask, explicitRestriction)) return false;
		immutable effectiveMask = parentMask & ownMask;
		if (explicitRestriction && effectiveMask == 0 && ownMask != 0) {
			if (!reportDeadDeclaration(evaluation, declaration, restrictingParent)) return false;
		}
		if (explicitRestriction || effectiveMask != plan.allTargetsMask) {
			if (!fp.dynarray.pushBack(plan.liveness, LiveEntry([declaration], effectiveMask))) {
				evaluation.refused = true;
				return false;
			}
		}
		immutable nextRestrictor = explicitRestriction ? declaration : restrictingParent;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, declaration)) {
			if (!walkLivenessBlock(plan, tower, evaluation, declaration, effectiveMask, nextRestrictor, depth + 1))
				return false;
		}
	}
	return true;
}

private bool readOwnTargetMask(ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ref ulong outMask, ref bool hasExplicit) {
	auto store = evaluation.store;
	const frozenOn = ecrs.context.findComponent!(doir.core.components.effects.On)(*store, declaration);
	const logOn = ecrs.context.findComponent!(doir.core.components.effects.OnLog)(*store, declaration);
	if (frozenOn is null && logOn is null) return true;
	if (frozenOn !is null && fp.dynarray.size(frozenOn.related) == 0 && (logOn is null || fp.dynarray.size(logOn.entries) == 0))
		return true;
	hasExplicit = true;
	ulong mask = 0;
	if (frozenOn !is null && fp.dynarray.size(frozenOn.related) != 0) {
		foreach (targetEntity; fp.dynarray.slice(frozenOn.related)) {
			if (!addTargetBit(tower, evaluation, declaration, findOnLogSite(logOn, targetEntity, declaration), targetEntity, mask))
				return false;
		}
	} else if (logOn !is null) {
		foreach (ref entry; fp.dynarray.slice(logOn.entries)) {
			immutable targetEntity = entry.effect.related[0];
			immutable site = entry.owner != ecrs.registry.invalidEntity ? entry.owner : declaration;
			if (!addTargetBit(tower, evaluation, declaration, site, targetEntity, mask))
				return false;
		}
	}
	outMask = mask;
	return true;
}

private ecrs.registry.EntityId findOnLogSite(const(doir.core.components.effects.OnLog)* logOn, ecrs.registry.EntityId targetEntity, ecrs.registry.EntityId fallback) {
	if (logOn is null) return fallback;
	foreach (ref entry; fp.dynarray.slice(logOn.entries))
		if (entry.effect.related[0] == targetEntity && entry.owner != ecrs.registry.invalidEntity)
			return entry.owner;
	return fallback;
}

private bool addTargetBit(ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId site, ecrs.registry.EntityId targetEntity, ref ulong mask) {
	immutable resolved = doir.core.types.through(*evaluation.store, targetEntity);
	immutable targetIdx = doir.tower.targetIndexOf(tower, resolved);
	if (targetIdx == fp.pointer.notFound || targetIdx >= 64) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([declaration], "restricted here")];
		return doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "T-Live: `std.targets.compile_for` names a level that is not a target backend in this build", "pass a target level that lowers onto `compiler.levels.builtin`", related[]);
	}
	mask |= 1UL << targetIdx;
	return true;
}

private bool reportDeadDeclaration(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId restrictingParent) {
	if (restrictingParent != ecrs.registry.invalidEntity) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([restrictingParent], "the enclosing declaration is restricted to disjoint target(s) here")];
		return doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "T-Live: this declaration's target restriction leaves it live on no target", "include at least one target shared with its enclosing declaration, or remove the conflicting `std.targets.compile_for`", related[]);
	}
	return doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "T-Live: this declaration is live on no target", "restrict it to at least one target in this build");
}


// --- internal helpers: bridges -----------------------------------------------

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private bool walkBridgeBlock(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ulong callerMask, size_t depth, ecrs.registry.EntityId subjectRoot) {
	if (depth >= doir.core.limits.maxNesting) return true;
	auto store = evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) return true;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		immutable entryType = declaredTypeOf(*store, entry);
		immutable shape = entryType == ecrs.registry.invalidEntity ? doir.core.types.Shape.none : doir.core.types.shapeOf(*store, entryType);
		if (shape == doir.core.types.Shape.function_ && doir.core.evaluation.hasBody(*store, entry)) {
			if (!doir.core.evaluation.ensureBodyHydrated(evaluation, entry)) return false;
			immutable fnMask = liveMaskOf(plan, entry);
			if (fnMask != 0 && !walkBridgeBlock(plan, tower, evaluation, entry, fnMask, depth + 1, subjectRoot))
				return false;
			continue;
		}
		if (entryType == doir.core.resolution.builtinNamed(evaluation, "namespace") && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			immutable nsMask = liveMaskOf(plan, entry);
			if (nsMask != 0 && !walkBridgeBlock(plan, tower, evaluation, entry, nsMask, depth + 1, subjectRoot))
				return false;
			continue;
		}
		if (callerMask != 0 && ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			if (!inspectBridgeCall(plan, tower, evaluation, subjectRoot, entry, callerMask, depth))
				return false;
		} else if (callerMask != 0 && entryType == doir.core.resolution.builtinNamed(evaluation, "block") && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			if (!walkBridgeBlock(plan, tower, evaluation, entry, callerMask, depth + 1, subjectRoot))
				return false;
		}
	}
	return true;
}

// bounded: `doir.core.limits.maxNesting`, via `walkBridgeBlock`
private bool inspectBridgeCall(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId subjectRoot, ecrs.registry.EntityId callSite, ulong callerMask, size_t depth) {
	auto store = evaluation.store;
	if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, callSite)) {
		foreach (argument; fp.dynarray.slice(inputs.related)) {
			const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, argument);
			if (parent !is null && parent.parent == callSite && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, argument)) {
				if (!walkBridgeBlock(plan, tower, evaluation, argument, callerMask, depth + 1, subjectRoot))
					return false;
			}
		}
	}
	if (ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(*store, callSite)) return true;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, callSite).callee);
	if (!isUserFunction(*store, callee) || !isWithin(*store, callee, subjectRoot)) return true;
	immutable calleeMask = liveMaskOf(plan, callee);
	if (calleeMask == 0) return true;
	foreach (callerIdx; 0 .. plan.targetCount) {
		if ((callerMask & (1UL << callerIdx)) == 0) continue;
		if ((calleeMask & (1UL << callerIdx)) != 0) continue;
		if (!resolveCrossTargetCall(plan, tower, evaluation, callSite, callee, callerIdx, calleeMask))
			return false;
	}
	return true;
}

private bool reportJoinedBridgeError(Args...)(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callee, const(char)[] relatedLabel, const(char)[] hint, Args parts) {
	auto message = fp.string.joined(parts);
	if (message.isNull) {
		evaluation.refused = true;
		return false;
	}
	scope(exit) fp.string.free(message.get);
	const doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([callee], relatedLabel)];
	return doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, fp.string.slice(message.get), hint, related[]);
}

private bool resolveCrossTargetCall(ref MultiTargetPlan plan, ref const doir.tower.Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callSite, ecrs.registry.EntityId callee, size_t callerIdx, ulong calleeMask) {
	immutable callerLevel = tower.targets[callerIdx];
	const callerName = doir.tower.targetName(tower, *evaluation.store, *evaluation.strings, callerIdx);
	if (tower.bundled) {
		immutable firstCalleeIdx = firstBitIndex(calleeMask, plan.targetCount);
		const calleeName = firstCalleeIdx < plan.targetCount ? doir.tower.targetName(tower, *evaluation.store, *evaluation.strings, firstCalleeIdx) : "other";
		return reportJoinedBridgeError(evaluation, callSite, callee, "the callee is restricted away from the calling slice", "bundled slices are independent executables; make the callee live on every slice that calls it, or use a cooperating `set_host` build with a target bridge", "O-Bundle: bundled slice `", callerName, "` cannot call a function live only on slice `", calleeName, "`");
	}
	if (popcount64(calleeMask) != 1)
		return reportJoinedBridgeError(evaluation, callSite, callee, "this function is live on more than one target", "restrict the callee to a single target, or make it live on the caller's target as well", "T-Bridge: target `", callerName, "` calls a function that is live on multiple other targets, so the compiler will not pick one");
	immutable calleeIdx = firstBitIndex(calleeMask, plan.targetCount);
	immutable callerRoot = tower.levels[callerLevel].root;
	immutable calleeLevel = tower.targets[calleeIdx];
	immutable calleeRoot = tower.levels[calleeLevel].root;
	const calleeName = doir.tower.targetName(tower, *evaluation.store, *evaluation.strings, calleeIdx);
	immutable bridgeHook = doir.core.emit.findTargetBridgeCall(evaluation, callerRoot, calleeName);
	if (bridgeHook == ecrs.registry.invalidEntity)
		return reportJoinedBridgeError(evaluation, callSite, callee, "the callee lives on the other target", "declare `compiler_impl.bridges.<peer>.call` in the caller's backend, or make the callee live on the caller's target", "T-Bridge: target `", callerName, "` calls a function on target `", calleeName, "`, but `", callerName, "` declares no `compiler_impl.bridges.", calleeName, ".call`");
	immutable exportHook = doir.core.emit.findTargetHook(evaluation, calleeRoot, "export_entry");
	if (exportHook == ecrs.registry.invalidEntity)
		return reportJoinedBridgeError(evaluation, callSite, callee, "the callee must be exported as a cross-target entry", "declare `compiler_impl.export_entry` in the callee's ABI or backend", "T-Bridge: target `", calleeName, "` is called from target `", callerName, "`, but `", calleeName, "` declares no `compiler_impl.export_entry`");
	if (!fp.dynarray.pushBack(plan.bridges, BridgeCall([callSite, callee, bridgeHook], callerIdx, calleeIdx))) {
		evaluation.refused = true;
		return false;
	}
	return recordExportedEntry(plan, evaluation, callee, calleeIdx);
}

private bool recordExportedEntry(ref MultiTargetPlan plan, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId routine, size_t targetIndex) {
	foreach (ref existing; fp.dynarray.slice(plan.exports))
		if (existing.routine == routine && existing.targetIndex == targetIndex) return true;
	if (!fp.dynarray.pushBack(plan.exports, ExportedEntry([routine], targetIndex))) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private ecrs.registry.EntityId declaredTypeOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(store, entity);
	return typed is null ? ecrs.registry.invalidEntity : doir.core.types.through(store, typed.type);
}

private bool isUserFunction(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	if (ecrs.context.hasComponent!(doir.core.components.types.ImportedFrom)(store, entity)) return false;
	if (!doir.core.evaluation.hasBody(store, entity)) return false;
	immutable type = declaredTypeOf(store, entity);
	return type != ecrs.registry.invalidEntity && doir.core.types.shapeOf(store, type) == doir.core.types.Shape.function_;
}

private bool isWithin(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId root) {
	ecrs.registry.EntityId cursor = entity;
	foreach (climb; 0 .. doir.core.limits.maxChain) {
		if (cursor == root) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, cursor);
		if (parent is null) return false;
		cursor = parent.parent;
	}
	return false;
}

private size_t popcount64(ulong value) {
	size_t count = 0;
	while (value != 0) {
		value &= value - 1;
		++count;
	}
	return count;
}

private size_t firstBitIndex(ulong value, size_t limit) {
	foreach (index; 0 .. limit)
		if ((value & (1UL << index)) != 0) return index;
	return limit;
}


// --- tests -------------------------------------------------------------------

@system unittest { // E-Remap invariants and liveness intersection with dead-declaration reporting
	static assert(ecrs.registry.hasRemapEntities!LiveEntry, "LiveEntry must implement remapEntities");
	static assert(ecrs.registry.hasRemapEntities!BridgeCall, "BridgeCall must implement remapEntities");
	static assert(ecrs.registry.hasRemapEntities!ExportedEntry, "ExportedEntry must implement remapEntities");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable builtin = ecrs.context.addEntity(store);
	immutable targetA = ecrs.context.addEntity(store);
	immutable targetB = ecrs.context.addEntity(store);
	immutable subject = ecrs.context.addEntity(store);
	immutable record = ecrs.context.addEntity(store);
	immutable field = ecrs.context.addEntity(store);

	assert(fp.dynarray.pushBack(ecrs.context.addComponent!(doir.core.components.ast.Block)(store, subject).related, record), "subject owns record");
	assert(fp.dynarray.pushBack(ecrs.context.addComponent!(doir.core.components.ast.Block)(store, record).related, field), "record owns field");
	assert(fp.dynarray.pushBack(ecrs.context.addComponent!(doir.core.components.effects.On)(store, record).related, targetA), "record restricted to targetA");
	assert(fp.dynarray.pushBack(ecrs.context.addComponent!(doir.core.components.effects.On)(store, field).related, targetB), "field restricted to targetB");

	doir.tower.Tower tower;
	scope(exit) doir.tower.free(tower);
	assert(fp.dynarray.pushBack(tower.levels, doir.tower.Level([builtin, ecrs.registry.invalidEntity], doir.tower.LevelKind.builtin)), "push builtin level");
	assert(fp.dynarray.pushBack(tower.levels, doir.tower.Level([targetA, ecrs.registry.invalidEntity], doir.tower.LevelKind.namespace, 0, true)), "push targetA level");
	assert(fp.dynarray.pushBack(tower.levels, doir.tower.Level([targetB, ecrs.registry.invalidEntity], doir.tower.LevelKind.namespace, 0, true)), "push targetB level");
	assert(fp.dynarray.pushBack(tower.targets, 1), "register targetA");
	assert(fp.dynarray.pushBack(tower.targets, 2), "register targetB");

	MultiTargetPlan plan;
	scope(exit) free(plan);
	assert(analyzeLiveness(plan, tower, evaluation, subject), "liveness analysis succeeds");
	assert(liveMaskOf(plan, record) == 1UL, "record is live only on targetA");
	assert(liveMaskOf(plan, field) == 0UL, "field intersection is empty");
	assert(fp.dynarray.size(evaluation.diagnostics) == 1, "dead field reported once");
}
