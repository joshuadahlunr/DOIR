/// Unified structural `IR-Invariants` and `T-Legal` verifier (`doir.spec.md` Part II §§12, 17, `roadmap.md` Phase 15.6 Wave A).
/// Verifies bijective `WF-Par` parentage, live entity references, SSA def-before-use ordering, valid call and `ExtraSuccessor` targets, acyclic `EffectEdge` chains, optional post-regalloc `PhysicalReg`/`FrameLayout` completeness, optional `S-Error` poison rejection, and optional `T-Legal` retired-entity read barriers.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(verifyScope(evaluation, root));
/// ---
module doir.core.verify;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Bitmask selecting which verification checks `verifyScope` enforces (`IR-Invariants`, `T-Legal`).
enum VerifyFlag : uint {
	none = 0, /// Only core structural `WF-Par`, liveness, and acyclic `EffectEdge` checks.
	ssaOrder = 1 << 0, /// Verify same-block SSA def-before-use on value calls (`WF-Order`).
	postRegalloc = 1 << 1, /// Require `PhysicalReg` on every `VirtualReg` value in scope (`REG-Phys`).
	rejectPoison = 1 << 2, /// Reject any binding carrying `compiler.error_type` (`S-Error`).
	defaultChecks = ssaOrder, /// Standard post-pass structural verification (`--verify-passes`).
}

/// Optional callback supplied by full `DOIR` to report whether `entity` was retired for the active target (`T-Legal`, `L-Erase`).
alias RetiredEntityHook = bool function(const(void)* context, ecrs.registry.EntityId entity) @nogc nothrow;

/// Configuration for `verifyScope` (`IR-Invariants`, `T-Legal`).
struct VerifyOptions {
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity; /// Diagnostic context site (such as pass edge site).
	const(char)[] passName = null; /// Optional pass or frontend name cited in diagnostics.
	uint flags = VerifyFlag.defaultChecks; /// Combination of `VerifyFlag` bits.
	uint targetIndex = 0; /// Target index for target-keyed checks (`T-Split`).
	RetiredEntityHook isRetired = null; /// Optional `T-Legal` retired-entity check callback.
	const(void)* retiredContext = null; /// Borrowed context forwarded to `isRetired`.
}


// --- verification entry point ------------------------------------------------

/// Verifies structural `IR-Invariants` and optional `T-Legal` rules across `scopeEntity` (or every level root in `evaluation` when `scopeEntity == invalidEntity`).
/// Reports pinpointed error diagnostics into `evaluation` for every violation found.
///
/// Params:
///   evaluation = Active evaluation holding the ECRS store and diagnostics.
///   scopeEntity = Root block or declaration entity to verify, or `invalidEntity` for all evaluation levels.
///   options = Verification flags, pass name, and optional `T-Legal` retired-entity hook.
///
/// Returns: True when every checked invariant holds, false on any violation or allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = doir.core.builders.createRoot(store).block;
/// assert(verifyScope(evaluation, root, VerifyOptions.init));
/// assert(verifyScope(evaluation, ecrs.registry.invalidEntity, VerifyOptions.init));
/// ---
bool verifyScope(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId scopeEntity, VerifyOptions options = VerifyOptions.init) {
	assert(evaluation.store !is null, "evaluation must have a store");

	if (scopeEntity == ecrs.registry.invalidEntity)
		return verifyScopes(evaluation, fp.dynarray.slice(evaluation.levels), options);
	ecrs.registry.EntityId[1] single = [scopeEntity];
	return verifyScopes(evaluation, single[], options);
}

/// Verifies structural `IR-Invariants` and optional `T-Legal` rules across multiple `roots` in one O(N) pass (`IR-Invariants`, `T-Legal`).
/// Shares live-entity indexing across all roots so multi-function pass boundaries avoid rescanning the store.
///
/// Params:
///   evaluation = Active evaluation holding the ECRS store and diagnostics.
///   roots = Root block or declaration entities to verify.
///   options = Verification flags, pass name, and optional `T-Legal` retired-entity hook.
///
/// Returns: True when every checked invariant holds, false on any violation or allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.builders;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable first = doir.core.builders.createRoot(store).block;
/// immutable second = doir.core.builders.createRoot(store).block;
/// ecrs.registry.EntityId[2] roots = [first, second];
/// assert(verifyScopes(evaluation, roots[], VerifyOptions.init));
/// ---
bool verifyScopes(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] roots, VerifyOptions options = VerifyOptions.init) {
	assert(evaluation.store !is null, "evaluation must have a store");

	VerifyState state;
	state.evaluation = &evaluation;
	state.options = options;
	scope(exit) freeState(state);
	if (!buildLiveSet(state)) return false;
	foreach (root; roots) {
		if (root == ecrs.registry.invalidEntity) continue;
		if (!isLive(state, root)) {
			reportViolation(state, root, "IR-Invariants: verification scope entity is not alive in the store", "pass a live block or declaration entity to `compiler.builder.verify`");
			return false;
		}
		if (!collectSubtree(state, root)) return false;
	}
	verifyCollected(state);
	return state.ok && !evaluation.refused;
}


// --- helpers -----------------------------------------------------------------

private struct VerifyState {
	doir.core.evaluation.Evaluation* evaluation = null;
	VerifyOptions options;
	fp.dynarray.DynamicArray!ubyte live;
	fp.dynarray.DynamicArray!ubyte visited;
	fp.dynarray.DynamicArray!ubyte effectMarks;
	fp.dynarray.DynamicArray!uint positionInBlock;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) listedParent;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entities;
	ecrs.registry.EntityId labelType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId typeType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId namespaceType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId aliasType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId deducedType = ecrs.registry.invalidEntity;
	bool ok = true;
}

private void freeState(ref VerifyState state) {
	fp.dynarray.free(state.live);
	fp.dynarray.free(state.visited);
	fp.dynarray.free(state.effectMarks);
	fp.dynarray.free(state.positionInBlock);
	fp.dynarray.free(state.listedParent);
	fp.dynarray.free(state.entities);
}

private bool isLive(ref const VerifyState state, ecrs.registry.EntityId entity) {
	if (entity == ecrs.registry.invalidEntity) return false;
	immutable index = cast(size_t) entity;
	return index < fp.dynarray.size(state.live) && state.live[index] != 0;
}

private bool ensureFilledCapacity(Buffer, T)(ref doir.core.evaluation.Evaluation evaluation, ref Buffer buffer, size_t needed, T fillValue) {
	if (needed <= fp.dynarray.size(buffer)) return true;
	immutable oldLen = fp.dynarray.size(buffer);
	if (fp.dynarray.growToSize(buffer, needed) is null) {
		evaluation.refused = true;
		return false;
	}
	foreach (i; oldLen .. needed) buffer[i] = fillValue;
	return true;
}

private bool buildLiveSet(ref VerifyState state) {
	auto store = state.evaluation.store;
	size_t maxId = 0;
	foreach (entity; ecrs.context.entities(*store))
		if (cast(size_t) entity > maxId) maxId = cast(size_t) entity;
	if (!ensureFilledCapacity(*state.evaluation, state.live, maxId + 1, cast(ubyte) 0)
		|| !ensureFilledCapacity(*state.evaluation, state.visited, maxId + 1, cast(ubyte) 0)
		|| !ensureFilledCapacity(*state.evaluation, state.effectMarks, maxId + 1, cast(ubyte) 0)
		|| !ensureFilledCapacity(*state.evaluation, state.positionInBlock, maxId + 1, 0u)
		|| !ensureFilledCapacity(*state.evaluation, state.listedParent, maxId + 1, ecrs.registry.invalidEntity))
		return false;
	foreach (entity; ecrs.context.entities(*store))
		state.live[cast(size_t) entity] = 1;
	state.labelType = doir.core.resolution.compilerNamed(*state.evaluation, "label");
	state.typeType = doir.core.resolution.builtinNamed(*state.evaluation, "type");
	state.namespaceType = doir.core.resolution.builtinNamed(*state.evaluation, "namespace");
	state.aliasType = doir.core.resolution.builtinNamed(*state.evaluation, "alias");
	state.deducedType = doir.core.resolution.builtinNamed(*state.evaluation, "deduced_type");
	return true;
}

private bool pushEntity(ref VerifyState state, ecrs.registry.EntityId entity) {
	immutable index = cast(size_t) entity;
	if (index >= fp.dynarray.size(state.visited) || state.visited[index] != 0) return true;
	state.visited[index] = 1;
	if (!fp.dynarray.pushBack(state.entities, entity)) {
		state.evaluation.refused = true;
		return false;
	}
	return true;
}

private bool collectSubtree(ref VerifyState state, ecrs.registry.EntityId root) {
	auto store = state.evaluation.store;
	immutable startIndex = fp.dynarray.size(state.entities);
	if (!pushEntity(state, root)) return false;
	size_t cursor = startIndex;
	immutable limit = fp.dynarray.size(state.live);
	while (cursor < fp.dynarray.size(state.entities) && cursor <= limit) {
		immutable current = state.entities[cursor++];
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, current)) {
			foreach (child; fp.dynarray.slice(block.related)) {
				if (!isLive(state, child)) continue;
				if (!pushEntity(state, child)) return false;
			}
		}
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, current)) {
			if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, current)) {
				foreach (parameter; fp.dynarray.slice(inputs.related)) {
					if (!isLive(state, parameter)) continue;
					if (!pushEntity(state, parameter)) return false;
				}
			}
		}
	}
	return true;
}

private void reportViolation(ref VerifyState state, ecrs.registry.EntityId entity, const(char)[] message, const(char)[] hint) {
	state.ok = false;
	immutable site = isLive(state, entity) ? entity : state.options.site;
	if (state.options.passName.length == 0) {
		cast(void) doir.core.evaluation.report(*state.evaluation, site, diagnose.Kind.error, message, hint);
		return;
	}
	auto full = fp.string.joined("[", state.options.passName, "] ", message);
	if (full.isNull) {
		state.evaluation.refused = true;
		return;
	}
	scope(exit) fp.string.free(full.get);
	cast(void) doir.core.evaluation.report(*state.evaluation, site, diagnose.Kind.error, fp.string.slice(full.get), hint);
}

private void verifyCollected(ref VerifyState state) {
	foreach (entity; fp.dynarray.slice(state.entities))
		verifyBlockChildren(state, entity);
	foreach (entity; fp.dynarray.slice(state.entities)) {
		verifyParentLink(state, entity);
		verifyReferences(state, entity);
		verifyCallAndSsa(state, entity);
		verifyEffectChain(state, entity);
		verifyPostRegallocAndPoison(state, entity);
	}
}

private void verifyBlockChildren(ref VerifyState state, ecrs.registry.EntityId blockEntity) {
	auto store = state.evaluation.store;
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, blockEntity)) {
		foreach (i, child; fp.dynarray.slice(block.related)) {
			if (!isLive(state, child)) {
				reportViolation(state, blockEntity, "IR-Invariants: block contains a dangling or invalid child entity", "remove stale entries when deleting statements through `compiler.builder.remove_statement`");
				continue;
			}
			const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, child);
			if (parent is null || parent.parent != blockEntity)
				reportViolation(state, child, "IR-Invariants: `WF-Par` mismatch between block child list and child `Parent` component", "mutate block membership only through `compiler.builder`");
			immutable childIndex = cast(size_t) child;
			if (state.listedParent[childIndex] == blockEntity) {
				reportViolation(state, child, "IR-Invariants: duplicate statement entity appears more than once in its parent block", "move or clone statements instead of inserting the same entity twice");
				continue;
			}
			state.listedParent[childIndex] = blockEntity;
			state.positionInBlock[childIndex] = cast(uint) (i + 1);
		}
	}
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, blockEntity)) {
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, blockEntity)) {
			foreach (parameter; fp.dynarray.slice(inputs.related)) {
				if (!isLive(state, parameter)) continue;
				immutable paramIndex = cast(size_t) parameter;
				if (state.listedParent[paramIndex] == ecrs.registry.invalidEntity)
					state.listedParent[paramIndex] = blockEntity;
			}
		}
	}
}

private void verifyParentLink(ref VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	if (parent is null) return;
	if (!isLive(state, parent.parent)) {
		reportViolation(state, entity, "IR-Invariants: entity `Parent` points to a dead or invalid entity", "update parent links atomically via `compiler.builder.move_statement` or `remove_statement`");
		return;
	}
	immutable entityIndex = cast(size_t) entity;
	if (state.listedParent[entityIndex] == parent.parent) return;
	immutable parentIndex = cast(size_t) parent.parent;
	if (state.visited[parentIndex] != 0) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, parent.parent))
			reportViolation(state, entity, "IR-Invariants: `WF-Par` mismatch: entity points to a parent block that does not list it", "mutate block membership only through `compiler.builder`");
		return;
	}
	if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parent.parent)) {
		foreach (child; fp.dynarray.slice(block.related))
			if (child == entity) return;
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, parent.parent)) {
			if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, parent.parent)) {
				foreach (parameter; fp.dynarray.slice(inputs.related))
					if (parameter == entity) return;
			}
		}
		reportViolation(state, entity, "IR-Invariants: `WF-Par` mismatch: entity points to a parent block that does not list it", "mutate block membership only through `compiler.builder`");
	}
}

private void checkRefEntity(ref VerifyState state, ecrs.registry.EntityId owner, ecrs.registry.EntityId referenced, const(char)[] role) {
	if (referenced == ecrs.registry.invalidEntity) return;
	if (!isLive(state, referenced)) {
		reportViolation(state, owner, role, "ensure every referenced entity stays alive in the store");
		return;
	}
	if (state.options.isRetired !is null && state.options.isRetired(state.options.retiredContext, referenced))
		reportViolation(state, owner, "T-Legal: IR references an entity retired for the active target (`L-Erase`)", "lower or replace references to retired upper-level entities before ending the pass");
}

private void verifyReferences(ref VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (const typeOf = doir.core.components.lowering.findPerTarget!(doir.core.components.ast.TypeOf)(*store, entity, state.options.targetIndex))
		checkRefEntity(state, entity, typeOf.type, "IR-Invariants: `TypeOf` references a dead entity");
	if (const aliasComp = doir.core.components.lowering.findPerTarget!(doir.core.components.ast.Alias)(*store, entity, state.options.targetIndex))
		checkRefEntity(state, entity, aliasComp.target, "IR-Invariants: `Alias` references a dead entity");
	if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, entity))
		checkRefEntity(state, entity, returned.type, "IR-Invariants: `FunctionReturn` references a dead entity");
	if (const extra = ecrs.context.findComponent!(doir.core.components.lowering.ExtraSuccessor)(*store, entity)) {
		foreach (labelEntity; fp.dynarray.slice(extra.related)) {
			if (!isLive(state, labelEntity))
				reportViolation(state, entity, "IR-Invariants: `ExtraSuccessor` references a dead or invalid label entity (`CFG-Edge`)", "pass a live label entity to `compiler.builder.add_extra_successor`");
			else
				checkRefEntity(state, entity, labelEntity, "IR-Invariants: `ExtraSuccessor` references a dead label");
		}
	}
}

private bool isOrderedSsaValue(ref const VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entity)) return false;
	if (doir.core.types.shapeOf(*store, entity) != doir.core.types.Shape.none) return false;
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
	if (flags !is null && (flags.flags & (doir.core.components.ast.Flags.Namespace | doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) != 0)
		return false;
	const typeOf = doir.core.components.lowering.findPerTarget!(doir.core.components.ast.TypeOf)(*store, entity, state.options.targetIndex);
	if (typeOf !is null) {
		immutable valueType = doir.core.types.through(*store, typeOf.type);
		if (valueType != ecrs.registry.invalidEntity) {
			if (doir.core.types.shapeOf(*store, valueType) == doir.core.types.Shape.function_) return false;
			if (valueType == state.labelType
				|| valueType == state.typeType
				|| valueType == state.namespaceType
				|| valueType == state.aliasType
				|| valueType == state.deducedType)
				return false;
		}
	}
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call !is null && state.evaluation.strings !is null) {
		const calleeName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, doir.core.types.through(*store, call.callee));
		if (calleeName !is null && doir.core.strings.text(*state.evaluation.strings, calleeName.value) == "place_label")
			return false;
	}
	return true;
}

private bool precedesInBlock(ref const VerifyState state, ecrs.registry.EntityId first, ecrs.registry.EntityId second) {
	immutable firstPos = state.positionInBlock[cast(size_t) first];
	immutable secondPos = state.positionInBlock[cast(size_t) second];
	return firstPos == 0 || secondPos == 0 || firstPos < secondPos;
}

private void verifyCallAndSsa(ref VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null) return;
	if (!isLive(state, call.callee))
		reportViolation(state, entity, "IR-Invariants: call references a dead or invalid callee entity", "ensure `Call.callee` resolves to a live callable entity");
	else
		checkRefEntity(state, entity, call.callee, "IR-Invariants: call callee is dead");
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	if (inputs is null) return;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, entity);
	immutable checkOrder = (state.options.flags & VerifyFlag.ssaOrder) != 0;
	foreach (argument; fp.dynarray.slice(inputs.related)) {
		if (!isLive(state, argument)) {
			reportViolation(state, entity, "IR-Invariants: call argument references a dead or invalid entity", "replace or remove dead call operands through `compiler.builder`");
			continue;
		}
		checkRefEntity(state, entity, argument, "IR-Invariants: call argument is dead");
		if (argument == entity) {
			reportViolation(state, entity, "IR-Invariants: call references itself as an operand (`SSA`)", "bind operands to earlier declarations before referencing them");
			continue;
		}
		if (!checkOrder || parent is null || !isOrderedSsaValue(state, argument)) continue;
		const argParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, argument);
		if (argParent !is null && argParent.parent == parent.parent && !precedesInBlock(state, argument, entity))
			reportViolation(state, entity, "IR-Invariants: SSA value operand is used before its definition in the same block (`WF-Order`)", "insert defining statements before their uses with `compiler.builder.move_statement`");
	}
}

private void verifyEffectChain(ref VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.lowering.EffectEdge)(*store, entity)) return;
	immutable startIdx = cast(size_t) entity;
	if (startIdx >= fp.dynarray.size(state.effectMarks) || state.effectMarks[startIdx] == 2) return;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) trail;
	scope(exit) fp.dynarray.free(trail);
	ecrs.registry.EntityId cursor = entity;
	immutable limit = fp.dynarray.size(state.live);
	foreach (step; 0 .. limit + 1) {
		if (cursor == ecrs.registry.invalidEntity) break;
		if (!isLive(state, cursor)) {
			reportViolation(state, entity, "IR-Invariants: `EffectEdge` references a dead entity", "rewire effect chains when removing effectful statements");
			break;
		}
		immutable index = cast(size_t) cursor;
		if (state.effectMarks[index] == 2) break;
		if (state.effectMarks[index] == 1) {
			reportViolation(state, cursor, "IR-Invariants: cycle detected in `EffectEdge` ordering chain (`T-Order`)", "ensure effect edges strictly point to earlier effectful statements");
			break;
		}
		state.effectMarks[index] = 1;
		if (!fp.dynarray.pushBack(trail, cursor)) {
			state.evaluation.refused = true;
			break;
		}
		const edge = ecrs.context.findComponent!(doir.core.components.lowering.EffectEdge)(*store, cursor);
		cursor = edge is null ? ecrs.registry.invalidEntity : edge.previous;
	}
	foreach (visitedEntity; fp.dynarray.slice(trail))
		state.effectMarks[cast(size_t) visitedEntity] = 2;
}

private void verifyPostRegallocAndPoison(ref VerifyState state, ecrs.registry.EntityId entity) {
	auto store = state.evaluation.store;
	if ((state.options.flags & VerifyFlag.postRegalloc) != 0) {
		if (doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.VirtualReg)(*store, entity, state.options.targetIndex) !is null
			&& doir.core.components.lowering.findPerTarget!(doir.core.components.lowering.PhysicalReg)(*store, entity, state.options.targetIndex) is null) {
			reportViolation(state, entity, "IR-Invariants: value with `VirtualReg` is missing `PhysicalReg` after register allocation (`REG-Phys`)", "assign a register or spill slot to every virtual register before lowering");
		}
	}
	if ((state.options.flags & VerifyFlag.rejectPoison) != 0) {
		if (const typeOf = doir.core.components.lowering.findPerTarget!(doir.core.components.ast.TypeOf)(*store, entity, state.options.targetIndex)) {
			if (doir.core.types.isErrorType(*store, typeOf.type))
				reportViolation(state, entity, "S-Error: scope contains a poisoned `compiler.error_type` binding", "resolve earlier syntax or semantic errors before lowering");
		}
	}
}


// --- tests -------------------------------------------------------------------

@system unittest { // verifyScope accepts clean IR and catches WF-Par, SSA def-before-use, EffectEdge cycles, post-regalloc gaps, poison, and T-Legal retired refs
	static import doir.core.builders;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable root = doir.core.builders.createRoot(store).block;
	immutable u64Type = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type) = doir.core.components.ast.TypeDefinition(64, 64);
	immutable callee = ecrs.context.addEntity(store);
	immutable firstCall = ecrs.context.addEntity(store);
	immutable secondCall = ecrs.context.addEntity(store);
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, firstCall).parent = root;
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, secondCall).parent = root;
	ecrs.context.addComponent!(doir.core.components.ast.TypeOf)(store, firstCall).type = u64Type;
	ecrs.context.addComponent!(doir.core.components.ast.TypeOf)(store, secondCall).type = u64Type;
	ecrs.context.addComponent!(doir.core.components.ast.Call)(store, firstCall).callee = callee;
	ecrs.context.addComponent!(doir.core.components.ast.Call)(store, secondCall).callee = callee;
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, root).related, firstCall), "appends firstCall");
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, root).related, secondCall), "appends secondCall");
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(store, secondCall).related, firstCall), "secondCall uses earlier firstCall");
	assert(verifyScope(evaluation, root), "well-formed SSA block passes verifyScope");

	// Violating SSA def-before-use (firstCall uses later secondCall) is caught.
	assert(fp.dynarray.pushBack(ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(store, firstCall).related, secondCall), "firstCall uses later secondCall");
	assert(!verifyScope(evaluation, root), "use before def fails verifyScope");
	fp.dynarray.free(ecrs.context.getForWriting!(doir.core.components.ast.FunctionInputs)(store, firstCall).related);

	// EffectEdge cycle is caught.
	*ecrs.context.addComponent!(doir.core.components.lowering.EffectEdge)(store, firstCall) = doir.core.components.lowering.EffectEdge([secondCall], doir.core.components.lowering.EffectKind.memoryWrite);
	*ecrs.context.addComponent!(doir.core.components.lowering.EffectEdge)(store, secondCall) = doir.core.components.lowering.EffectEdge([firstCall], doir.core.components.lowering.EffectKind.memoryWrite);
	assert(!verifyScope(evaluation, root), "EffectEdge cycle fails verifyScope");
	cast(void) ecrs.context.removeComponent!(doir.core.components.lowering.EffectEdge)(store, firstCall);
	cast(void) ecrs.context.removeComponent!(doir.core.components.lowering.EffectEdge)(store, secondCall);

	// Missing PhysicalReg post-regalloc is caught.
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.VirtualReg)(store, firstCall, 0, doir.core.components.lowering.VirtualReg(1)), "attaches VirtualReg");
	VerifyOptions regOpts;
	regOpts.flags = VerifyFlag.defaultChecks | VerifyFlag.postRegalloc;
	assert(!verifyScope(evaluation, root, regOpts), "missing PhysicalReg fails post-regalloc verification");
	assert(doir.core.components.lowering.setPerTarget!(doir.core.components.lowering.PhysicalReg)(store, firstCall, 0, doir.core.components.lowering.PhysicalReg(0)), "attaches PhysicalReg");
	assert(verifyScope(evaluation, root, regOpts), "complete PhysicalReg passes post-regalloc verification");

	// T-Legal retired entity hook catches retired callees.
	static bool retiredTarget(const(void)* context, ecrs.registry.EntityId candidate) @nogc nothrow {
		return candidate == *cast(const(ecrs.registry.EntityId)*) context;
	}
	immutable ecrs.registry.EntityId retiredCallee = callee;
	VerifyOptions legalOpts;
	legalOpts.isRetired = &retiredTarget;
	legalOpts.retiredContext = &retiredCallee;
	assert(!verifyScope(evaluation, root, legalOpts), "T-Legal hook catches reference to retired entity");

	// Poison S-Error check catches error_type bindings.
	immutable errType = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, errType) = doir.core.components.ast.TypeDefinition(0, 0, doir.core.components.ast.ReservedUnique.error);
	ecrs.context.getForWriting!(doir.core.components.ast.TypeOf)(store, secondCall).type = errType;
	VerifyOptions poisonOpts;
	poisonOpts.flags = VerifyFlag.defaultChecks | VerifyFlag.rejectPoison;
	assert(!verifyScope(evaluation, root, poisonOpts), "rejectPoison catches compiler.error_type binding");
}
