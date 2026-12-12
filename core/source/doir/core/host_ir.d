/// Store inspection and IR-rewriting `HostServices` hooks (`std.meta.ir.*`) for user-defined checks and lowering passes (`L-Bind`, `L-Sema`, `L-Lower`, `M-Freeze`).
/// Every mutation validates level freeze permissions against `Evaluation.rewriteRoot`, uses `Evaluation.createEntity` / `wrote`, and increments `Evaluation.storeMutations` so `until_stable` detects fixed-point convergence.
///
/// Examples:
/// ---
/// static import doir.core.host;
/// static import doir.core.host_names;
/// assert(doir.core.host.find(doir.core.host.table, "meta.ir.is_call", doir.core.host_names.hostRevision) !is null);
/// assert(doir.core.host.find(doir.core.host.table, "meta.ir.create_call", doir.core.host_names.hostRevision) !is null);
/// ---
module doir.core.host_ir;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;

@nogc nothrow:


// --- shared helpers ----------------------------------------------------------

private ref doir.core.evaluation.Evaluation evaluationOf(void* host) @trusted {
	assert(host !is null, "host evaluation pointer is non-null");
	return *cast(doir.core.evaluation.Evaluation*) host;
}

private const(doir.core.components.semantics.Comptime)[] argumentsOf(const(doir.core.components.semantics.Comptime)* arguments, size_t count) @trusted {
	return arguments is null ? null : arguments[0 .. count];
}

private doir.core.host.HookResult answer(doir.core.components.semantics.Comptime* result, doir.core.components.semantics.Comptime value) @trusted {
	*result = value;
	return doir.core.host.HookResult.done;
}

private bool isFrozenIrTarget(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	if (evaluation.readOnlyIr) return true;
	auto store = evaluation.store;
	immutable targetRoot = doir.core.modifiers.rootOf(*store, target);
	if (targetRoot == ecrs.registry.invalidEntity) return false;
	if (evaluation.rewriteRoot != ecrs.registry.invalidEntity) {
		if (targetRoot == evaluation.rewriteRoot) return false;
		immutable rewriteLevel = doir.core.evaluation.levelOf(evaluation, evaluation.rewriteRoot);
		immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
		if (targetLevel == fp.pointer.notFound)
			return ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, targetRoot);
		if (rewriteLevel != fp.pointer.notFound && targetLevel == rewriteLevel) return false;
		return true;
	}
	immutable siteRoot = doir.core.modifiers.rootOf(*store, site);
	if (siteRoot == targetRoot) return false;
	if (ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, targetRoot)) return true;
	if (siteRoot == ecrs.registry.invalidEntity) return false;
	immutable siteLevel = doir.core.evaluation.levelOf(evaluation, siteRoot);
	immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
	return siteLevel != fp.pointer.notFound && targetLevel != fp.pointer.notFound && targetLevel > siteLevel;
}

private bool ensureWritable(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	if (!isFrozenIrTarget(evaluation, site, target)) return true;
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], "target belongs to a frozen or lower level here")];
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot rewrite an IR entity in a frozen or lower level", "only rewrite entities belonging to the active level being lowered", related[]);
	return false;
}

private bool insertIntoBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ecrs.registry.EntityId insertBefore, ecrs.registry.EntityId created) {
	auto store = evaluation.store;
	auto entries = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) return false;
	size_t position = fp.dynarray.size(entries.related);
	if (insertBefore != ecrs.registry.invalidEntity && insertBefore != block) {
		foreach (i, item; fp.dynarray.slice(entries.related)) {
			if (item == insertBefore) {
				position = i;
				break;
			}
		}
	}
	if (!fp.dynarray.pushBack(entries.related, created)) {
		evaluation.refused = true;
		return false;
	}
	auto items = fp.dynarray.slice(entries.related);
	immutable count = items.length;
	for (size_t i = count - 1; i > position; --i)
		items[i] = items[i - 1];
	items[position] = created;
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, block)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

// bounded: `doir.core.limits.maxNesting`, the maximum block nesting depth
private bool rewriteUsesInBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, ecrs.registry.EntityId oldEntity, ecrs.registry.EntityId newEntity, ref ulong replaced, size_t depth) {
	if (depth > doir.core.limits.maxNesting || block == ecrs.registry.invalidEntity) return true;
	auto store = evaluation.store;
	const container = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (container is null) return true;
	immutable count = fp.dynarray.size(container.related);
	foreach (i; 0 .. count) {
		immutable stmt = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related[i];
		if (stmt == oldEntity) continue;
		if (auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*store, stmt)) {
			bool touched = false;
			foreach (ref argument; fp.dynarray.slice(inputs.related)) {
				if (argument == oldEntity) {
					argument = newEntity;
					++replaced;
					touched = true;
				}
			}
			if (touched && !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, stmt)) {
				evaluation.refused = true;
				return false;
			}
		}
		if (auto call = ecrs.context.findForWriting!(doir.core.components.ast.Call)(*store, stmt)) {
			if (call.callee == oldEntity) {
				call.callee = newEntity;
				++replaced;
				if (!doir.core.evaluation.wrote!(doir.core.components.ast.Call)(evaluation, stmt)) {
					evaluation.refused = true;
					return false;
				}
			}
		}
		if (auto aliasComp = ecrs.context.findForWriting!(doir.core.components.ast.Alias)(*store, stmt)) {
			if (aliasComp.target == oldEntity) {
				aliasComp.target = newEntity;
				++replaced;
				if (!doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, stmt)) {
					evaluation.refused = true;
					return false;
				}
			}
		}
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, stmt))
			if (!rewriteUsesInBlock(evaluation, stmt, oldEntity, newEntity, replaced, depth + 1)) return false;
	}
	return true;
}


// --- inspection hooks --------------------------------------------------------

/// Package-internal `HostServices` hook `irIsCallHook` (`std.meta.ir.is_call`).
package(doir.core) extern(C) doir.core.host.HookResult irIsCallHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable ok = given[0].entity != ecrs.registry.invalidEntity
		&& ecrs.context.hasComponent!(doir.core.components.ast.Call)(*evaluation.store, given[0].entity);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], ok ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irCalleeHook` (`std.meta.ir.callee`).
package(doir.core) extern(C) doir.core.host.HookResult irCalleeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	const call = given[0].entity == ecrs.registry.invalidEntity ? null
		: ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, given[0].entity);
	if (call is null) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Callee: `std.meta.ir.callee` requires a call entity", "check `std.meta.ir.is_call` before reading `std.meta.ir.callee`");
		return doir.core.host.HookResult.failed;
	}
	immutable resolved = doir.core.types.through(*evaluation.store, call.callee);
	return answer(result, doir.core.components.semantics.Comptime([resolved], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irHasBodyHook` (`std.meta.ir.has_body`).
package(doir.core) extern(C) doir.core.host.HookResult irHasBodyHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable entity = given[0].entity;
	auto store = evaluation.store;
	bool has = entity != ecrs.registry.invalidEntity && doir.core.evaluation.hasBody(*store, entity);
	if (has) {
		if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity))
			if ((flags.flags & doir.core.components.ast.Flags.Namespace) != 0) has = false;
		if (ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(*store, entity)) has = false;
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], has ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irIsBlockHook` (`std.meta.ir.is_block`).
package(doir.core) extern(C) doir.core.host.HookResult irIsBlockHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable ok = given[0].entity != ecrs.registry.invalidEntity
		&& doir.core.evaluation.hasBody(*evaluation.store, given[0].entity);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], ok ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irParentHook` (`std.meta.ir.parent`).
package(doir.core) extern(C) doir.core.host.HookResult irParentHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	const found = given[0].entity == ecrs.registry.invalidEntity ? null
		: ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, given[0].entity);
	immutable parentEntity = found is null ? ecrs.registry.invalidEntity : found.parent;
	return answer(result, doir.core.components.semantics.Comptime([parentEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irStatementCountHook` (`std.meta.ir.statement_count`).
package(doir.core) extern(C) doir.core.host.HookResult irStatementCountHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, given[0].entity)) return doir.core.host.HookResult.failed;
	const block = given[0].entity == ecrs.registry.invalidEntity ? null
		: ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, given[0].entity);
	immutable total = block is null ? 0UL : cast(ulong) fp.dynarray.size(block.related);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], total, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irStatementHook` (`std.meta.ir.statement`).
package(doir.core) extern(C) doir.core.host.HookResult irStatementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, given[0].entity)) return doir.core.host.HookResult.failed;
	const block = given[0].entity == ecrs.registry.invalidEntity ? null
		: ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, given[0].entity);
	if (block is null || given[1].bits >= fp.dynarray.size(block.related)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Stmt: statement index is out of range", "check `std.meta.ir.statement_count` before indexing with `std.meta.ir.statement`");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([block.related[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irIsConstantHook` (`std.meta.ir.is_constant`).
package(doir.core) extern(C) doir.core.host.HookResult irIsConstantHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	const store = evaluation.store;
	bool isConst = false;
	if (given[0].entity != ecrs.registry.invalidEntity) {
		if (ecrs.context.hasComponent!(doir.core.components.ast.ConstantVal)(*store, given[0].entity)) {
			isConst = true;
		} else if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, given[0].entity)) {
			isConst = folded.kind == doir.core.components.semantics.ComptimeKind.integer
				|| folded.kind == doir.core.components.semantics.ComptimeKind.float_
				|| folded.kind == doir.core.components.semantics.ComptimeKind.bytes;
		}
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], isConst ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irConstantIntegerHook` (`std.meta.ir.constant_integer`).
package(doir.core) extern(C) doir.core.host.HookResult irConstantIntegerHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	auto store = evaluation.store;
	if (given[0].entity != ecrs.registry.invalidEntity) {
		if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, given[0].entity))
			if (folded.kind == doir.core.components.semantics.ComptimeKind.integer)
				return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], folded.bits, doir.core.components.semantics.ComptimeKind.integer));
		if (const lit = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, given[0].entity))
			if (lit.kind == doir.core.components.ast.ConstantVal.Kind.integer || lit.kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger)
				return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], lit.integerValue, doir.core.components.semantics.ComptimeKind.integer));
	}
	cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Const: entity is not an integer constant", "check `std.meta.ir.is_constant` before reading `std.meta.ir.constant_integer`");
	return doir.core.host.HookResult.failed;
}


// --- rewriting hooks ---------------------------------------------------------

/// Package-internal `HostServices` hook `irReplaceCalleeHook` (`std.meta.ir.replace_callee`).
package(doir.core) extern(C) doir.core.host.HookResult irReplaceCalleeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable callEntity = given[0].entity;
	immutable newCallee = given[1].entity;
	auto store = evaluation.store;
	if (callEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, callEntity) || newCallee == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.replace_callee` requires a call entity and a valid callee entity", "pass a call entity and the replacement callee entity");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, callEntity)) return doir.core.host.HookResult.failed;
	immutable resolvedCallee = doir.core.types.through(*store, newCallee);
	if (!ecrs.context.setComponent!(doir.core.components.ast.Call)(*store, callEntity, doir.core.components.ast.Call([resolvedCallee]))
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Call)(*evaluation, callEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	if (ecrs.context.hasComponent!(doir.core.components.ast.LookupCall)(*store, callEntity))
		cast(void) ecrs.context.removeComponent!(doir.core.components.ast.LookupCall)(*store, callEntity);
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([callEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irReplaceArgumentHook` (`std.meta.ir.replace_argument`).
package(doir.core) extern(C) doir.core.host.HookResult irReplaceArgumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer || given[2].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable callEntity = given[0].entity;
	immutable newArg = given[2].entity;
	auto store = evaluation.store;
	auto inputs = callEntity == ecrs.registry.invalidEntity ? null
		: ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*store, callEntity);
	if (inputs is null || given[1].bits >= fp.dynarray.size(inputs.related) || newArg == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.replace_argument` index out of range or invalid entity", "check `std.meta.argument_count` before calling `std.meta.ir.replace_argument`");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, callEntity)) return doir.core.host.HookResult.failed;
	inputs.related[cast(size_t) given[1].bits] = newArg;
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(*evaluation, callEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([callEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irReplaceUsesHook` (`std.meta.ir.replace_uses`).
package(doir.core) extern(C) doir.core.host.HookResult irReplaceUsesHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable oldEntity = given[0].entity;
	immutable newEntity = given[1].entity;
	if (oldEntity == ecrs.registry.invalidEntity || newEntity == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.replace_uses` requires valid entities", "pass the old binding entity and replacement entity");
		return doir.core.host.HookResult.failed;
	}
	if (oldEntity == newEntity)
		return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer));
	auto store = evaluation.store;
	const parentComp = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, oldEntity);
	if (parentComp is null || parentComp.parent == ecrs.registry.invalidEntity)
		return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer));
	if (!ensureWritable(*evaluation, site, parentComp.parent)) return doir.core.host.HookResult.failed;
	ulong replaced;
	replaced = 0;
	if (!rewriteUsesInBlock(*evaluation, parentComp.parent, oldEntity, newEntity, replaced, 0))
		return doir.core.host.HookResult.failed;
	if (replaced != 0) ++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], replaced, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `irCreateConstantHook` (`std.meta.ir.create_constant`).
package(doir.core) extern(C) doir.core.host.HookResult irCreateConstantHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 4 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| given[2].kind != doir.core.components.semantics.ComptimeKind.entity || given[3].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable block = given[0].entity;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, block)) return doir.core.host.HookResult.failed;
	auto store = evaluation.store;
	if (block == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, block)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.create_constant` requires a block entity", "pass a block or function body entity");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, block)) return doir.core.host.HookResult.failed;
	immutable typeEntity = doir.core.types.demandThrough(*evaluation, given[2].entity);
	if (typeEntity == ecrs.registry.invalidEntity || doir.core.types.shapeOf(*store, typeEntity) == doir.core.types.Shape.none) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.create_constant` requires a valid type entity", "pass a numeric or base type entity");
		return doir.core.host.HookResult.failed;
	}
	immutable created = doir.core.evaluation.createEntity(*evaluation, site);
	immutable isFloat = (doir.core.types.flagsAt(*evaluation, typeEntity, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
	immutable kind = isFloat ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
	immutable ok = created != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, created, doir.core.components.ast.Parent([block]))
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, created, doir.core.components.ast.TypeOf([typeEntity]))
		&& ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, created, doir.core.components.ast.Flags(doir.core.components.ast.Flags.Comptime))
		&& ecrs.context.setComponent!(doir.core.components.ast.ConstantVal)(*store, created, doir.core.components.ast.integerConstant(given[3].bits))
		&& ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, created, doir.core.components.semantics.Comptime([typeEntity], given[3].bits, kind))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, created, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.ConstantVal)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*evaluation, created)
		&& doir.core.evaluation.markAnswered(*evaluation, created)
		&& insertIntoBlock(*evaluation, block, given[1].entity, created);
	if (!ok) {
		if (created != ecrs.registry.invalidEntity && evaluation.createHook is null) ecrs.context.removeEntity(*store, created);
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([created], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irCreateCallHook` (`std.meta.ir.create_call`).
package(doir.core) extern(C) doir.core.host.HookResult irCreateCallHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 4 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity
		|| given[2].kind != doir.core.components.semantics.ComptimeKind.entity || given[3].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable block = given[0].entity;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, block)) return doir.core.host.HookResult.failed;
	auto store = evaluation.store;
	if (block == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, block) || given[3].entity == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.create_call` requires a block and valid callee entity", "pass a block entity, insertion point, result type, and callee");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, block)) return doir.core.host.HookResult.failed;
	immutable resultType = doir.core.types.demandThrough(*evaluation, given[2].entity);
	if (resultType == ecrs.registry.invalidEntity || (doir.core.types.shapeOf(*store, resultType) == doir.core.types.Shape.none && resultType != doir.core.resolution.builtinNamed(*evaluation, "void"))) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.create_call` requires a valid result type entity", "pass a type entity such as `std.meta.entity_of(std.numbers.u64)` or `void`");
		return doir.core.host.HookResult.failed;
	}
	immutable resolvedCallee = doir.core.types.through(*store, given[3].entity);
	immutable created = doir.core.evaluation.createEntity(*evaluation, site);
	immutable isTopRuntime = block == evaluation.program;
	immutable ok = created != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, created, doir.core.components.ast.Parent([block]))
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, created, doir.core.components.ast.TypeOf([resultType]))
		&& ecrs.context.setComponent!(doir.core.components.ast.Call)(*store, created, doir.core.components.ast.Call([resolvedCallee]))
		&& ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(*store, created, doir.core.components.ast.FunctionInputs.init)
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, created, doir.core.components.semantics.MadeFor([site]))
		&& (!isTopRuntime || ecrs.context.setComponent!(doir.core.components.semantics.Runtime)(*store, created, doir.core.components.semantics.Runtime.init))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Call)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(*evaluation, created)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*evaluation, created)
		&& (!isTopRuntime || doir.core.evaluation.wrote!(doir.core.components.semantics.Runtime)(*evaluation, created))
		&& doir.core.evaluation.markAnswered(*evaluation, created)
		&& insertIntoBlock(*evaluation, block, given[1].entity, created);
	if (!ok) {
		if (created != ecrs.registry.invalidEntity && evaluation.createHook is null) ecrs.context.removeEntity(*store, created);
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([created], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irAppendArgumentHook` (`std.meta.ir.append_argument`).
package(doir.core) extern(C) doir.core.host.HookResult irAppendArgumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable callEntity = given[0].entity;
	immutable argEntity = given[1].entity;
	auto store = evaluation.store;
	if (callEntity == ecrs.registry.invalidEntity || !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, callEntity) || argEntity == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.append_argument` requires a call entity and a valid argument entity", "pass a call entity and the argument entity to append");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, callEntity)) return doir.core.host.HookResult.failed;
	auto inputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*store, callEntity);
	if (inputs is null) inputs = ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(*store, callEntity);
	if (inputs is null || !fp.dynarray.pushBack(inputs.related, argEntity)
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(*evaluation, callEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([callEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `irRemoveStatementHook` (`std.meta.ir.remove_statement`).
package(doir.core) extern(C) doir.core.host.HookResult irRemoveStatementHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	immutable block = given[0].entity;
	immutable stmt = given[1].entity;
	if (!doir.core.evaluation.ensureBodyHydrated(*evaluation, block)) return doir.core.host.HookResult.failed;
	auto store = evaluation.store;
	auto entries = block == ecrs.registry.invalidEntity ? null
		: ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, block);
	if (entries is null) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "IR-Rewrite: `std.meta.ir.remove_statement` requires a block entity", "pass a block or function body entity");
		return doir.core.host.HookResult.failed;
	}
	if (!ensureWritable(*evaluation, site, block)) return doir.core.host.HookResult.failed;
	auto items = fp.dynarray.slice(entries.related);
	immutable total = items.length;
	size_t index = total;
	foreach (i, item; items) {
		if (item == stmt) {
			index = i;
			break;
		}
	}
	if (index == total)
		return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer));
	foreach (i; index .. total - 1)
		items[i] = items[i + 1];
	cast(void) fp.dynarray.resize(entries.related, total - 1);
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.Block)(*evaluation, block)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	++evaluation.storeMutations;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 1, doir.core.components.semantics.ComptimeKind.integer));
}


// --- tests -------------------------------------------------------------------

@system unittest { // std.meta.ir inspection, rewriting, storeMutations, and M-Freeze enforcement
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	immutable root = ecrs.context.addEntity(store);
	immutable u64Type = ecrs.context.addEntity(store);
	immutable fnA = ecrs.context.addEntity(store);
	immutable fnB = ecrs.context.addEntity(store);
	immutable bodyBlock = ecrs.context.addEntity(store);
	immutable callStmt = ecrs.context.addEntity(store);
	immutable userStmt = ecrs.context.addEntity(store);

	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, root, doir.core.components.ast.Block.init), "root block");
	assert(ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(store, u64Type, doir.core.components.ast.TypeDefinition(64, 64, 0)), "u64 type");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, bodyBlock, doir.core.components.ast.Parent([root])), "body parent");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Block)(store, bodyBlock, doir.core.components.ast.Block.init), "body block");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, callStmt, doir.core.components.ast.Parent([bodyBlock])), "call parent");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Call)(store, callStmt, doir.core.components.ast.Call([fnA])), "call callee");
	assert(ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(store, callStmt, doir.core.components.ast.FunctionInputs.init), "call inputs");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Parent)(store, userStmt, doir.core.components.ast.Parent([bodyBlock])), "user parent");
	assert(ecrs.context.setComponent!(doir.core.components.ast.Call)(store, userStmt, doir.core.components.ast.Call([fnB])), "user callee");
	assert(ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(store, userStmt, doir.core.components.ast.FunctionInputs.init), "user inputs");
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.FunctionInputs)(store, userStmt).related, callStmt), "user references callStmt");
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, bodyBlock).related, callStmt), "append callStmt");
	assert(fp.dynarray.pushBack(ecrs.context.getForWriting!(doir.core.components.ast.Block)(store, bodyBlock).related, userStmt), "append userStmt");

	doir.core.components.semantics.Comptime out_;
	alias C = doir.core.components.semantics.Comptime;
	alias K = doir.core.components.semantics.ComptimeKind;

	// Inspection hooks.
	immutable C[1] callArg = [C([callStmt], 0, K.entity)];
	assert(irIsCallHook(&evaluation, callStmt, callStmt, callStmt, callArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "is_call succeeds");
	assert(out_.bits == 1, "callStmt is a call");
	assert(irCalleeHook(&evaluation, callStmt, callStmt, callStmt, callArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "callee succeeds");
	assert(out_.entity == fnA, "callee is fnA");
	assert(irParentHook(&evaluation, callStmt, callStmt, callStmt, callArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "parent succeeds");
	assert(out_.entity == bodyBlock, "parent is bodyBlock");

	immutable C[1] bodyArg = [C([bodyBlock], 0, K.entity)];
	assert(irHasBodyHook(&evaluation, callStmt, callStmt, callStmt, bodyArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "has_body succeeds");
	assert(out_.bits == 1, "bodyBlock has body");
	assert(irIsBlockHook(&evaluation, callStmt, callStmt, callStmt, bodyArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "is_block succeeds");
	assert(out_.bits == 1, "bodyBlock is block");
	assert(irStatementCountHook(&evaluation, callStmt, callStmt, callStmt, bodyArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "statement_count succeeds");
	assert(out_.bits == 2, "two statements initially");

	// Rewriting hooks increment storeMutations and update the store cleanly.
	immutable C[4] createConstArgs = [C([bodyBlock], 0, K.entity), C([callStmt], 0, K.entity), C([u64Type], 0, K.entity), C([ecrs.registry.invalidEntity], 10, K.integer)];
	assert(irCreateConstantHook(&evaluation, callStmt, callStmt, callStmt, createConstArgs.ptr, 4, &out_) == doir.core.host.HookResult.done, "create_constant succeeds");
	immutable tenEntity = out_.entity;
	assert(evaluation.storeMutations == 1, "storeMutations incremented for create_constant");

	immutable C[1] tenArg = [C([tenEntity], 0, K.entity)];
	assert(irIsConstantHook(&evaluation, callStmt, callStmt, callStmt, tenArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "is_constant succeeds");
	assert(out_.bits == 1, "tenEntity is constant");
	assert(irConstantIntegerHook(&evaluation, callStmt, callStmt, callStmt, tenArg.ptr, 1, &out_) == doir.core.host.HookResult.done, "constant_integer succeeds");
	assert(out_.bits == 10, "constant_integer returns 10");

	immutable C[4] createCallArgs = [C([bodyBlock], 0, K.entity), C([userStmt], 0, K.entity), C([u64Type], 0, K.entity), C([fnB], 0, K.entity)];
	assert(irCreateCallHook(&evaluation, callStmt, callStmt, callStmt, createCallArgs.ptr, 4, &out_) == doir.core.host.HookResult.done, "create_call succeeds");
	immutable newCall = out_.entity;
	immutable C[2] appendArgs = [C([newCall], 0, K.entity), C([tenEntity], 0, K.entity)];
	assert(irAppendArgumentHook(&evaluation, callStmt, callStmt, callStmt, appendArgs.ptr, 2, &out_) == doir.core.host.HookResult.done, "append_argument succeeds");
	immutable C[2] replCalleeArgs = [C([newCall], 0, K.entity), C([fnA], 0, K.entity)];
	assert(irReplaceCalleeHook(&evaluation, callStmt, callStmt, callStmt, replCalleeArgs.ptr, 2, &out_) == doir.core.host.HookResult.done, "replace_callee succeeds");
	immutable C[3] replArgArgs = [C([newCall], 0, K.entity), C([ecrs.registry.invalidEntity], 0, K.integer), C([callStmt], 0, K.entity)];
	assert(irReplaceArgumentHook(&evaluation, callStmt, callStmt, callStmt, replArgArgs.ptr, 3, &out_) == doir.core.host.HookResult.done, "replace_argument succeeds");
	immutable C[2] replUsesArgs = [C([callStmt], 0, K.entity), C([newCall], 0, K.entity)];
	assert(irReplaceUsesHook(&evaluation, callStmt, callStmt, callStmt, replUsesArgs.ptr, 2, &out_) == doir.core.host.HookResult.done, "replace_uses succeeds");
	assert(out_.bits == 2, "replaced uses in newCall and userStmt");
	immutable C[2] removeArgs = [C([bodyBlock], 0, K.entity), C([callStmt], 0, K.entity)];
	assert(irRemoveStatementHook(&evaluation, callStmt, callStmt, callStmt, removeArgs.ptr, 2, &out_) == doir.core.host.HookResult.done, "remove_statement succeeds");
	assert(out_.bits == 1, "removed callStmt");
	assert(evaluation.storeMutations == 7, "all seven mutations counted");

	// M-Freeze rejects rewrites targeting a frozen root outside rewriteRoot, and rejects all rewrites when readOnlyIr is set.
	immutable otherSite = ecrs.context.addEntity(store);
	assert(ecrs.context.setComponent!(doir.core.components.effects.FrozenRoot)(store, root, doir.core.components.effects.FrozenRoot.init), "freeze root");
	assert(irReplaceCalleeHook(&evaluation, otherSite, otherSite, otherSite, replCalleeArgs.ptr, 2, &out_) == doir.core.host.HookResult.failed, "frozen root rejected when rewriteRoot unset");
	evaluation.rewriteRoot = root;
	assert(irReplaceCalleeHook(&evaluation, otherSite, otherSite, otherSite, replCalleeArgs.ptr, 2, &out_) == doir.core.host.HookResult.done, "rewriteRoot permits lowering pass rewrites");
	evaluation.readOnlyIr = true;
	assert(irReplaceCalleeHook(&evaluation, otherSite, otherSite, otherSite, replCalleeArgs.ptr, 2, &out_) == doir.core.host.HookResult.failed, "readOnlyIr blocks all IR mutations");
	evaluation.readOnlyIr = false;

	// Creating a top-level call inside `evaluation.program` marks it `semantics.Runtime`.
	evaluation.program = root;
	immutable C[4] topCallArgs = [C([root], 0, K.entity), C([ecrs.registry.invalidEntity], 0, K.entity), C([u64Type], 0, K.entity), C([fnA], 0, K.entity)];
	assert(irCreateCallHook(&evaluation, otherSite, otherSite, otherSite, topCallArgs.ptr, 4, &out_) == doir.core.host.HookResult.done, "top-level create_call succeeds");
	assert(ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(store, out_.entity), "top-level call tagged semantics.Runtime");
}
