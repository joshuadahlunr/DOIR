/// Folding comptime calls without a comptime host (`roadmap.md` Phase 5, `C-Call`): a call whose arguments are all comptime values is folded where it is declared.
/// A call of a host hook calls its `HostServices` entry (`H-Hook`, `H-Services`), a machine primitive's comptime body among them (`C-Interpret`); a call of a function whose body is straight-line, declarations and calls ending in `std.return` with no runtime `B-If`, `B-Loop` or label, is inlined (`C-Inline`): its parameters and declarations are bound in a frame of their own, each folded in order.
/// A `std.if` whose condition is a comptime value splices the block it picks (`C-Splice`), which is folded the same way until its `std.block_result`.
/// A declaration's folded value is its `Comptime`; one that hands back a type or function becomes an alias of it (`A-Bind`).
/// Anything else, a body with control flow or a call no hook implements, waits for a comptime host (`roadmap.md` Phase 7), and a declaration inside a function body is folded only when that body is, per call.
/// One fold runs at most `IL-Steps` calls, nested at most `IL-Chain` deep.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store)) == Folding.notACall);
/// ---
module doir.core.folding;

static import diagnose;
static import doir.core.compiles;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.host_names;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.std.memory;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:

/// How a fold went.
enum Folding : ubyte {
	notACall, /// The declaration calls nothing.
	folded, /// It has its comptime value.
	failed, /// It cannot have one, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// It needs a comptime host, or an argument is not a comptime value the core knows.
}

/// How to fix a fold running past `IL-Steps`.
enum stepsHint = "make the comptime evaluation do less work, or move what it computes to runtime";

/// How to fix folds nested past `IL-Chain`.
enum depthHint = "call fewer comptime functions inside one another";


// --- values ------------------------------------------------------------------

// What an inlined body's parameters and declarations are bound to.
private struct Bound {
	ecrs.registry.EntityId entity;
	doir.core.components.semantics.Comptime value;
	ecrs.registry.EntityId source = ecrs.registry.invalidEntity;
}

private struct Frame {
	fp.dynarray.DynamicArray!Bound bound;
	const(doir.core.components.semantics.Comptime)[] callArgs;
}

private struct FrameTypeContext {
	doir.core.evaluation.Evaluation* evaluation;
	const(Frame)* frame;
	doir.core.evaluation.TypeHook savedHook;
	void* savedContext;
}

// wrapper: Evaluation.typeHook callback resolving formal type parameters from an inlined comptime `Frame`
private ecrs.registry.EntityId frameTypeHook(void* context, ecrs.registry.EntityId entity) {
	auto frameContext = cast(FrameTypeContext*) context;
	auto store = frameContext.evaluation.store;
	ecrs.registry.EntityId target = through(*store, entity);
	foreach (step; 0 .. 8) {
		bool moved = false;
		foreach_reverse (ref entry; fp.dynarray.slice(frameContext.frame.bound)) {
			if (entry.entity != target) continue;
			if (entry.value.kind == doir.core.components.semantics.ComptimeKind.entity && entry.value.entity != ecrs.registry.invalidEntity && entry.value.entity != target) {
				target = through(*store, entry.value.entity);
				moved = true;
			}
			break;
		}
		if (!moved) break;
	}
	if (frameContext.savedHook !is null) return through(*store, frameContext.savedHook(frameContext.savedContext, target));
	return target;
}

private ecrs.registry.EntityId through(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, entity);
		if (alias_ is null) return entity;
		entity = alias_.target;
	}
	return entity;
}

/// The comptime value `e` has: what an inlined frame binds it to, its folded `Comptime`, its literal, or, for a type, a function or another binding a value can name, itself.
/// Returns null if it has none the core knows yet, such as a runtime value.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///
/// Returns: The computed value, or an empty `Nullable` if unavailable.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(valueOf(evaluation, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!(doir.core.components.semantics.Comptime) valueOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto store = evaluation.store;
	const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, entity);
	if (auto folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, entity)) {
		immutable retypeLiteral = literal !is null && evaluation.typeHook !is null && folded.entity != ecrs.registry.invalidEntity
			&& through(*store, evaluation.typeHook(evaluation.typeContext, folded.entity)) != through(*store, folded.entity);
		if (!retypeLiteral) return typeof(return)(*folded);
	}
	if (literal !is null) {
		// A number carries its type, which a primitive reads its width and kind from (C-Interpret).
		auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, entity);
		ecrs.registry.EntityId type = declared is null ? ecrs.registry.invalidEntity : through(*store, declared.type);
		if (type != ecrs.registry.invalidEntity && evaluation.typeHook !is null)
			type = through(*store, evaluation.typeHook(evaluation.typeContext, type));
		final switch (literal.kind) {
			case doir.core.components.ast.ConstantVal.Kind.integer, doir.core.components.ast.ConstantVal.Kind.negativeInteger:
				return integerLiteral(evaluation, type, literal.integerValue, literal.kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger);
			case doir.core.components.ast.ConstantVal.Kind.wideInteger, doir.core.components.ast.ConstantVal.Kind.wideNegativeInteger:
				return typeof(return)(doir.core.components.semantics.Comptime([type], literal.bytesValue.value, doir.core.components.semantics.ComptimeKind.wideInteger));
			case doir.core.components.ast.ConstantVal.Kind.float_: return floatLiteral(evaluation, type, *literal);
			case doir.core.components.ast.ConstantVal.Kind.bytes: return typeof(return)(doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], literal.bytesValue.value, doir.core.components.semantics.ComptimeKind.bytes));
		}
	}
	immutable typeEntity = through(*store, entity);
	doir.core.types.demand(evaluation, typeEntity);
	ecrs.registry.EntityId target = through(*store, typeEntity);
	if (evaluation.typeHook !is null) target = through(*store, evaluation.typeHook(evaluation.typeContext, target));
	if (doir.core.types.shapeOf(*store, target) != doir.core.types.Shape.none) return typeof(return)(doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
	// A function, a namespace, an overload set, or a block is named as the binding it is (C-FnType, TF-Overload).
	if (doir.core.modifiers.isOverloadSet(*store, target)) return typeof(return)(doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, target);
	if (type !is null && doir.core.types.shapeOf(*store, through(*store, type.type)) == doir.core.types.Shape.function_) return typeof(return)(doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
	const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, target);
	if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0) return typeof(return)(doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
	// `compiler.levels.builtin` is the builtin block as a level (L-Tower, T-Value); `compiler.invalid_entity` is the empty sentinel handle (`IR-Build`, `AT-Query`).
	if (isBuiltinLevel(evaluation, target)) return typeof(return)(doir.core.components.semantics.Comptime([fp.dynarray.slice(evaluation.levels)[$ - 1]], 0, doir.core.components.semantics.ComptimeKind.entity));
	if (isInvalidEntityBuiltin(evaluation, target)) return typeof(return)(doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
	return typeof(return).init;
}

// Whether `entity` is the builtin block's valueless `levels.builtin`.
private bool isBuiltinLevel(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (fp.dynarray.size(evaluation.levels) == 0 || ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, entity)) return false;
	char[128] buffer;
	return doir.core.profile.builtinPath(evaluation, entity, buffer) == "levels.builtin";
}

// Whether `entity` is the builtin block's valueless `compiler.invalid_entity`.
private bool isInvalidEntityBuiltin(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	if (fp.dynarray.size(evaluation.levels) == 0 || ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, entity)) return false;
	char[128] buffer;
	return doir.core.profile.builtinPath(evaluation, entity, buffer) == "invalid_entity";
}

// The value `e` has in `frame`, an inlined body's bindings, before the value it has anywhere.
private std.typecons.Nullable!(doir.core.components.semantics.Comptime) valueIn(ref doir.core.evaluation.Evaluation evaluation, const(Frame)* frame, ecrs.registry.EntityId entity) {
	if (frame !is null) {
		immutable resolved = through(*evaluation.store, entity);
		foreach_reverse (ref blockEntity; fp.dynarray.slice(frame.bound))
			if (blockEntity.entity == entity || blockEntity.entity == resolved) return typeof(return)(blockEntity.value);
	}
	return valueOf(evaluation, entity);
}


// --- what a callee is --------------------------------------------------------

// An integer literal's value as `type`: inline 64-bit `integer`, or 16-byte interned `wideInteger` when `type` is 128-bit (`V-Literal`).
private std.typecons.Nullable!(doir.core.components.semantics.Comptime) integerLiteral(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type, ulong bits, bool negative) {
	const definition = type == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition !is null && definition.size > 64 && evaluation.strings !is null) {
		ulong idBits;
		idBits = 0;
		if (definition.size == 128) {
			immutable wideVal = doir.core.wide_numbers.U128(bits, negative ? ulong.max : 0UL);
			if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, doir.core.wide_numbers.u128ToBytes(wideVal), idBits)) {
				evaluation.refused = true;
				return typeof(return).init;
			}
			return typeof(return)(doir.core.components.semantics.Comptime([type], idBits, doir.core.components.semantics.ComptimeKind.wideInteger));
		}
		if (definition.size <= doir.core.wide_numbers.maxBigIntBits) {
			immutable bigVal = negative
				? doir.core.wide_numbers.bigIntFromSignedI64(bits, definition.size)
				: doir.core.wide_numbers.bigIntFromU64(bits, definition.size);
			if (!doir.core.wide_numbers.internBigIntBytes(*evaluation.strings, bigVal, idBits)) {
				evaluation.refused = true;
				return typeof(return).init;
			}
			return typeof(return)(doir.core.components.semantics.Comptime([type], idBits, doir.core.components.semantics.ComptimeKind.wideInteger));
		}
	}
	return typeof(return)(doir.core.components.semantics.Comptime([type], bits, doir.core.components.semantics.ComptimeKind.integer));
}

// A float literal's value as the type it is declared with: rounded to binary16, bfloat16, binary32, binary64, or 80-bit extended (`V-Literal`).
private std.typecons.Nullable!(doir.core.components.semantics.Comptime) floatLiteral(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type, ref const doir.core.components.ast.ConstantVal literal) @trusted {
	auto store = evaluation.store;
	const definition = type == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, type);
	const flags = type == ecrs.registry.invalidEntity ? null : ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, type);
	immutable double value = literal.floatValue;
	if (definition !is null && flags !is null && (flags.flags & doir.core.components.ast.Flags.ExtendedFloat) != 0 && evaluation.strings !is null) {
		immutable doir.core.wide_numbers.F80 extended = literal.rawText != doir.core.strings.unnamed
			? doir.core.wide_numbers.parseF80(doir.core.strings.text(*evaluation.strings, literal.rawText))
			: doir.core.wide_numbers.f64ToF80(*cast(const(ulong)*) &value);
		ulong idBits;
		idBits = 0;
		if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, doir.core.wide_numbers.f80ToBytes(extended), idBits)) {
			evaluation.refused = true;
			return typeof(return).init;
		}
		return typeof(return)(doir.core.components.semantics.Comptime([type], idBits, doir.core.components.semantics.ComptimeKind.wideFloat));
	}
	if (definition !is null && definition.size == 16) {
		immutable bool isBFloat = flags !is null && (flags.flags & doir.core.components.ast.Flags.BFloat) != 0;
		immutable ulong encoded = doir.core.primitives.encodeFloatBits(doir.core.primitives.Number(16, false, true, isBFloat), value);
		return typeof(return)(doir.core.components.semantics.Comptime([type], encoded, doir.core.components.semantics.ComptimeKind.float_));
	}
	if (definition !is null && definition.size == 32) {
		float narrowed = cast(float) value;
		return typeof(return)(doir.core.components.semantics.Comptime([type], *cast(uint*) &narrowed, doir.core.components.semantics.ComptimeKind.float_));
	}
	return typeof(return)(doir.core.components.semantics.Comptime([type], *cast(const(ulong)*) &value, doir.core.components.semantics.ComptimeKind.float_));
}

/// The path of `entity` below a `std` namespace directly in a level's root, the name its hook has, written into `buffer`; empty if it is not in one.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = A declaration.
///   buffer = Where the path is written.
///
/// Returns: The path, a slice of `buffer`, or empty.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// char[256] buffer;
/// assert(stdPath(evaluation, ecrs.context.addEntity(store), buffer).length == 0);
/// ---
const(char)[] stdPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref char[256] buffer) {
	if (evaluation.strings is null) return null;
	return pathBelowStd(evaluation, entity, buffer);
}

// The path of `e` below std, the name its hook has, written into `buffer`; empty if it is not in std.
private const(char)[] pathBelowStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref char[256] buffer) {
	auto store = evaluation.store;
	ecrs.registry.EntityId[16] chain;
	size_t depth = 0;
	for (ecrs.registry.EntityId at = entity; depth < chain.length;) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
		if (name is null) return null;
		if (doir.core.strings.text(*evaluation.strings, name.value) == "std") {
			auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
			if (root is null || doir.core.evaluation.levelOf(evaluation, root.parent) == fp.pointer.notFound) return null;
			break;
		}
		chain[depth++] = at;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return null;
		at = parent.parent;
	}
	if (depth == 0 || depth == chain.length) return null;
	size_t length = 0;
	foreach_reverse (i, at; chain[0 .. depth]) {
		const spelled = doir.core.strings.text(*evaluation.strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(*store, at).value);
		if (length + spelled.length + 1 > buffer.length) return null;
		fp.lifecycle.copy(buffer[length .. length + spelled.length], spelled);
		length += spelled.length;
		if (i != 0) buffer[length++] = '.';
	}
	return buffer[0 .. length];
}

private struct HookLookup {
	doir.core.host.Hook hook;
	bool listed;
}

private bool isDispatchedBitwiseOrShift(const(char)[] path) {
	return path == "bitwise_and" || path == "bitwise_or" || path == "bitwise_xor"
		|| path == "bitwise_not" || path == "shift_left" || path == "shift_right";
}

private bool isInlineStdDispatcher(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] path) {
	if (!isDispatchedBitwiseOrShift(path) || !doir.core.evaluation.hasBody(*evaluation.store, callee))
		return false;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee);
	if (typed is null) return false;
	return (doir.core.types.flagsAt(evaluation, through(*evaluation.store, typed.type), doir.core.positions.end) & doir.core.components.ast.Flags.Inline) != 0;
}

// The hook `callee` is: a std declaration the host table implements, even one a machine gives a body (H-Hook, C-Interpret); null otherwise.
private HookLookup hookOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	char[256] buffer;
	const path = pathBelowStd(evaluation, callee, buffer);
	if (path.length == 0) return HookLookup.init;
	if (isInlineStdDispatcher(evaluation, callee, path))
		return HookLookup.init;
	auto hook = doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision);
	if (hook !is null) return HookLookup(hook, true);
	if (doir.core.evaluation.hasBody(*evaluation.store, callee)) return HookLookup.init;
	bool listed = false;
	foreach (name; doir.core.host_names.hookNames) listed |= name == path;
	return HookLookup(null, listed);
}

// Whether `callee` is a bodyless `compiler` builtin that `Evaluation.builtinHook` folds (H-Boot, P-Full).
private bool isHookedBuiltin(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	if (evaluation.builtinHook is null || doir.core.evaluation.hasBody(*evaluation.store, callee)) return false;
	char[128] buffer;
	return doir.core.profile.builtinPath(evaluation, callee, buffer).length != 0;
}

// --- folding -----------------------------------------------------------------

// Folds a call of the builtin `callee` through `Evaluation.builtinHook`, its value going to `result`.
private Folding foldBuiltin(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result) {
	final switch (evaluation.builtinHook(&evaluation, site, declaration, callee, values.ptr, values.length, &result)) {
		case doir.core.host.HookResult.done: return Folding.folded;
		case doir.core.host.HookResult.failed: return Folding.failed;
		case doir.core.host.HookResult.pending: return Folding.pending;
	}
}

// The binding entity `entity` names in `frame`, for `meta.entity_of`.
private ecrs.registry.EntityId sourceEntityIn(ref const ecrs.context.Context store, const(Frame)* frame, ecrs.registry.EntityId entity) {
	if (frame !is null) {
		immutable resolved = through(store, entity);
		foreach_reverse (ref bound; fp.dynarray.slice(frame.bound))
			if (bound.entity == entity || bound.entity == resolved) {
				if (bound.value.kind == doir.core.components.semantics.ComptimeKind.entity) return bound.value.entity;
				if (bound.source != ecrs.registry.invalidEntity) return bound.source;
				return entity;
			}
	}
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, entity))
		if (folded.kind == doir.core.components.semantics.ComptimeKind.entity) return folded.entity;
	return through(store, entity);
}

// Folds the call `d` holds, at `site`, its arguments read in `frame`; its value goes to `result`.
// bounded: `IL-Chain`, the depth `inline` asserts
private Folding foldCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, const(Frame)* frame, size_t depth, ref doir.core.components.semantics.Comptime result) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return Folding.notACall;
	ecrs.registry.EntityId callee = through(*store, call.callee);
	if (frame !is null) {
		const boundCallee = valueIn(evaluation, frame, callee);
		if (!boundCallee.isNull && boundCallee.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundCallee.get.entity != ecrs.registry.invalidEntity)
			callee = through(*store, boundCallee.get.entity);
	}
	if (const calleeTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee)) {
		immutable resolvedType = through(*store, calleeTypeComp.type);
		const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, resolvedType);
		if (ptr !is null && ptr.kind == doir.core.components.types.PointerKind.functionPointer) {
			if (depth == 0) return Folding.pending;
			const targetVal = valueIn(evaluation, frame, callee);
			if (targetVal.isNull || targetVal.get.kind != doir.core.components.semantics.ComptimeKind.staticPointer
				|| targetVal.get.entity == ecrs.registry.invalidEntity
				|| ecrs.context.hasComponent!(doir.core.components.types.StaticSlot)(*store, targetVal.get.entity))
				return Folding.pending;
			callee = through(*store, targetVal.get.entity);
		}
	}
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	char[256] pathBuffer;
	const stdName = pathBelowStd(evaluation, callee, pathBuffer);
	char[128] builtinBuf;
	const builtinName = stdName.length == 0 ? doir.core.profile.builtinPath(evaluation, callee, builtinBuf) : null;
	if ((stdName == "meta.entity_of" || builtinName == "entity_of") && inputs !is null && fp.dynarray.size(inputs.related) == 1) {
		result = doir.core.components.semantics.Comptime([sourceEntityIn(*store, frame, inputs.related[0])], 0, doir.core.components.semantics.ComptimeKind.entity);
		return Folding.folded;
	}
	if ((stdName == "compiles" || builtinName == "compiles") && inputs !is null && fp.dynarray.size(inputs.related) == 1)
		return foldCompilesCall(evaluation, site, callee, inputs.related[0], frame, depth, result);
	immutable entityFirstArg = stdName == "attributes.has" || stdName == "attributes.has_effective" || stdName == "attributes.mark" || stdName == "attributes.set" || stdName == "attributes.get" || stdName == "attributes.get_effective" || stdName == "targets.compile_for" || stdName == "functions.address" || stdName == "functions.bind_arguments";
	fp.dynarray.DynamicArray!(doir.core.components.semantics.Comptime) values;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) sources;
	scope(exit) fp.dynarray.free(values);
	scope(exit) fp.dynarray.free(sources);
	if (inputs !is null)
		foreach (i, argEntity; fp.dynarray.slice(inputs.related)) {
			immutable sourceEntity = sourceEntityIn(*store, frame, argEntity);
			doir.core.components.semantics.Comptime chosen;
			if (entityFirstArg && i == 0) {
				chosen = doir.core.components.semantics.Comptime([sourceEntity], 0, doir.core.components.semantics.ComptimeKind.entity);
			} else {
				const value = valueIn(evaluation, frame, argEntity);
				if (value.isNull) return Folding.pending;
				chosen = value.get;
			}
			if (!fp.dynarray.pushBack(values, chosen) || !fp.dynarray.pushBack(sources, sourceEntity)) {
				evaluation.refused = true;
				return Folding.failed;
			}
		}
	immutable outcome = dispatch(evaluation, site, declaration, callee, fp.dynarray.slice(values), fp.dynarray.slice(sources), depth, false, result);
	if (outcome == Folding.folded && fp.string.startsWith(stdName, "os."))
		doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.osNamespace, site);
	return outcome;
}

// Folds bootstrap type constructors (`compiler.base_type`, `signed_base_type`, `float_base_type`, `pointer`) inside a comptime function body (such as `std.emulated.unsigned_twin`).
private Folding foldInlineBootstrap(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result) {
	char[128] builtinBuf;
	const name = doir.core.profile.builtinPath(evaluation, callee, builtinBuf);
	if (name == "pointer") {
		if (values.length != 1 || values[0].kind != doir.core.components.semantics.ComptimeKind.entity) return Folding.pending;
		immutable pointee = doir.core.types.demandThrough(evaluation, values[0].entity);
		if (doir.core.types.shapeOf(*evaluation.store, pointee) == doir.core.types.Shape.none) return Folding.pending;
		immutable bits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
		immutable ptr = doir.core.types.constructed(evaluation, callee, site, pointee, 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(bits, bits));
		if (ptr == ecrs.registry.invalidEntity) return Folding.failed;
		result = doir.core.components.semantics.Comptime([ptr], 0, doir.core.components.semantics.ComptimeKind.entity);
		return Folding.folded;
	}
	ulong flags = 0;
	ulong unique = doir.core.components.ast.ReservedUnique.structural;
	if (name == "base_type") {
		flags = doir.core.components.ast.Flags.Integer;
	} else if (name == "signed_base_type") {
		flags = doir.core.components.ast.Flags.Integer | doir.core.components.ast.Flags.Signed;
		unique = doir.core.components.ast.ReservedUnique.signed;
	} else if (name == "float_base_type") {
		flags = doir.core.components.ast.Flags.Float;
		unique = doir.core.components.ast.ReservedUnique.float_;
	} else if (name == "bfloat_base_type") {
		flags = doir.core.components.ast.Flags.Float | doir.core.components.ast.Flags.BFloat;
		unique = doir.core.components.ast.ReservedUnique.bfloat;
	} else if (name == "extended_float_base_type") {
		flags = doir.core.components.ast.Flags.Float | doir.core.components.ast.Flags.ExtendedFloat;
		unique = doir.core.components.ast.ReservedUnique.extendedFloat;
	} else {
		return Folding.notACall;
	}
	if (values.length != 2 || values[0].kind != doir.core.components.semantics.ComptimeKind.integer || values[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return Folding.pending;
	immutable size = values[0].bits, alignment = values[1].bits;
	if (size == 0 || alignment == 0 || (alignment & (alignment - 1)) != 0) return Folding.failed;
	auto store = evaluation.store;
	immutable fresh = doir.core.evaluation.createEntity(evaluation, site);
	if (fresh == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return Folding.failed;
	}
	bool made = ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, fresh, doir.core.components.ast.TypeDefinition(cast(size_t) size, cast(size_t) alignment, cast(size_t) unique))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, fresh, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeDefinition)(evaluation, fresh)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, fresh);
	if (made && flags != 0)
		made = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, fresh, doir.core.components.ast.Flags(flags))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, fresh);
	if (!made) {
		evaluation.refused = true;
		return Folding.failed;
	}
	result = doir.core.components.semantics.Comptime([fresh], 0, doir.core.components.semantics.ComptimeKind.entity);
	return Folding.folded;
}

// Runs the call `declaration` holds of `callee` on `values`: a host hook, a builtin, or an inlined body.
// bounded: `IL-Chain`, the depth `inline` asserts
private Folding dispatch(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, const(ecrs.registry.EntityId)[] sources, size_t depth, bool freshHolder, ref doir.core.components.semantics.Comptime result) {
	if (++evaluation.steps > doir.core.limits.maxSteps) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Steps: this comptime evaluation runs more calls than IL-Steps allows", stepsHint); // a refusal sets `refused`
		return Folding.failed;
	}
	// At the outer call site, a never-comptime callee is never folded (C-Call); inside a folded body, every call runs (C-Interpret).
	if (depth == 0) {
		if (auto calleeType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee)) {
			if ((doir.core.types.flagsAt(evaluation, through(*evaluation.store, calleeType.type), doir.core.positions.end) & (doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.RuntimeVariadic)) != 0)
				return Folding.pending;
		}
	}
	if (callee == doir.core.resolution.builtinNamed(evaluation, "void") && values.length == 0) {
		result = doir.core.components.semantics.Comptime([callee], 0, doir.core.components.semantics.ComptimeKind.none);
		return Folding.folded;
	}
	if (doir.core.types.shapeOf(*evaluation.store, callee) == doir.core.types.Shape.aggregate) {
		return foldAggregateConstructor(evaluation, site, declaration, callee, values, depth, freshHolder, result);
	}
	immutable lookup = hookOf(evaluation, callee);
	if (lookup.hook !is null) return fromHookResult(lookup.hook(&evaluation, site, declaration, callee, values.ptr, values.length, &result));
	if (lookup.listed) return Folding.pending;
	immutable inlineBoot = foldInlineBootstrap(evaluation, site, callee, values, result);
	if (inlineBoot != Folding.notACall) return inlineBoot;
	char[128] compilerPathBuf;
	const compilerPath = doir.core.profile.builtinPath(evaluation, callee, compilerPathBuf);
	if (compilerPath == "return" || compilerPath == "block_result") return Folding.pending;
	if (auto compilerHook = doir.core.host.findCompilerBuiltin(compilerPath))
		return fromHookResult(compilerHook(&evaluation, site, declaration, callee, values.ptr, values.length, &result));
	if (isHookedBuiltin(evaluation, callee)) return foldBuiltin(evaluation, site, declaration, callee, values, result);
	immutable boundQuery = foldBoundQuery(evaluation, site, declaration, callee, values, result);
	if (boundQuery != Folding.notACall) return boundQuery;
	immutable userFormer = isUserTypeFormer(evaluation, callee);
	if (userFormer) {
		immutable cachedType = lookupUserTypeFormerMemo(evaluation, site, declaration, callee, values);
		if (cachedType != ecrs.registry.invalidEntity) {
			result = doir.core.components.semantics.Comptime([cachedType], 0, doir.core.components.semantics.ComptimeKind.entity);
			return Folding.folded;
		}
	}
	immutable savedSensitivity = evaluation.targetSensitivity;
	if (userFormer) evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	immutable traceSite = declaration != ecrs.registry.invalidEntity ? declaration : site;
	doir.core.evaluation.pushComptimeTrace(evaluation, traceSite, callee);
	scope(exit) doir.core.evaluation.popComptimeTrace(evaluation);
	immutable inlined = inline(evaluation, site, declaration, callee, values, sources, depth + 1, result);
	Folding outcome = inlined;
	// A body the core cannot fold runs whole on the comptime host, once per evaluation, not per nested call (C-Interpret).
	if (inlined == Folding.pending && depth == 0 && evaluation.comptimeHook !is null
		&& !(evaluation.loweringRuntime && (calleeFlags(evaluation, declaration) & doir.core.components.ast.Flags.Inline) != 0)
		&& doir.core.evaluation.hasBody(*evaluation.store, callee)) {
		if (!doir.core.evaluation.ensureBodyHydrated(evaluation, callee)) return Folding.failed;
		outcome = fromHookResult(evaluation.comptimeHook(&evaluation, site, declaration, callee, values.ptr, values.length, &result));
	}
	immutable formerSensitivity = evaluation.targetSensitivity;
	if (userFormer) evaluation.targetSensitivity = savedSensitivity | formerSensitivity;
	if (userFormer && outcome == Folding.folded && result.kind == doir.core.components.semantics.ComptimeKind.entity && result.entity != ecrs.registry.invalidEntity) {
		if (!recordUserTypeFormerMemo(evaluation, traceSite, callee, values, result.entity, formerSensitivity)) return Folding.failed;
	}
	return outcome;
}

private bool isUserTypeFormer(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto store = evaluation.store;
	if (!doir.core.evaluation.hasBody(*store, callee)) return false;
	const typeOf = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (typeOf is null) return false;
	immutable fnType = through(*store, typeOf.type);
	if (doir.core.types.shapeOf(*store, fnType) != doir.core.types.Shape.function_) return false;
	char[256] stdBuf;
	if (stdPath(evaluation, callee, stdBuf).length != 0
		&& (doir.core.types.flagsAt(evaluation, fnType, doir.core.positions.end) & doir.core.components.ast.Flags.Inline) != 0)
		return false;
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	if (returned is null || through(*store, returned.type) != doir.core.resolution.builtinNamed(evaluation, "type"))
		return false;
	ecrs.registry.EntityId cursor = callee;
	foreach (_; 0 .. doir.core.limits.maxNesting) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, cursor);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity) return true;
		cursor = parent.parent;
		if (const parentType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, cursor)) {
			if (doir.core.types.shapeOf(*store, through(*store, parentType.type)) == doir.core.types.Shape.function_)
				return false;
		}
	}
	return false;
}

private bool collectEntityFormerArgs(ref const ecrs.context.Context store, const(doir.core.components.semantics.Comptime)[] values, ecrs.registry.EntityId[] buffer) {
	if (values.length > buffer.length) return false;
	foreach (i, argument; values) {
		if (argument.kind != doir.core.components.semantics.ComptimeKind.entity || argument.entity == ecrs.registry.invalidEntity)
			return false;
		buffer[i] = through(store, argument.entity);
	}
	return true;
}

private ecrs.registry.EntityId lookupUserTypeFormerMemo(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values) {
	ecrs.registry.EntityId[32] entityArgs;
	if (collectEntityFormerArgs(*evaluation.store, values, entityArgs[]))
		return doir.core.types.formerResult(*evaluation.store, callee, entityArgs[0 .. values.length]);
	return findLocalTypeMemo(evaluation, site, declaration, callee, values);
}

private bool recordUserTypeFormerMemo(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId origin, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, ecrs.registry.EntityId resultEntity, uint sensitivity) {
	auto store = evaluation.store;
	immutable resolved = through(*store, resultEntity);
	foreach (argument; values)
		if (argument.kind == doir.core.components.semantics.ComptimeKind.entity && argument.entity != ecrs.registry.invalidEntity && through(*store, argument.entity) == resolved)
			return true;
	ecrs.registry.EntityId[32] entityArgs;
	if (collectEntityFormerArgs(*store, values, entityArgs[])) {
		if (doir.core.types.formerResult(*store, callee, entityArgs[0 .. values.length]) != ecrs.registry.invalidEntity)
			return true;
		if (!doir.core.types.rememberFormerResult(*store, callee, entityArgs[0 .. values.length], resolved)
			|| !doir.core.evaluation.wrote!(doir.core.types.FormerResults)(evaluation, callee)) {
			evaluation.refused = true;
			return false;
		}
		return true;
	}
	if (findLocalTypeMemo(evaluation, origin, origin, callee, values) != ecrs.registry.invalidEntity) return true;
	return recordLocalTypeMemo(evaluation, callee, resolved, values, origin, sensitivity);
}

private Folding fromHookResult(doir.core.host.HookResult outcome) {
	final switch (outcome) {
		case doir.core.host.HookResult.done: return Folding.folded;
		case doir.core.host.HookResult.failed: return Folding.failed;
		case doir.core.host.HookResult.pending: return Folding.pending;
	}
}

// Dispatches a `compiler.levels.bind_query` call through `evaluation.demand.evalBoundQuery` (`Q-Library`).
private Folding foldBoundQuery(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result) {
	if (evaluation.demand.evalBoundQuery is null || !ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*evaluation.store, callee))
		return Folding.notACall;
	return fromHookResult(evaluation.demand.evalBoundQuery(evaluation.demand.boundQueryContext, evaluation, site, declaration, callee, values.ptr, values.length, &result));
}

// Folds a comptime aggregate constructor, recording field values in `ComptimeAggregate` for `compiler.field_of` and `compiler.attributes.set` (`TF-Construct`, `AT-Core`).
private Folding foldAggregateConstructor(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, size_t depth, bool freshHolder, ref doir.core.components.semantics.Comptime result) {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, callee, fields)) return Folding.failed;
	immutable isUnion = (doir.core.types.flagsAt(evaluation, callee, doir.core.positions.end) & doir.core.components.ast.Flags.Union) != 0;
	immutable expected = isUnion ? (fp.dynarray.size(fields) > 0 ? 1 : 0) : fp.dynarray.size(fields);
	if (values.length != expected) return Folding.pending;
	auto store = evaluation.store;
	ecrs.registry.EntityId holder = declaration;
	if (freshHolder || depth > 0) {
		holder = doir.core.evaluation.createEntity(evaluation, site);
		if (holder == ecrs.registry.invalidEntity
			|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, holder, doir.core.components.ast.TypeOf([callee]))
			|| !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, holder, doir.core.components.semantics.MadeFor([site]))) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	doir.core.components.semantics.ComptimeAggregate aggregate;
	bool ownsAggregate = true;
	scope(exit) if (ownsAggregate) aggregate.finalize();
	foreach (item; values) {
		if (!fp.dynarray.pushBack(aggregate.items, item)) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	if (!ecrs.context.setComponent!(doir.core.components.semantics.ComptimeAggregate)(*store, holder, aggregate)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	ownsAggregate = false;
	if (!doir.core.evaluation.wrote!(doir.core.components.semantics.ComptimeAggregate)(evaluation, holder)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	result = doir.core.components.semantics.Comptime([holder], 0, doir.core.components.semantics.ComptimeKind.entity);
	return Folding.folded;
}

// A number a hook handed back untyped takes the type `declaration` declares, so a primitive reading its width can use it (C-Interpret).
private void typeByDestination(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ref doir.core.components.semantics.Comptime value) {
	immutable number = value.kind == doir.core.components.semantics.ComptimeKind.integer
		|| value.kind == doir.core.components.semantics.ComptimeKind.float_
		|| value.kind == doir.core.components.semantics.ComptimeKind.vector
		|| doir.core.components.semantics.isWideNumberKind(value.kind);
	if (!number || value.entity != ecrs.registry.invalidEntity) return;
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, declaration);
	if (declared !is null) {
		ecrs.registry.EntityId target = through(*evaluation.store, declared.type);
		if (evaluation.typeHook !is null) target = evaluation.typeHook(evaluation.typeContext, target);
		value.entity = target;
	}
}

// Captures remaining pack arguments into a `PackValue` entity bound to `parameter` (`F-Pack`, `IL-Pack`).
private bool bindPackParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId parameter, const(doir.core.components.semantics.Comptime)[] values, const(ecrs.registry.EntityId)[] sources, size_t start, ref Frame frame) {
	immutable remaining = values.length - start;
	if (remaining > doir.core.limits.maxPack) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Pack: pack has more elements than IL-Pack allows", "pass at most 256 elements to a variadic pack parameter");
		return false;
	}
	immutable packEntity = doir.core.evaluation.createEntity(evaluation, site);
	if (packEntity == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return false;
	}
	doir.core.components.semantics.PackValue packValue;
	foreach (i; start .. values.length) {
		immutable source = i < sources.length ? sources[i] : ecrs.registry.invalidEntity;
		if (!fp.dynarray.pushBack(packValue.items, doir.core.components.semantics.PackItem([source], values[i]))) {
			fp.dynarray.free(packValue.items);
			evaluation.refused = true;
			return false;
		}
	}
	if (!ecrs.context.setComponent!(doir.core.components.semantics.PackValue)(*evaluation.store, packEntity, packValue)
		|| !fp.dynarray.pushBack(frame.bound, Bound(parameter, doir.core.components.semantics.Comptime([packEntity], 0, doir.core.components.semantics.ComptimeKind.entity), packEntity))) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

// Binds `callee`'s deduced type parameters from bound arguments and, for return-deduced parameters, `callEntity`'s declared type (`D-Deduce`).
private bool bindDeducedParameters(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId functionType, const(ecrs.registry.EntityId)[] parameters, ecrs.registry.EntityId deduced, ref Frame frame) {
	auto store = evaluation.store;
	const returnType = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	foreach (parameter; parameters) {
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written is null || through(*store, written.type) != deduced) continue;
		ecrs.registry.EntityId deducedType = ecrs.registry.invalidEntity;
		foreach (ref blockEntity; fp.dynarray.slice(frame.bound)) {
			const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, blockEntity.entity);
			if (typed is null || through(*store, typed.type) != parameter) continue;
			if ((blockEntity.value.kind == doir.core.components.semantics.ComptimeKind.integer || blockEntity.value.kind == doir.core.components.semantics.ComptimeKind.float_ || blockEntity.value.kind == doir.core.components.semantics.ComptimeKind.pointer || blockEntity.value.kind == doir.core.components.semantics.ComptimeKind.vector || doir.core.components.semantics.isWideNumberKind(blockEntity.value.kind)) && blockEntity.value.entity != ecrs.registry.invalidEntity)
				deducedType = blockEntity.value.entity;
			else if (blockEntity.source != ecrs.registry.invalidEntity)
				if (const sourceType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, blockEntity.source))
					deducedType = through(*store, sourceType.type);
			if (deducedType != ecrs.registry.invalidEntity) break;
		}
		if (deducedType == ecrs.registry.invalidEntity && returnType !is null && through(*store, returnType.type) == parameter) {
			if (const callType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callEntity))
				deducedType = through(*store, callType.type);
		}
		if (deducedType == ecrs.registry.invalidEntity) continue;
		if (evaluation.typeHook !is null)
			deducedType = through(*store, evaluation.typeHook(evaluation.typeContext, deducedType));
		if (!fp.dynarray.pushBack(frame.bound, Bound(parameter, doir.core.components.semantics.Comptime([deducedType], 0, doir.core.components.semantics.ComptimeKind.entity)))) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}

// Binds `callee`'s explicit parameters to `values`, in order, in `frame`; false if they do not match.
private bool bindParameters(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, const(ecrs.registry.EntityId)[] sources, ref Frame frame) {
	auto store = evaluation.store;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (type is null) return false;
	immutable functionType = through(*store, type.type);
	if (doir.core.types.shapeOf(*store, functionType) != doir.core.types.Shape.function_) return false;
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	immutable packType = doir.core.resolution.builtinNamed(evaluation, "pack");
	auto parameters = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType).related);
	size_t next = 0;
	foreach (parameter; parameters) {
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		immutable paramType = written is null ? ecrs.registry.invalidEntity : through(*store, written.type);
		if (paramType == deduced) continue;
		if (paramType == packType && packType != ecrs.registry.invalidEntity) {
			if (!bindPackParameter(evaluation, site, parameter, values, sources, next, frame)) return false;
			next = values.length;
			continue;
		}
		if (next >= values.length) {
			doir.core.types.demand(evaluation, parameter);
			const defaultVal = valueOf(evaluation, parameter);
			if (defaultVal.isNull) return false;
			if (!fp.dynarray.pushBack(frame.bound, Bound(parameter, defaultVal.get, parameter))) {
				evaluation.refused = true;
				return false;
			}
			continue;
		}
		immutable source = next < sources.length ? sources[next] : ecrs.registry.invalidEntity;
		if (!fp.dynarray.pushBack(frame.bound, Bound(parameter, values[next++], source))) {
			evaluation.refused = true;
			return false;
		}
	}
	if (!bindDeducedParameters(evaluation, callEntity, functionType, parameters, deduced, frame)) return false;
	return next == values.length;
}

private bool sameComptimeArg(ref const ecrs.context.Context store, ref const doir.core.components.semantics.Comptime left, ref const doir.core.components.semantics.Comptime right) {
	if (left.kind != right.kind || left.bits != right.bits) return false;
	if (left.kind == doir.core.components.semantics.ComptimeKind.entity)
		return through(store, left.entity) == through(store, right.entity);
	return left.entity == right.entity;
}

private bool isEntityOnEvalStack(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	foreach (ref frame; fp.dynarray.slice(evaluation.stack))
		if (frame.entity == target) return true;
	return false;
}

private ecrs.registry.EntityId findLocalTypeMemo(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, ecrs.registry.EntityId templateType, const(doir.core.components.semantics.Comptime)[] arguments) {
	auto store = evaluation.store;
	foreach (ref entry; fp.dynarray.slice(evaluation.localTypeMemos)) {
		if (entry.templateType != templateType || fp.dynarray.size(entry.arguments) != arguments.length) continue;
		bool matched = true;
		foreach (i; 0 .. arguments.length)
			if (!sameComptimeArg(*store, entry.arguments[i], arguments[i])) {
				matched = false;
				break;
			}
		if (matched) {
			immutable instance = entry.instance;
			immutable origin = entry.origin;
			immutable sensitivity = entry.targetSensitivity;
			if (sensitivity != doir.core.evaluation.TargetSensitivity.none)
				doir.core.evaluation.recordTargetSensitivity(evaluation, sensitivity, site);
			if (origin != ecrs.registry.invalidEntity && origin != site && origin != declaration
				&& evaluation.demand.ensureEvaluated !is null && !isEntityOnEvalStack(evaluation, origin))
				cast(void) evaluation.demand.ensureEvaluated(evaluation.demand.context, origin);
			return instance;
		}
	}
	return ecrs.registry.invalidEntity;
}

private bool recordLocalTypeMemo(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId templateType, ecrs.registry.EntityId instance, const(doir.core.components.semantics.Comptime)[] arguments, ecrs.registry.EntityId origin = ecrs.registry.invalidEntity, uint sensitivity = doir.core.evaluation.TargetSensitivity.none) {
	doir.core.evaluation.LocalTypeMemo entry;
	entry.templateType = templateType;
	entry.instance = instance;
	entry.origin = origin;
	entry.targetSensitivity = sensitivity;
	foreach (argument; arguments) {
		doir.core.components.semantics.Comptime normalized = argument;
		if (normalized.kind == doir.core.components.semantics.ComptimeKind.entity && normalized.entity != ecrs.registry.invalidEntity)
			normalized.entity = through(*evaluation.store, normalized.entity);
		if (!fp.dynarray.pushBack(entry.arguments, normalized)) {
			fp.dynarray.free(entry.arguments);
			evaluation.refused = true;
			return false;
		}
	}
	if (!fp.dynarray.pushBack(evaluation.localTypeMemos, entry)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private ecrs.registry.EntityId resolveLocalTypeRef(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId rawType) {
	if (rawType == ecrs.registry.invalidEntity) return rawType;
	ecrs.registry.EntityId resolved = through(*evaluation.store, rawType);
	if (evaluation.typeHook !is null)
		resolved = through(*evaluation.store, evaluation.typeHook(evaluation.typeContext, resolved));
	return resolved;
}

private bool copyCommonTypeMetadata(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId templateType, ecrs.registry.EntityId cloned) {
	auto store = evaluation.store;
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	immutable templateDef = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, templateType);
	bool ok = ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, cloned, templateDef)
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, cloned, doir.core.components.ast.TypeOf([typeBuiltin]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, cloned, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeDefinition)(evaluation, cloned)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, cloned)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, cloned);
	if (ok)
		if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, templateType))
			ok = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, cloned, *name)
				&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, cloned);
	immutable flags = doir.core.types.flagsAt(evaluation, templateType, doir.core.positions.end);
	if (ok && flags != 0)
		ok = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, cloned, doir.core.components.ast.Flags(flags))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, cloned);
	return ok;
}

private Folding specializeLocalAggregate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId templateType, ref const Frame frame, ref doir.core.components.semantics.Comptime value) {
	immutable cached = findLocalTypeMemo(evaluation, site, ecrs.registry.invalidEntity, templateType, frame.callArgs);
	if (cached != ecrs.registry.invalidEntity) {
		value = doir.core.components.semantics.Comptime([cached], 0, doir.core.components.semantics.ComptimeKind.entity);
		return Folding.folded;
	}
	auto store = evaluation.store;
	immutable cloned = doir.core.evaluation.createEntity(evaluation, site);
	if (cloned == ecrs.registry.invalidEntity || !copyCommonTypeMetadata(evaluation, site, templateType, cloned)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) srcFields;
	scope(exit) fp.dynarray.free(srcFields);
	foreach (item; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, templateType).related))
		if (!fp.dynarray.pushBack(srcFields, item)) {
			evaluation.refused = true;
			return Folding.failed;
		}
	auto clonedBlock = ecrs.context.ensureComponent!(doir.core.components.ast.Block)(*store, cloned);
	if (clonedBlock is null) {
		evaluation.refused = true;
		return Folding.failed;
	}
	foreach (srcField; fp.dynarray.slice(srcFields)) {
		doir.core.types.demand(evaluation, srcField);
		immutable clonedField = doir.core.evaluation.createEntity(evaluation, site);
		if (clonedField == ecrs.registry.invalidEntity) {
			evaluation.refused = true;
			return Folding.failed;
		}
		bool fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, clonedField, doir.core.components.ast.Parent([cloned]))
			&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, clonedField, doir.core.components.semantics.MadeFor([site]))
			&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, clonedField)
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, clonedField);
		if (fieldOk)
			if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, srcField))
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, clonedField, *name)
					&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, clonedField);
		if (fieldOk)
			if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, srcField))
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, clonedField, *flags)
					&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, clonedField);
		if (fieldOk)
			if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, srcField)) {
				immutable resolvedType = resolveLocalTypeRef(evaluation, typed.type);
				fieldOk = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, clonedField, doir.core.components.ast.TypeOf([resolvedType]))
					&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, clonedField);
			}
		clonedBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, cloned);
		if (!fieldOk || clonedBlock is null || !fp.dynarray.pushBack(clonedBlock.related, clonedField)) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	if (!doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, cloned) || !recordLocalTypeMemo(evaluation, templateType, cloned, frame.callArgs)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	value = doir.core.components.semantics.Comptime([cloned], 0, doir.core.components.semantics.ComptimeKind.entity);
	return Folding.folded;
}

private ecrs.registry.EntityId cloneLocalParam(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId cloned, ecrs.registry.EntityId srcParam, const(ecrs.registry.EntityId)[] srcSlice, const(ecrs.registry.EntityId)[] newSlice) {
	auto store = evaluation.store;
	doir.core.types.demand(evaluation, srcParam);
	immutable clonedParam = doir.core.evaluation.createEntity(evaluation, site);
	if (clonedParam == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	bool paramOk = ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, clonedParam, doir.core.components.ast.Parent([cloned]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, clonedParam, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, clonedParam)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, clonedParam);
	if (paramOk)
		if (const name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, srcParam))
			paramOk = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, clonedParam, *name)
				&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, clonedParam);
	if (paramOk)
		if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, srcParam))
			paramOk = ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, clonedParam, *flags)
				&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, clonedParam);
	if (paramOk)
		if (const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, srcParam)) {
			immutable refIdx = fp.algorithms.find(srcSlice, through(*store, typed.type));
			immutable resolvedType = (refIdx != fp.pointer.notFound && refIdx < newSlice.length)
				? newSlice[refIdx] : resolveLocalTypeRef(evaluation, typed.type);
			paramOk = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, clonedParam, doir.core.components.ast.TypeOf([resolvedType]))
				&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, clonedParam);
		}
	return paramOk ? clonedParam : ecrs.registry.invalidEntity;
}

private Folding specializeLocalFunctionType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId templateType, ref const Frame frame, ref doir.core.components.semantics.Comptime value) {
	immutable cached = findLocalTypeMemo(evaluation, site, ecrs.registry.invalidEntity, templateType, frame.callArgs);
	if (cached != ecrs.registry.invalidEntity) {
		value = doir.core.components.semantics.Comptime([cached], 0, doir.core.components.semantics.ComptimeKind.entity);
		return Folding.folded;
	}
	auto store = evaluation.store;
	immutable cloned = doir.core.evaluation.createEntity(evaluation, site);
	if (cloned == ecrs.registry.invalidEntity || !copyCommonTypeMetadata(evaluation, site, templateType, cloned)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) srcParams, newParams;
	scope(exit) {
		fp.dynarray.free(srcParams);
		fp.dynarray.free(newParams);
	}
	foreach (item; fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, templateType).related))
		if (!fp.dynarray.pushBack(srcParams, item)) {
			evaluation.refused = true;
			return Folding.failed;
		}
	if (ecrs.context.ensureComponent!(doir.core.components.ast.FunctionInputs)(*store, cloned) is null) {
		evaluation.refused = true;
		return Folding.failed;
	}
	const srcSlice = fp.dynarray.slice(srcParams);
	foreach (srcParam; srcSlice) {
		immutable clonedParam = cloneLocalParam(evaluation, site, cloned, srcParam, srcSlice, fp.dynarray.slice(newParams));
		auto clonedInputs = ecrs.context.findForWriting!(doir.core.components.ast.FunctionInputs)(*store, cloned);
		if (clonedParam == ecrs.registry.invalidEntity || clonedInputs is null || !fp.dynarray.pushBack(clonedInputs.related, clonedParam) || !fp.dynarray.pushBack(newParams, clonedParam)) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	bool ok = doir.core.evaluation.wrote!(doir.core.components.ast.FunctionInputs)(evaluation, cloned);
	if (ok)
		if (const returnType = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, templateType)) {
			immutable refIdx = fp.algorithms.find(srcSlice, through(*store, returnType.type));
			immutable resolvedRet = (refIdx != fp.pointer.notFound && refIdx < fp.dynarray.size(newParams))
				? newParams[refIdx] : resolveLocalTypeRef(evaluation, returnType.type);
			ok = ecrs.context.setComponent!(doir.core.components.ast.FunctionReturn)(*store, cloned, doir.core.components.ast.FunctionReturn([resolvedRet]))
				&& doir.core.evaluation.wrote!(doir.core.components.ast.FunctionReturn)(evaluation, cloned);
		}
	if (!ok || !recordLocalTypeMemo(evaluation, templateType, cloned, frame.callArgs)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	value = doir.core.components.semantics.Comptime([cloned], 0, doir.core.components.semantics.ComptimeKind.entity);
	return Folding.folded;
}

// Folds `entries` in order until std's `terminator` (`return` or `block_result`) yields a value, splicing comptime `std.if` blocks (C-Splice).
// bounded: `IL-Chain`, the depth `inline` asserts
private Folding runDeclarations(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(ecrs.registry.EntityId)[] entries, string terminator, ref Frame frame, size_t depth, ref doir.core.components.semantics.Comptime result) {
	auto store = evaluation.store;
	foreach (entity; entries) {
		// A body's declarations are resolved as declarations; their values are folded here, once per call.
		doir.core.types.demand(evaluation, entity);
		doir.core.components.semantics.Comptime value;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) {
			if (doir.core.types.shapeOf(*store, entity) != doir.core.types.Shape.aggregate) continue;
			immutable spec = specializeLocalAggregate(evaluation, site, entity, frame, value);
			if (spec != Folding.folded) return spec;
		} else if (auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity)) {
			char[256] buffer;
			const resolvedCallee = through(*store, call.callee);
			const path = pathBelowStd(evaluation, resolvedCallee, buffer);
			auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
			auto arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
			char[128] builtinBuf;
			immutable isTerminator = path == terminator || (path.length == 0 && doir.core.profile.builtinPath(evaluation, resolvedCallee, builtinBuf) == terminator);
			if (isTerminator) {
				const handed = arguments.length != 1 ? typeof(valueIn(evaluation, null, entity)).init : valueIn(evaluation, &frame, arguments[0]);
				if (handed.isNull) return Folding.pending;
				result = handed.get;
				return Folding.folded;
			}
			if (path == "if") {
				if (arguments.length != 3) return Folding.pending;
				auto condition = valueIn(evaluation, &frame, arguments[0]);
				if (condition.isNull || condition.get.kind != doir.core.components.semantics.ComptimeKind.integer) return Folding.pending;
				auto chosen = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, condition.get.bits ? arguments[1] : arguments[2]);
				if (chosen is null) return Folding.pending;
				if (depth + 1 > evaluation.chainLimit) {
					cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Chain: comptime calls nest deeper than IL-Chain allows", depthHint); // a refusal sets `refused`
					return Folding.failed;
				}
				immutable spliced = runDeclarations(evaluation, site, fp.dynarray.slice(chosen.related), "block_result", frame, depth + 1, value);
				if (spliced != Folding.folded) return spliced;
			} else {
				immutable folded = foldCall(evaluation, site, entity, &frame, depth, value);
				if (folded != Folding.folded) return folded;
				typeByDestination(evaluation, entity, value);
				const stmtFlags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
				if (terminator == "return" && stmtFlags !is null && (stmtFlags.flags & doir.core.components.ast.Flags.Tail) != 0) {
					result = value;
					return Folding.folded;
				}
			}
		} else if (doir.core.types.shapeOf(*store, entity) == doir.core.types.Shape.function_) {
			immutable spec = specializeLocalFunctionType(evaluation, site, entity, frame, value);
			if (spec != Folding.folded) return spec;
		} else {
			auto named = valueIn(evaluation, &frame, entity);
			if (named.isNull) {
				if (const refVal = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*store, entity)) {
					immutable resolved = doir.core.resolution.lookup(evaluation, entity, refVal.name, null);
					if (resolved.outcome == doir.core.resolution.Outcome.found)
						named = valueIn(evaluation, &frame, resolved.entity);
				}
			}
			if (named.isNull) return Folding.pending;
			value = named.get;
		}
		if (!fp.dynarray.pushBack(frame.bound, Bound(entity, value))) {
			evaluation.refused = true;
			return Folding.failed;
		}
	}
	return Folding.pending;
}

// Inlines `callee`'s straight-line body with its parameters bound to `values`, folding each declaration in order until `std.return` (C-Inline).
// bounded: `IL-Chain`, the depth it asserts
private Folding inline(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callEntity, ecrs.registry.EntityId callee, const(doir.core.components.semantics.Comptime)[] values, const(ecrs.registry.EntityId)[] sources, size_t depth, ref doir.core.components.semantics.Comptime result) {
	auto store = evaluation.store;
	if (!doir.core.evaluation.hasBody(*store, callee)) return Folding.pending;
	if (!doir.core.evaluation.ensureBodyHydrated(evaluation, callee)) return Folding.failed;
	auto body_ = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, callee);
	if (body_ is null) return Folding.pending;
	if (depth > evaluation.chainLimit) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "IL-Chain: comptime calls nest deeper than IL-Chain allows", depthHint); // a refusal sets `refused`
		return Folding.failed;
	}
	Frame frame;
	frame.callArgs = values;
	scope(exit) fp.dynarray.free(frame.bound);
	immutable priorDiagnostics = fp.dynarray.size(evaluation.diagnostics);
	if (!bindParameters(evaluation, site, callEntity, callee, values, sources, frame)) return (evaluation.refused || fp.dynarray.size(evaluation.diagnostics) > priorDiagnostics) ? Folding.failed : Folding.pending;
	if (!fp.dynarray.pushBack(evaluation.inlinedCalls, callEntity)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	auto memory = evaluation.activeComptimeMemory !is null ? evaluation.activeComptimeMemory : &evaluation.comptimeMemory;
	immutable shareCallerFrame = depth > 1
		&& (calleeFlags(evaluation, callEntity) & doir.core.components.ast.Flags.Inline) != 0;
	if (!shareCallerFrame) doir.core.std.memory.enterFrame(*memory);
	FrameTypeContext typeContext;
	typeContext = FrameTypeContext(&evaluation, &frame, evaluation.typeHook, evaluation.typeContext);
	evaluation.typeHook = &frameTypeHook;
	evaluation.typeContext = &typeContext;
	scope(exit) {
		evaluation.typeHook = typeContext.savedHook;
		evaluation.typeContext = typeContext.savedContext;
		if (!shareCallerFrame) doir.core.std.memory.exitFrame(*memory);
		cast(void) fp.dynarray.removeLast(evaluation.inlinedCalls, 1);
	}
	return runDeclarations(evaluation, site, fp.dynarray.slice(body_.related), "return", frame, depth, result);
}

// Whether `declaration` is inside a function's body, where it is folded per call rather than where it is declared.
private bool insideBody(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = declaration;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		at = parent.parent;
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, at);
		if (type !is null && doir.core.types.shapeOf(*store, through(*store, type.type)) == doir.core.types.Shape.function_ && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, at)) return true;
	}
	return false;
}

private struct FrameProbeContext {
	doir.core.evaluation.Evaluation* evaluation = null;
	const(Frame)* frame = null;
}

private std.typecons.Nullable!(doir.core.components.semantics.Comptime) frameProbeLookup(void* rawContext, ecrs.registry.EntityId entity) {
	auto context = cast(FrameProbeContext*) rawContext;
	return valueIn(*context.evaluation, context.frame, entity);
}

private ecrs.registry.EntityId compilesReturnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto store = evaluation.store;
	const typed = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, callee);
	if (typed is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.demandThrough(evaluation, typed.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, fnType);
	return returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type);
}

private Folding foldCompilesCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId callee, ecrs.registry.EntityId probeArgument, const(Frame)* frame, size_t depth, ref doir.core.components.semantics.Comptime result) {
	auto store = evaluation.store;
	ecrs.registry.EntityId probeEntity = through(*store, probeArgument);
	if (frame !is null) {
		const boundArg = valueIn(evaluation, frame, probeArgument);
		if (!boundArg.isNull && boundArg.get.kind == doir.core.components.semantics.ComptimeKind.entity && boundArg.get.entity != ecrs.registry.invalidEntity)
			probeEntity = through(*store, boundArg.get.entity);
	}
	FrameProbeContext frameContext;
	frameContext = FrameProbeContext(&evaluation, frame);
	doir.core.compiles.ProbeContext probeContext;
	if (frame !is null) {
		probeContext.context = &frameContext;
		probeContext.lookupComptime = &frameProbeLookup;
	}
	final switch (doir.core.compiles.probeBlock(evaluation, site, probeEntity, probeContext, depth + 1)) {
		case doir.core.compiles.ProbeResult.compiles:
			result = doir.core.components.semantics.Comptime([compilesReturnType(evaluation, callee)], 1UL, doir.core.components.semantics.ComptimeKind.integer);
			return Folding.folded;
		case doir.core.compiles.ProbeResult.fails:
			result = doir.core.components.semantics.Comptime([compilesReturnType(evaluation, callee)], 0UL, doir.core.components.semantics.ComptimeKind.integer);
			return Folding.folded;
		case doir.core.compiles.ProbeResult.perSpecialization:
			return Folding.pending;
		case doir.core.compiles.ProbeResult.refused:
			return Folding.failed;
	}
}

// Pure target capability queries (`T-Optional`) and `compiles` probes (`C-Compiles`) fold even inside a function body so `C-Splice` skips untaken branches during semantic evaluation.
private bool isTargetAvailabilityCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, declaration);
	if (call is null) return false;
	immutable callee = through(*evaluation.store, call.callee);
	char[256] buffer;
	const path = pathBelowStd(evaluation, callee, buffer);
	if (path == "numbers.integer_available" || path == "numbers.float_available" || path == "numbers.bfloat_available" || path == "variadic.available" || path == "compiles")
		return true;
	char[128] builtinBuf;
	return doir.core.profile.builtinPath(evaluation, callee, builtinBuf) == "compiles";
}

/// Folds the call `declaration` holds where it is declared, if every argument is a comptime value (`C-Call`), writing its value as its `Comptime` and making it an alias of a type or function it hands back (`A-Bind`).
/// Its callee and arguments must already be resolved and typed.
/// Returns `Folding.notACall` for a declaration that calls nothing, `Folding.pending` for one inside a function body, with an argument the core does not know at comptime, or needing a comptime host, and `Folding.failed` for one that cannot fold, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store)) == Folding.notACall);
/// ---
Folding fold(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return Folding.notACall;
	// A pre-evaluated `.bin.doir` module (`FrozenRoot`) already carries its folded `Comptime` values; never re-run side-effecting builtins like `compiler.sections.make` on it.
	if (ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(*store, declaration)
		&& ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, doir.core.modifiers.rootOf(*store, declaration)))
		return Folding.folded;
	if (evaluation.strings is null) return Folding.pending;
	if (insideBody(evaluation, declaration) && !isTargetAvailabilityCall(evaluation, declaration)) return Folding.pending;
	// A never-comptime callee is never folded where the compiler would emit the call (C-Call, C-Interpret).
	if (calleeFlags(evaluation, declaration) & doir.core.components.ast.Flags.NeverComptime) return Folding.pending;
	immutable priorSteps = evaluation.steps;
	scope(exit) if (priorSteps == 0) evaluation.steps = 0;
	doir.core.components.semantics.Comptime value;
	immutable site = declaration;
	immutable folded = foldCall(evaluation, site, declaration, null, 0, value);
	if (folded != Folding.folded) return folded;
	typeByDestination(evaluation, declaration, value);
	if (!ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, declaration, value) || !doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, declaration)) {
		evaluation.refused = true;
		return Folding.failed;
	}
	if (value.kind != doir.core.components.semantics.ComptimeKind.entity || value.entity == declaration) return Folding.folded;
	// A type, function, `_`, or overload_set destination aliases the returned entity (A-Bind, FP-Bind, TF-Overload); other destinations keep it as a `std.meta.entity` handle.
	auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*store, declaration);
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, declaration);
	immutable placeholder = written !is null && doir.core.strings.text(*evaluation.strings, written.name) == "_";
	immutable resolvedDest = type is null ? ecrs.registry.invalidEntity : through(*store, type.type);
	immutable typed = resolvedDest == doir.core.resolution.builtinNamed(evaluation, "type");
	immutable functionDest = resolvedDest != ecrs.registry.invalidEntity && doir.core.types.shapeOf(*store, resolvedDest) == doir.core.types.Shape.function_;
	immutable overloadSet = doir.core.modifiers.isOverloadSet(*store, value.entity);
	if (!placeholder && !typed && !functionDest && !overloadSet) return Folding.folded;
	if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, declaration, doir.core.components.ast.Alias([value.entity])) && doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, declaration)) return Folding.folded;
	evaluation.refused = true;
	return Folding.failed;
}


/// The flags of the function type the callee of the call `declaration` holds is declared with, such as `NeverComptime` (`C-Call`); 0 if it has none.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = A resolved call.
///
/// Returns: The flags, as `doir.core.components.ast.Flags` bits.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(calleeFlags(evaluation, ecrs.context.addEntity(store)) == 0);
/// ---
ulong calleeFlags(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return 0;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, through(*store, call.callee));
	if (type is null) return 0;
	return doir.core.types.flagsAt(evaluation, through(*store, type.type), doir.core.positions.end);
}

// Whether `declaration` is in `evaluation.program`'s root, directly or through blocks, never through a function body or namespace.
private bool inProgram(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = declaration;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return false;
		if (parent.parent == evaluation.program) return true;
		at = parent.parent;
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, at);
		if (type is null || through(*store, type.type) != doir.core.resolution.builtinNamed(evaluation, "block")) return false;
	}
	return false;
}

/// Whether `declaration` is a line of a function body that lowering runs per call, so not folding where it is declared leaves nothing pending (`C-Inline`, `L-Lower`): only with `evaluation.program` set.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = A declaration.
///
/// Returns: True if it is folded or lowered per call.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!isPerCall(evaluation, ecrs.context.addEntity(store)));
/// ---
bool isPerCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	return evaluation.program != ecrs.registry.invalidEntity && insideBody(evaluation, declaration);
}

/// Whether the typed call `declaration` holds, which did not fold, runs as code (`C-Call`, `L-Entry`): it is a line of `evaluation.program`'s root or of a block in it, not of a function body, and its callee is never comptime, is std's `block_result`, `return`, `if`, `while` or `for`, or is passed a `Runtime` argument.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = A typed call that did not fold.
///
/// Returns: True if it is runtime code.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!isRuntimeCall(evaluation, ecrs.context.addEntity(store)));
/// ---
bool isRuntimeCall(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	if (evaluation.program == ecrs.registry.invalidEntity) return false;
	if (!inProgram(evaluation, declaration) || !ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, declaration)) return false;
	if (calleeFlags(evaluation, declaration) & (doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.RuntimeVariadic)) return true;
	// A block's terminator hands its value back where lowering splices the block, and control flow runs blocks (B-Inline, B-If, B-Loop).
	char[256] buffer;
	immutable callee = through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, declaration).callee);
	const path = pathBelowStd(evaluation, callee, buffer);
	if (path == "block_result" || path == "return" || path == "if" || path == "while" || path == "for") return true;
	char[128] builtinBuf;
	const builtinPath = doir.core.profile.builtinPath(evaluation, callee, builtinBuf);
	if (builtinPath == "block_result" || builtinPath == "return") return true;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	if (inputs is null) return false;
	foreach (argument; fp.dynarray.slice(inputs.related))
		if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, through(*store, argument))) return true;
	return false;
}

private bool isTypeCallee(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, callee);
	if (declared is null) return false;
	immutable ty = through(*evaluation.store, declared.type);
	return ty == doir.core.resolution.builtinNamed(evaluation, "type")
		|| ty == doir.core.resolution.builtinNamed(evaluation, "deduced_type");
}

/// Folds the call `declaration` holds with its explicit arguments' values given, wherever it is declared, as lowering folds a comptime line of a body it inlines (`C-Call`, `C-Inline`).
/// A builtin given a runtime value receives its binding (`C-Valid`).
///
/// Params:
///   evaluation = The evaluation state.
///   site = Where a diagnostic goes.
///   declaration = A resolved and typed call.
///   values = Its explicit arguments' values, in order.
///   result = Where its value goes.
///
/// Returns: How the fold went.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.core.components.semantics.Comptime result;
/// immutable line = ecrs.context.addEntity(store);
/// assert(foldCallWith(evaluation, line, line, null, result) == Folding.notACall);
/// ---
Folding foldCallWith(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId declaration, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result) {
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, declaration);
	if (call is null) return Folding.notACall;
	if (evaluation.strings is null) return Folding.pending;
	immutable priorSteps = evaluation.steps;
	scope(exit) if (priorSteps == 0) evaluation.steps = 0;
	ecrs.registry.EntityId callee = through(*evaluation.store, call.callee);
	if (evaluation.typeHook !is null && isTypeCallee(evaluation, callee))
		callee = through(*evaluation.store, evaluation.typeHook(evaluation.typeContext, callee));
	immutable folded = dispatch(evaluation, site, declaration, callee, values, null, 0, true, result);
	if (folded == Folding.folded) typeByDestination(evaluation, declaration, result);
	return folded;
}

// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;
	static import doir.core.semantics;

	private enum builtinText = "type : type = {}\ndeduced_type : type = {}\nnamespace : type = {}\nblock : type = {}\ncompiler : namespace = {\n\tentity : type = {}\n\tbase_type : type\n\tpointer : type\n\t%1b : u64 = 1\n\t%64b : u64 = 64\n\tbit : type = base_type(%1b, %1b)\n\tu64 : type = base_type(%64b, %64b)\n\treturn : (T: deduced type, value: T) -> T\n\tblock_result : (T: deduced type, value: T) -> T\n\tfield_of : (T: deduced type, value: T, field: entity) -> _\n"
		~ "\tattributes : namespace = {\n\t\thas : (target: entity, id: u64) -> bit\n\t\tget : (target: entity, id: u64) -> _\n\t\tflags : type = {\n\t\t\tbits : u64\n\t\t}\n\t\ttype_definition : type = {\n\t\t\tsize_bits : u64\n\t\t\talign_bits : u64\n\t\t\tstride_bits : u64\n\t\t\tunique : u64\n\t\t}\n\t}\n"
		~ "\tbuilder : namespace = {\n\t\tapply_flag : (target: entity, flag_bit: u64) -> entity\n\t}\n}\n";

	// A std with the hooks and a wrapper of each kind the tests fold, over two integer types.
	private enum stdText = "%1 : std.u64 = 1\n%8 : std.u64 = 8\n%64 : std.u64 = 64\n"
		~ "std : namespace = {\n\tu1 : type = compiler.base_type(%1, %1)\n\tu8 : type = compiler.base_type(%8, %8)\n\tu64 : type = compiler.base_type(%64, %64)\n\tbytes : type = compiler.pointer(u8)\n"
		~ "\tmeta : namespace = {\n\t\tentity : type = {}\n\t\tentity_of : (T: deduced type, v: T) -> entity\n\t\tfrom_entity : (e: entity) -> type\n"
		~ "\t\ttypes : namespace = {\n\t\t\tpointer : (e: entity) -> entity\n"
		~ "\t\t\tpacked : (e: entity) -> entity = {\n\t\t\t\tbit : u64 = 128\n\t\t\t\tout : entity = compiler.builder.apply_flag(e, bit)\n\t\t\t\t_ : _ = std.return(out)\n\t\t\t}\n"
		~ "\t\t\tis_packed : (e: entity) -> u1 = {\n\t\t\t\tid : u64 = 2\n\t\t\t\thas_f : u1 = compiler.attributes.has(e, id)\n"
		~ "\t\t\t\tcheck : block = {\n\t\t\t\t\tinfo : compiler.attributes.flags = compiler.attributes.get(e, id)\n\t\t\t\t\tbits_field : entity = entity_of(compiler.attributes.flags.bits)\n\t\t\t\t\tbits : u64 = compiler.field_of(info, bits_field)\n\t\t\t\t\tmask : u64 = 128\n\t\t\t\t\tmasked : u64 = std.bitwise_and(bits, mask)\n\t\t\t\t\tzero : u64 = 0\n\t\t\t\t\tmatches : u1 = std.integer.is_not_equal(masked, zero)\n\t\t\t\t\t_ : _ = std.block_result(matches)\n\t\t\t\t}\n"
		~ "\t\t\t\tabsent : block = {\n\t\t\t\t\tno : u1 = 0\n\t\t\t\t\t_ : _ = std.block_result(no)\n\t\t\t\t}\n\t\t\t\tout : u1 = std.if(has_f, check, absent)\n\t\t\t\t_ : _ = std.return(out)\n\t\t\t}\n"
		~ "\t\t\tis_same_type : (a: entity, b: entity) -> u1\n"
		~ "\t\t\tsize_bits : (e: entity) -> u64 = {\n\t\t\t\tid : u64 = 8\n\t\t\t\tinfo : compiler.attributes.type_definition = compiler.attributes.get(e, id)\n\t\t\t\tsize_field : entity = entity_of(compiler.attributes.type_definition.size_bits)\n\t\t\t\tout : u64 = compiler.field_of(info, size_field)\n\t\t\t\t_ : _ = std.return(out)\n\t\t\t}\n"
		~ "\t\t}\n\t}\n"
		~ "\ttypes : namespace = {\n\t\tpointer : (in: type) -> type = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tout_entity : meta.entity = meta.types.pointer(e)\n\t\t\tout : type = meta.from_entity(out_entity)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tpacked : (in: type) -> type = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tout_entity : meta.entity = meta.types.packed(e)\n\t\t\tout : type = meta.from_entity(out_entity)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tis_packed : (in: type) -> u1 = {\n\t\t\te : meta.entity = meta.entity_of(in)\n\t\t\tanswer : u1 = meta.types.is_packed(e)\n\t\t\t_ : _ = std.return(answer)\n\t\t}\n"
		~ "\t\tbranching : (in: type) -> type = {\n\t\t\tchoice : block = {\n\t\t\t\t_ : _ = std.block_result(in)\n\t\t\t}\n\t\t\tflag : u1\n\t\t\tpicked : type = std.if(flag, choice, choice)\n\t\t\t_ : _ = std.return(picked)\n\t\t}\n"
		~ "\t\tpick : (flag: u1) -> u8 = {\n\t\t\tyes : block = {\n\t\t\t\tone : u8 = 1\n\t\t\t\t_ : _ = std.block_result(one)\n\t\t\t}\n\t\t\tno : block = {\n\t\t\t\tzero : u8 = 0\n\t\t\t\t_ : _ = std.block_result(zero)\n\t\t\t}\n\t\t\tout : u8 = std.if(flag, yes, no)\n\t\t\t_ : _ = std.return(out)\n\t\t}\n"
		~ "\t\tforever : (in: type) -> type = {\n\t\t\tagain : type = std.types.forever(in)\n\t\t\t_ : _ = std.return(again)\n\t\t}\n\t}\n"
		~ "\tdiagnostics : namespace = {\n\t\tassert : (condition: u1, message: bytes)\n\t}\n\treturn : (T: deduced type, value: T) -> T\n\tblock_result : (T: deduced type, value: T) -> T\n\tif : (condition: u1, then: block, else: block) -> _\n"
		~ "\tbitwise_and : (T: deduced type, a: T, b: T) -> T\n"
		~ "\tinteger : namespace = {\n\t\tadd : (T: deduced type, a: T, b: T) -> T\n\t\tdivide : (T: deduced type, a: T, b: T) -> T\n\t\tis_less : (T: deduced type, a: T, b: T) -> u1\n\t\tis_not_equal : (T: deduced type, a: T, b: T) -> u1\n\t}\n}\n";

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId root;
	}

	private void setUp(ref Fixture fixture, const(char)[] text) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.root = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "doir.core.evaluation.addLevel(f.evaluation, f.root)");

		assert(doir.core.evaluation.addLevel(fixture.evaluation, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, stdText).get.root), "doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.p...");

		assert(doir.core.evaluation.addLevel(fixture.evaluation, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, builtinText).get.root), "doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.p...");

	}

	private void tearDown(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	private ecrs.registry.EntityId entry(ref Fixture fixture, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, fixture.root).related[i];
	}
}

@system unittest { // hooks and straight-line wrappers fold, the destination aliasing a former's result, and modifiers are read where they are applied
	Fixture fixture;
	setUp(fixture, "record : type = {\n\ta : std_u8\n}\nstd_u8 : alias = std.u8\n"
		~ "first : type = std.types.pointer(std.u8)\nsecond : type = std.types.pointer(std.u8)\n"
		~ "before : std.u1 = std.types.is_packed(record)\n_ : type = std.types.packed(record)\n"
		~ "after : std.u1 = std.types.is_packed(record)\nfe : std.meta.entity = std.meta.entity_of(first)\n"
		~ "se : std.meta.entity = std.meta.entity_of(second)\nsame : std.u1 = std.meta.types.is_same_type(fe, se)\n"
		~ "re : std.meta.entity = std.meta.entity_of(record)\nbits : std.u64 = std.meta.types.size_bits(re)\n");
	scope(exit) tearDown(fixture);
	foreach (i; 0 .. 12) assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, i), null), "declaration evaluates");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

	immutable first = through(fixture.store, entry(fixture, 2)), second = through(fixture.store, entry(fixture, 3));
	assert(first == second, "one pointer per pointee, and each destination an alias of it (TF-Memo, A-Bind)");
	assert(doir.core.types.shapeOf(fixture.store, first) == doir.core.types.Shape.pointer, "one pointer per pointee, and each destination an alias of it (TF-Memo, A-Bind)");

	assert(valueOf(fixture.evaluation, entry(fixture, 4)).get.bits == 0, "a read above the modifier sees the type unmodified (M-Lexical)");
	assert(valueOf(fixture.evaluation, entry(fixture, 6)).get.bits == 1, "a read above the modifier sees the type unmodified (M-Lexical)");

	assert(valueOf(fixture.evaluation, entry(fixture, 9)).get.bits == 1, "the two pointers are one type");
	assert(valueOf(fixture.evaluation, entry(fixture, 9)).get.entity == doir.core.types.through(fixture.store, ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(fixture.store, entry(fixture, 9)).type), "and a hook's untyped number takes its destination's type (C-Interpret)");

	assert(valueOf(fixture.evaluation, entry(fixture, 11)).get.bits == 8, "a packed record of one u8 is eight bits");
}

@system unittest { // a failed comptime assertion names its message; control flow and unimplemented hooks wait for a host; recursion stops at the chain limit
	Fixture fixture;
	setUp(fixture, "no : std.u1 = 0\nyes : std.u1 = 1\nmessage : std.bytes = \"T-Case: this must fail\"\n"
		~ "_ : std.u1 = std.diagnostics.assert(yes, message)\n_ : std.u1 = std.diagnostics.assert(no, message)\n"
		~ "branched : type = std.types.branching(std.u8)\nlooped : type = std.types.forever(std.u8)\n"
		~ "picked : std.u8 = std.types.pick(yes)\ntwo : std.u8 = 250\nten : std.u8 = 10\nzero : std.u8 = 0\n"
		~ "sum : std.u8 = std.integer.add(two, ten)\nless : std.u1 = std.integer.is_less(ten, two)\n"
		~ "broken : std.u8 = std.integer.divide(two, zero)\n");
	scope(exit) tearDown(fixture);
	fixture.evaluation.chainLimit = 8;
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 3), null), "a true comptime assertion is nothing");
	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "a true comptime assertion is nothing");

	assert(!doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 4), null), "!doir.core.semantics.evaluate(f.evaluation, entry(f, 4), null)");

	auto failed = fixture.evaluation.diagnostics[0];
	assert(fp.string.slice(failed.message) == "DG-Assert: T-Case: this must fail", "fp.string.slice(failed.message) == \"DG-Assert: T-Case: this ...");
	assert(fp.string.slice(failed.hint) == doir.core.host.assertionHint, "fp.string.slice(failed.hint) == doir.core.host.assertionHint");
	assert(failed.subject == entry(fixture, 4), "failed.subject == entry(f, 4)");

	fixture.evaluation.pendingAt = ecrs.registry.invalidEntity;
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 5), null), "a body with a block waits for a comptime host");
	assert(fixture.evaluation.pendingAt != ecrs.registry.invalidEntity, "a body with a block waits for a comptime host");
	assert(!ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(fixture.store, entry(fixture, 5)), "a body with a block waits for a comptime host");

	assert(!doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 6), null), "!doir.core.semantics.evaluate(f.evaluation, entry(f, 6), null)");

	auto deep = fixture.evaluation.diagnostics[fp.dynarray.size(fixture.evaluation.diagnostics) - 1];
	assert(fp.string.startsWith(fp.string.slice(deep.message), "IL-Chain: "), "fp.string.startsWith(fp.string.slice(deep.message), \"IL-Chai...");
	assert(fp.string.slice(deep.hint) == depthHint, "fp.string.slice(deep.hint) == depthHint");

	// A comptime `std.if` splices the block it picks (C-Splice), and primitives run with the spec's semantics at the operands' width (C-Interpret).
	foreach (i; 7 .. 13) assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, i), null), "primitive declaration evaluates");
	assert(valueOf(fixture.evaluation, entry(fixture, 7)).get.bits == 1, "valueOf(f.evaluation, entry(f, 7)).get.bits == 1");

	assert(valueOf(fixture.evaluation, entry(fixture, 11)).get.bits == 4, "250 + 10 wraps at 8 bits (N-Wrap)");
	assert(valueOf(fixture.evaluation, entry(fixture, 12)).get.bits == 1, "10 is less than 250 as a u8");
	assert(!doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 13), null), "!doir.core.semantics.evaluate(f.evaluation, entry(f, 13), null)");

	auto undefined = fixture.evaluation.diagnostics[fp.dynarray.size(fixture.evaluation.diagnostics) - 1];
	assert(fp.string.startsWith(fp.string.slice(undefined.message), "N-Undefined: "), "fp.string.startsWith(fp.string.slice(undefined.message), \"N-...");
	assert(fp.string.slice(undefined.hint) == doir.core.host.undefinedHint, "fp.string.slice(undefined.hint) == doir.core.host.undefinedHint");
	assert(undefined.subject == entry(fixture, 13), "undefined.subject == entry(f, 13)");

}

@system unittest { // a bodyless `compiler` builtin folds through `builtinHook` once one is set, and waits for a host while none is (H-Boot, P-Full)
	static extern(C) doir.core.host.HookResult identity(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @nogc nothrow {
		++*cast(size_t*) (cast(doir.core.evaluation.Evaluation*) host).builtinContext;
		if (count != 1) return doir.core.host.HookResult.failed;
		*result = arguments[0];
		return doir.core.host.HookResult.done;
	}
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable program = doir.core.parse.parse(store, strings, positions, "held : type = {}\nfirst : type = compiler.identity(held)\nsecond : type = compiler.identity(held)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nnamespace : type = {}\ncompiler : namespace = {\n\tidentity : (v: type) -> type\n}\n").get.root;
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, program), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	assert(doir.core.semantics.evaluate(evaluation, entries[0], null), "the held type evaluates");

	assert(doir.core.semantics.evaluate(evaluation, entries[1], null), "an unhooked builtin waits rather than fails");
	assert(evaluation.pendingAt != ecrs.registry.invalidEntity, "with no hook the call waits for a host");
	assert(!ecrs.context.hasComponent!(doir.core.components.semantics.Comptime)(store, entries[1]), "with no hook nothing is folded");

	size_t calls;
	calls = 0;
	evaluation.builtinHook = &identity;
	evaluation.builtinContext = &calls;
	assert(doir.core.semantics.evaluate(evaluation, entries[2], null), "a hooked builtin folds");
	assert(calls == 1, "the hook runs once for the one call");
	assert(through(store, entries[2]) == entries[0], "the type the hook hands back is aliased (A-Bind)");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "folding through the hook reports nothing");
}

@system unittest { // `compiler.block_result` terminates a spliced `std.if` block during comptime folding without invoking `builtinHook` (C-Splice, H-Boot)
	static extern(C) doir.core.host.HookResult rejectBuiltin(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t, doir.core.components.semantics.Comptime*) @nogc nothrow {
		doir.core.evaluation.pending(*cast(doir.core.evaluation.Evaluation*) host, call, "unexpected builtinHook call");
		return doir.core.host.HookResult.pending;
	}
	Fixture fixture;
	setUp(fixture, "choose : (flag: std.u1) -> std.u8 = {\n"
		~ "\tyes : block = {\n\t\ta : std.u8 = 7\n\t\t_ : _ = compiler.block_result(a)\n\t}\n"
		~ "\tno : block = {\n\t\tb : std.u8 = 9\n\t\t_ : _ = compiler.block_result(b)\n\t}\n"
		~ "\tout : std.u8 = std.if(flag, yes, no)\n\t_ : _ = compiler.return(out)\n}\n"
		~ "f0 : std.u1 = 0\nr0 : std.u8 = choose(f0)\n");
	scope(exit) tearDown(fixture);
	fixture.evaluation.program = fixture.root;
	fixture.evaluation.builtinHook = &rejectBuiltin;
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 2), null), "comptime call using compiler.block_result evaluates");
	assert(fixture.evaluation.pendingAt == ecrs.registry.invalidEntity, "compiler.block_result folds without pending or calling builtinHook");
	assert(valueOf(fixture.evaluation, entry(fixture, 2)).get.bits == 9, "else branch result is returned");
}

@system unittest { // user type formers memoize in FormerResults (TF-Memo), support D-Assert inversion, and comptime inline accepts F-Default
	Fixture fixture;
	setUp(fixture,
		"make_pair : (A: type, B: type) -> type = {\n"
		~ "\tpair : type = {\n\t\tfirst : A\n\t\tsecond : B\n\t}\n"
		~ "\t_ : _ = std.return(pair)\n}\n"
		~ "p1 : type = make_pair(std.u8, std.u64)\n"
		~ "p2 : type = make_pair(std.u8, std.u64)\n"
		~ "add_def : (a: std.u8, b: std.u8 = 10) -> std.u8 = {\n"
		~ "\tsum : std.u8 = std.integer.add(a, b)\n\t_ : _ = std.return(sum)\n}\n"
		~ "five : std.u8 = 5\n"
		~ "def_res : std.u8 = add_def(five)\n");
	scope(exit) tearDown(fixture);
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 1), null), "first make_pair call evaluates");
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 2), null), "second make_pair call evaluates");
	immutable t1 = through(fixture.store, entry(fixture, 1));
	immutable t2 = through(fixture.store, entry(fixture, 2));
	assert(t1 == t2, "user type former returns the same memoized entity (TF-Memo)");
	const callArgs = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(fixture.store, entry(fixture, 1)).related);
	immutable ecrs.registry.EntityId[2] pairArgs = [through(fixture.store, callArgs[0]), through(fixture.store, callArgs[1])];
	assert(doir.core.types.formerResult(fixture.store, entry(fixture, 0), pairArgs[]) == t1, "user type former records FormerResults for D-Assert inversion");
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, 5), null), "comptime call omitting F-Default evaluates");
	assert(valueOf(fixture.evaluation, entry(fixture, 5)).get.bits == 15, "comptime call uses default parameter value");
}
