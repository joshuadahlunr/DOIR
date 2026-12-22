/// Irreducible numeric query, conversion, pack, source-location decoding, and diagnostic `HostServices` hooks used by `doir.core.host` (`H-Services`, `AT-Source`, `DG-Report`, `F-Access`, `RF-Args`, `T-Optional`).
module doir.core.host_reflection;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.locations;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.std.numbers;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.string;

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

private doir.core.positions.Position positionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*evaluation.store, site);
	return key is null ? doir.core.positions.end : key.at;
}

private ecrs.registry.EntityId typeArgument(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] arguments, size_t index) {
	if (index < arguments.length && arguments[index].kind == doir.core.components.semantics.ComptimeKind.entity) {
		immutable resolved = doir.core.types.demandThrough(evaluation, arguments[index].entity);
		if (doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.none) return resolved;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Ctor: a type is expected here, and this is a value", "pass a type, a name bound to one, or a type former's result");
	return ecrs.registry.invalidEntity;
}

private doir.core.std.numbers.Number numberOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	immutable layout = doir.core.types.layoutOf(evaluation, typeEntity);
	if (layout.isNull || doir.core.types.shapeOf(*evaluation.store, typeEntity) != doir.core.types.Shape.base)
		return doir.core.std.numbers.Number.init;
	if (layout.get.size == 0 || (layout.get.size > 64 && layout.get.size != 128))
		return doir.core.std.numbers.Number.init;
	immutable flags = doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end);
	return doir.core.std.numbers.Number(
		layout.get.size,
		(flags & doir.core.components.ast.Flags.Signed) != 0,
		(flags & doir.core.components.ast.Flags.Float) != 0,
		(flags & doir.core.components.ast.Flags.BFloat) != 0,
		(flags & doir.core.components.ast.Flags.ExtendedFloat) != 0,
	);
}

private ecrs.registry.EntityId returnTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId prototype) {
	auto store = evaluation.store;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, prototype);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable functionType = doir.core.types.demandThrough(evaluation, declared.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	if (returned is null) return ecrs.registry.invalidEntity;
	return doir.core.types.demandThrough(evaluation, returned.type);
}


// --- Group A: numeric queries, stage, float predicates, reinterpret, copy ----

/// Package-internal `HostServices` hook `isComptimeEvaluationHook`.
package(doir.core) extern(C) doir.core.host.HookResult isComptimeEvaluationHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	if (count != 0) return doir.core.host.HookResult.pending;
	immutable flag = evaluationOf(host).loweringRuntime ? 0UL : 1UL;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], flag, doir.core.components.semantics.ComptimeKind.integer));
}

private const(char)[] integerFeaturePath(ulong bits, bool signed) {
	if (signed) {
		switch (bits) {
			case 8: return "machine.i8";
			case 16: return "machine.i16";
			case 32: return "machine.i32";
			case 64: return "machine.i64";
			case 128: return "machine.i128";
			default: return null;
		}
	}
	switch (bits) {
		case 1: return "machine.u1";
		case 8: return "machine.u8";
		case 16: return "machine.u16";
		case 32: return "machine.u32";
		case 64: return "machine.u64";
		case 128: return "machine.u128";
		default: return null;
	}
}

private const(char)[] floatFeaturePath(ulong bits) {
	switch (bits) {
		case 16: return "machine.f16";
		case 32: return "machine.f32";
		case 64: return "machine.f64";
		case 80: return "machine.f80";
		default: return null;
	}
}

private const(char)[] bfloatFeaturePath(ulong bits) {
	return bits == 16 ? "machine.bf16" : null;
}

private struct MachineFeatureCheck {
	bool hasMachine;
	bool available;
}

private MachineFeatureCheck targetMachineFeatureAvailable(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] featurePath) {
	if (evaluation.strings is null) return MachineFeatureCheck.init;
	immutable machineId = doir.core.strings.find(*evaluation.strings, "machine");
	if (machineId == doir.core.strings.unnamed) return MachineFeatureCheck.init;
	if (doir.core.resolution.lookup(evaluation, site, machineId, null).outcome != doir.core.resolution.Outcome.found)
		return MachineFeatureCheck.init;
	if (featurePath.length == 0) return MachineFeatureCheck(true, false);
	immutable featureId = doir.core.strings.intern(*evaluation.strings, featurePath);
	if (featureId == doir.core.strings.unnamed) {
		evaluation.refused = true;
		return MachineFeatureCheck(true, false);
	}
	return MachineFeatureCheck(true, doir.core.resolution.lookup(evaluation, site, featureId, null).outcome == doir.core.resolution.Outcome.found);
}

/// Package-internal `HostServices` hook `integerAvailableHook`.
package(doir.core) extern(C) doir.core.host.HookResult integerAvailableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable isSigned = given[1].bits != 0;
	bool available;
	if (host !is null) {
		auto evaluation = &evaluationOf(host);
		doir.core.evaluation.recordTargetSensitivity(*evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		immutable check = targetMachineFeatureAvailable(*evaluation, site, integerFeaturePath(given[0].bits, isSigned));
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		available = check.hasMachine
			? check.available
			: doir.core.std.numbers.integerAvailable(given[0].bits, isSigned ? doir.core.std.numbers.Signedness.signed : doir.core.std.numbers.Signedness.unsigned);
	} else {
		available = doir.core.std.numbers.integerAvailable(given[0].bits, isSigned ? doir.core.std.numbers.Signedness.signed : doir.core.std.numbers.Signedness.unsigned);
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], available ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `floatAvailableHook`.
package(doir.core) extern(C) doir.core.host.HookResult floatAvailableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	bool available;
	if (host !is null) {
		auto evaluation = &evaluationOf(host);
		doir.core.evaluation.recordTargetSensitivity(*evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		immutable check = targetMachineFeatureAvailable(*evaluation, site, floatFeaturePath(given[0].bits));
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		available = check.hasMachine ? check.available : doir.core.std.numbers.floatAvailable(given[0].bits);
	} else {
		available = doir.core.std.numbers.floatAvailable(given[0].bits);
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], available ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `bfloatAvailableHook`.
package(doir.core) extern(C) doir.core.host.HookResult bfloatAvailableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	bool available;
	if (host !is null) {
		auto evaluation = &evaluationOf(host);
		doir.core.evaluation.recordTargetSensitivity(*evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		immutable check = targetMachineFeatureAvailable(*evaluation, site, bfloatFeaturePath(given[0].bits));
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		available = check.hasMachine ? check.available : doir.core.std.numbers.bfloatAvailable(given[0].bits);
	} else {
		available = doir.core.std.numbers.bfloatAvailable(given[0].bits);
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], available ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `variadicAvailableHook`.
package(doir.core) extern(C) doir.core.host.HookResult variadicAvailableHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	if (count != 0) return doir.core.host.HookResult.pending;
	bool available = false;
	if (host !is null) {
		auto evaluation = &evaluationOf(host);
		doir.core.evaluation.recordTargetSensitivity(*evaluation, doir.core.evaluation.TargetSensitivity.pointerWidth, site);
		immutable check = targetMachineFeatureAvailable(*evaluation, site, "machine.va_list");
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		available = check.hasMachine && check.available;
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], available ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

private enum FloatUnaryKind : ubyte { squareRoot, isInfinite, isNotANumber }

private doir.core.host.HookResult floatUnaryWide(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId prototype, const doir.core.components.semantics.Comptime input, FloatUnaryKind kind, doir.core.components.semantics.Comptime* result) {
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	ubyte[16] raw;
	if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, input.bits, raw))
		return doir.core.host.HookResult.pending;
	immutable value = doir.core.wide_numbers.f80FromBytes(raw);
	if (kind == FloatUnaryKind.squareRoot) {
		immutable root = doir.core.wide_numbers.f80Sqrt(value);
		ulong idBits;
		idBits = 0;
		if (!doir.core.wide_numbers.internWideBytes(*evaluation.strings, doir.core.wide_numbers.f80ToBytes(root), idBits)) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
		return answer(result, doir.core.components.semantics.Comptime([input.entity], idBits, doir.core.components.semantics.ComptimeKind.wideFloat));
	}
	immutable ulong bit = kind == FloatUnaryKind.isInfinite
		? (doir.core.wide_numbers.f80IsInf(value) ? 1UL : 0UL)
		: (doir.core.wide_numbers.f80IsNaN(value) ? 1UL : 0UL);
	immutable retType = returnTypeOf(evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], bit, doir.core.components.semantics.ComptimeKind.integer));
}

private doir.core.host.HookResult floatUnary(void* host, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, FloatUnaryKind kind, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length != 1 || given[0].entity == ecrs.registry.invalidEntity)
		return doir.core.host.HookResult.pending;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.wideFloat)
		return floatUnaryWide(*evaluation, prototype, given[0], kind, result);
	if (given[0].kind != doir.core.components.semantics.ComptimeKind.float_)
		return doir.core.host.HookResult.pending;
	immutable number = numberOf(*evaluation, given[0].entity);
	doir.core.std.numbers.Answer computed;
	final switch (kind) {
		case FloatUnaryKind.squareRoot:
			computed = doir.core.std.numbers.squareRoot(number, given[0].bits);
			break;
		case FloatUnaryKind.isInfinite:
			computed = doir.core.std.numbers.isInfinite(number, given[0].bits);
			break;
		case FloatUnaryKind.isNotANumber:
			computed = doir.core.std.numbers.isNotANumber(number, given[0].bits);
			break;
	}
	if (computed.status != doir.core.std.numbers.Status.defined) return doir.core.host.HookResult.pending;
	if (kind == FloatUnaryKind.squareRoot)
		return answer(result, doir.core.components.semantics.Comptime([given[0].entity], computed.bits, doir.core.components.semantics.ComptimeKind.float_));
	immutable retType = returnTypeOf(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], computed.bits, doir.core.components.semantics.ComptimeKind.integer));
}

// wrapper: C-ABI table entry for `square_root`
/// Package-internal `HostServices` hook `squareRootHook`.
package(doir.core) extern(C) doir.core.host.HookResult squareRootHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return floatUnary(host, prototype, argumentsOf(arguments, count), FloatUnaryKind.squareRoot, result);
}

// wrapper: C-ABI table entry for `is_infinite`
/// Package-internal `HostServices` hook `isInfiniteHook`.
package(doir.core) extern(C) doir.core.host.HookResult isInfiniteHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return floatUnary(host, prototype, argumentsOf(arguments, count), FloatUnaryKind.isInfinite, result);
}

// wrapper: C-ABI table entry for `is_not_a_number`
/// Package-internal `HostServices` hook `isNotANumberHook`.
package(doir.core) extern(C) doir.core.host.HookResult isNotANumberHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return floatUnary(host, prototype, argumentsOf(arguments, count), FloatUnaryKind.isNotANumber, result);
}

/// Package-internal `HostServices` hook `wouldOverflowTruncateHook`.
package(doir.core) extern(C) doir.core.host.HookResult wouldOverflowTruncateHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	ecrs.registry.EntityId targetType = ecrs.registry.invalidEntity;
	doir.core.components.semantics.Comptime input;
	if (given.length == 2 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity
		&& (given[1].kind == doir.core.components.semantics.ComptimeKind.integer || given[1].kind == doir.core.components.semantics.ComptimeKind.wideInteger)) {
		targetType = doir.core.types.demandThrough(*evaluation, given[0].entity);
		input = given[1];
	} else if (given.length == 1 && (given[0].kind == doir.core.components.semantics.ComptimeKind.integer || given[0].kind == doir.core.components.semantics.ComptimeKind.wideInteger)) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
		if (declared !is null) targetType = doir.core.types.demandThrough(*evaluation, declared.type);
		input = given[0];
	} else {
		return doir.core.host.HookResult.pending;
	}
	if (targetType == ecrs.registry.invalidEntity || input.entity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	immutable from = numberOf(*evaluation, input.entity);
	immutable into = numberOf(*evaluation, targetType);
	if (input.kind == doir.core.components.semantics.ComptimeKind.wideInteger) {
		if (from.width != 128 || from.float_ || into.float_ || into.width == 0 || evaluation.strings is null)
			return doir.core.host.HookResult.pending;
		ubyte[16] raw;
		if (!doir.core.wide_numbers.readWideBytes(*evaluation.strings, input.bits, raw))
			return doir.core.host.HookResult.pending;
		immutable fromSign = from.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
		immutable toSign = into.signed ? doir.core.wide_numbers.Signedness.signed : doir.core.wide_numbers.Signedness.unsigned;
		immutable bool overflows = doir.core.wide_numbers.wouldOverflowTruncate128(doir.core.wide_numbers.u128FromBytes(raw), fromSign, into.width, toSign);
		immutable retType = returnTypeOf(*evaluation, prototype);
		return answer(result, doir.core.components.semantics.Comptime([retType], overflows ? 1UL : 0UL, doir.core.components.semantics.ComptimeKind.integer));
	}
	immutable computed = doir.core.std.numbers.wouldOverflowTruncate(from, into, input.bits);
	if (computed.status != doir.core.std.numbers.Status.defined) {
		cast(void) site;
		return doir.core.host.HookResult.pending;
	}
	immutable retType = returnTypeOf(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], computed.bits, doir.core.components.semantics.ComptimeKind.integer));
}

private doir.core.host.HookResult reinterpretSymbolicPointer(
	ref doir.core.evaluation.Evaluation evaluation,
	ecrs.registry.EntityId site,
	const doir.core.components.semantics.Comptime input,
	ecrs.registry.EntityId toType,
	doir.core.components.semantics.Comptime* result,
) {
	immutable toLayout = doir.core.types.layoutOf(evaluation, toType);
	if (toLayout.isNull) return doir.core.host.HookResult.failed;
	immutable ulong ptrBits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : size_t.sizeof * 8;
	if (ptrBits != toLayout.get.size) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "N-Convert: `reinterpret_bits` requires source and destination types of equal bit size", "convert between types of identical size, or use `widen`, `truncate`, or `float_convert`");
		return doir.core.host.HookResult.failed;
	}
	immutable shape = doir.core.types.shapeOf(*evaluation.store, toType);
	const toPtr = shape == doir.core.types.Shape.pointer ? ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, toType) : null;
	if (shape != doir.core.types.Shape.pointer || (toPtr !is null && toPtr.kind == doir.core.components.types.PointerKind.vector))
		return doir.core.host.HookResult.pending;
	return answer(result, input);
}

/// Package-internal `HostServices` hook `reinterpretBitsHook`.
package(doir.core) extern(C) doir.core.host.HookResult reinterpretBitsHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	const destTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
	if (destTypeComp is null) return doir.core.host.HookResult.pending;
	ecrs.registry.EntityId toType = doir.core.types.demandThrough(*evaluation, destTypeComp.type);
	if (evaluation.typeHook !is null) toType = evaluation.typeHook(evaluation.typeContext, toType);
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer
		|| given[0].kind == doir.core.components.semantics.ComptimeKind.bytes)
		return reinterpretSymbolicPointer(*evaluation, site, given[0], toType, result);
	if (given[0].entity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	immutable fromLayout = doir.core.types.layoutOf(*evaluation, given[0].entity);
	immutable toLayout = doir.core.types.layoutOf(*evaluation, toType);
	if (fromLayout.isNull || toLayout.isNull) return doir.core.host.HookResult.failed;
	if (fromLayout.get.size != toLayout.get.size) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-Convert: `reinterpret_bits` requires source and destination types of equal bit size", "convert between types of identical size, or use `widen`, `truncate`, or `float_convert`");
		return doir.core.host.HookResult.failed;
	}
	immutable flags = doir.core.types.flagsAt(*evaluation, toType, doir.core.positions.end);
	immutable shape = doir.core.types.shapeOf(*evaluation.store, toType);
	const toPtr = shape == doir.core.types.Shape.pointer ? ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, toType) : null;
	immutable toIsVector = toPtr !is null && toPtr.kind == doir.core.components.types.PointerKind.vector;
	immutable toIsWideScalar = shape == doir.core.types.Shape.base && toLayout.get.size == 128;
	immutable fromIsInterned128 = given[0].kind == doir.core.components.semantics.ComptimeKind.vector
		|| doir.core.components.semantics.isWideNumberKind(given[0].kind);
	if (toIsWideScalar && fromIsInterned128) {
		immutable wideKind = (flags & doir.core.components.ast.Flags.Float) != 0
			? doir.core.components.semantics.ComptimeKind.wideFloat : doir.core.components.semantics.ComptimeKind.wideInteger;
		return answer(result, doir.core.components.semantics.Comptime([toType], given[0].bits, wideKind));
	}
	if (toIsVector && fromIsInterned128)
		return answer(result, doir.core.components.semantics.Comptime([toType], given[0].bits, doir.core.components.semantics.ComptimeKind.vector));
	if (toIsVector && (given[0].kind == doir.core.components.semantics.ComptimeKind.integer || given[0].kind == doir.core.components.semantics.ComptimeKind.float_)) {
		immutable size_t byteWidth = cast(size_t) ((toLayout.get.size + 7) / 8);
		if (byteWidth > 8) return doir.core.host.HookResult.pending;
		ubyte[8] raw;
		foreach (i; 0 .. byteWidth) raw[i] = cast(ubyte) ((given[0].bits >> (i * 8)) & 0xFF);
		doir.core.components.semantics.Comptime packed;
		if (!doir.core.std.vector.writeVectorValue(*evaluation, toType, raw[0 .. byteWidth], packed))
			return doir.core.host.HookResult.failed;
		return answer(result, packed);
	}
	auto kind = doir.core.components.semantics.ComptimeKind.integer;
	if (shape == doir.core.types.Shape.base && (flags & doir.core.components.ast.Flags.Float) != 0)
		kind = doir.core.components.semantics.ComptimeKind.float_;
	else if (shape == doir.core.types.Shape.pointer && !toIsVector)
		kind = doir.core.components.semantics.ComptimeKind.pointer;
	if (given[0].kind == doir.core.components.semantics.ComptimeKind.vector) {
		immutable size_t byteWidth = cast(size_t) ((toLayout.get.size + 7) / 8);
		if (byteWidth > 8) return doir.core.host.HookResult.pending;
		ubyte[8] raw;
		if (!doir.core.std.vector.readVectorBytes(*evaluation, given[0], raw[0 .. byteWidth]))
			return doir.core.host.HookResult.pending;
		ulong unpacked = 0;
		foreach (i; 0 .. byteWidth) unpacked |= cast(ulong) raw[i] << (i * 8);
		return answer(result, doir.core.components.semantics.Comptime([toType], unpacked, kind));
	}
	return answer(result, doir.core.components.semantics.Comptime([toType], given[0].bits, kind));
}

/// Package-internal `HostServices` hook `copyHook`.
package(doir.core) extern(C) doir.core.host.HookResult copyHook(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	const given = argumentsOf(arguments, count);
	if (given.length == 2) return answer(result, given[1]);
	if (given.length == 1) return answer(result, given[0]);
	return doir.core.host.HookResult.pending;
}


// --- Group B: irreducible reflection hooks -----------------------------------

/// Package-internal `HostServices` hook `thisFileHook`, returning the enclosing file's root scope entity (`AT-Inherit`).
package(doir.core) extern(C) doir.core.host.HookResult thisFileHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (count != 0) return doir.core.host.HookResult.pending;
	ecrs.registry.EntityId at = site != ecrs.registry.invalidEntity ? site : call;
	if (at == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		if (const loweredFrom = ecrs.context.findComponent!(doir.core.components.lowering.LoweredFrom)(*evaluation.store, at)) {
			if (loweredFrom.source != ecrs.registry.invalidEntity && loweredFrom.source != at) {
				at = loweredFrom.source;
				continue;
			}
		}
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, at);
		if (parent is null || parent.parent == ecrs.registry.invalidEntity || parent.parent == at) break;
		at = parent.parent;
	}
	return answer(result, doir.core.components.semantics.Comptime([at], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `callBeingInlinedHook`.
package(doir.core) extern(C) doir.core.host.HookResult callBeingInlinedHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)*, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (count != 0) return doir.core.host.HookResult.pending;
	immutable depth = fp.dynarray.size(evaluation.inlinedCalls);
	if (depth == 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Args: `meta.call_being_inlined` is only valid inside an inlined comptime call", "call `meta.call_being_inlined` from an always-inline or comptime-folded function");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([evaluation.inlinedCalls[depth - 1]], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `convertsImplicitlyHook`.
package(doir.core) extern(C) doir.core.host.HookResult convertsImplicitlyHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	immutable firstType = typeArgument(*evaluation, site, given, 0);
	if (firstType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	immutable secondType = typeArgument(*evaluation, site, given, 1);
	if (secondType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	bool converts = doir.core.types.equivalent(*evaluation, firstType, secondType);
	if (!converts) {
		const firstPtr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, firstType);
		const secondPtr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*evaluation.store, secondType);
		if (firstPtr !is null && secondPtr !is null && firstPtr.kind == doir.core.components.types.PointerKind.pointer && secondPtr.kind == doir.core.components.types.PointerKind.pointer) {
			immutable secondFlags = doir.core.types.flagsAt(*evaluation, secondType, positionOf(*evaluation, site));
			if ((secondFlags & doir.core.components.ast.Flags.ReadOnly) != 0)
				converts = doir.core.types.equivalent(*evaluation, firstPtr.pointee, secondPtr.pointee);
		}
	}
	if (evaluation.refused) return doir.core.host.HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], converts ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}


// --- Group B: source locations and diagnostics -------------------------------

private bool resolveLocationValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ref doir.core.components.types.SourceLocationValue output) {
	auto store = evaluation.store;
	if (evaluation.strings is null) return false;
	if (const stored = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*store, target)) {
		output = *stored;
		return true;
	}
	if (const annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(*store, target)) {
		const lc = annotated.location;
		output.file = doir.core.strings.intern(*evaluation.strings, lc.file);
		output.startLine = lc.start.line;
		output.startColumn = lc.start.column;
		output.endLine = lc.end.line;
		output.endColumn = lc.end.column;
		return true;
	}
	immutable range = doir.core.locations.rootRange(*store, target);
	if (range.isNull) return false;
	const file = doir.core.evaluation.fileOf(evaluation, range.get.root);
	if (file is null) return false;
	const path = fp.string.slice(file.path);
	const text = fp.string.slice(file.text);
	output.file = doir.core.strings.intern(*evaluation.strings, path);
	output.startByte = range.get.start;
	output.endByte = range.get.end;
	if (range.get.end <= text.length) {
		const resolved = diagnose.resolve(diagnose.Location(diagnose.ByteRange(path, range.get.start, range.get.end)), text);
		output.startLine = resolved.lineColumn.start.line;
		output.startColumn = resolved.lineColumn.start.column;
		output.endLine = resolved.lineColumn.end.line;
		output.endColumn = resolved.lineColumn.end.column;
	}
	return true;
}

private enum LocationPart : ubyte { startLine, startColumn, endLine, endColumn }

private bool locationValueOf(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime operand, ref doir.core.components.types.SourceLocationValue output) {
	if (operand.kind == doir.core.components.semantics.ComptimeKind.entity) {
		const stored = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, operand.entity);
		if (stored is null) return false;
		output = *stored;
		return true;
	}
	if (operand.kind == doir.core.components.semantics.ComptimeKind.coreAttribute && (operand.bits & 0xFFUL) == doir.core.components.types.CoreAttributeId.location) {
		if (const stored = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, operand.entity)) {
			output = *stored;
			return true;
		}
		return resolveLocationValue(evaluation, operand.entity, output);
	}
	return false;
}

private doir.core.host.HookResult locationPart(void* host, const(doir.core.components.semantics.Comptime)[] given, LocationPart part, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length != 1) return doir.core.host.HookResult.pending;
	doir.core.components.types.SourceLocationValue value;
	if (!locationValueOf(*evaluation, given[0], value)) return doir.core.host.HookResult.pending;
	ulong number = 0;
	final switch (part) {
		case LocationPart.startLine:
			number = value.startLine;
			break;
		case LocationPart.startColumn:
			number = value.startColumn;
			break;
		case LocationPart.endLine:
			number = value.endLine;
			break;
		case LocationPart.endColumn:
			number = value.endColumn;
			break;
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], number, doir.core.components.semantics.ComptimeKind.integer));
}

// wrapper: C-ABI table entry for `meta.source_location.start_line`
/// Package-internal `HostServices` hook `sourceStartLineHook`.
package(doir.core) extern(C) doir.core.host.HookResult sourceStartLineHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return locationPart(host, argumentsOf(arguments, count), LocationPart.startLine, result);
}

// wrapper: C-ABI table entry for `meta.source_location.start_column`
/// Package-internal `HostServices` hook `sourceStartColumnHook`.
package(doir.core) extern(C) doir.core.host.HookResult sourceStartColumnHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return locationPart(host, argumentsOf(arguments, count), LocationPart.startColumn, result);
}

// wrapper: C-ABI table entry for `meta.source_location.end_line`
/// Package-internal `HostServices` hook `sourceEndLineHook`.
package(doir.core) extern(C) doir.core.host.HookResult sourceEndLineHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return locationPart(host, argumentsOf(arguments, count), LocationPart.endLine, result);
}

// wrapper: C-ABI table entry for `meta.source_location.end_column`
/// Package-internal `HostServices` hook `sourceEndColumnHook`.
package(doir.core) extern(C) doir.core.host.HookResult sourceEndColumnHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return locationPart(host, argumentsOf(arguments, count), LocationPart.endColumn, result);
}

private doir.core.host.HookResult reportDiagnostic(void* host, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, diagnose.Kind kind, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.bytes || given[1].kind != doir.core.components.semantics.ComptimeKind.bytes || evaluation.strings is null)
		return doir.core.host.HookResult.pending;
	const rawMessage = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) given[0].bits));
	const rawHelp = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) given[1].bits));
	const message = rawMessage.length != 0 ? rawMessage : "DG-Report: diagnostic reported by comptime code";
	const help = rawHelp.length != 0 ? rawHelp : "check the diagnostic reported by comptime code";
	ecrs.registry.EntityId target = site;
	if (given[2].kind == doir.core.components.semantics.ComptimeKind.coreAttribute && (given[2].bits & 0xFFUL) == doir.core.components.types.CoreAttributeId.location) {
		target = given[2].entity;
	} else if (given[2].kind == doir.core.components.semantics.ComptimeKind.entity) {
		if (const locVal = ecrs.context.findComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, given[2].entity)) {
			const file = doir.core.strings.text(*evaluation.strings, locVal.file);
			auto range = diagnose.LineColumnRange(file, diagnose.LineColumn(locVal.startLine, locVal.startColumn), diagnose.LineColumn(locVal.endLine, locVal.endColumn));
			cast(void) ecrs.context.setComponent!(doir.core.components.source.SourceAnnotation)(*evaluation.store, given[2].entity, doir.core.components.source.SourceAnnotation(range));
			target = given[2].entity;
		}
	}
	cast(void) doir.core.evaluation.report(*evaluation, target, kind, message, help);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none));
}

// wrapper: C-ABI table entry for `diagnostics.info`
/// Package-internal `HostServices` hook `diagnosticInfoHook`.
package(doir.core) extern(C) doir.core.host.HookResult diagnosticInfoHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return reportDiagnostic(host, site, argumentsOf(arguments, count), diagnose.Kind.info, result);
}

// wrapper: C-ABI table entry for `diagnostics.warning`
/// Package-internal `HostServices` hook `diagnosticWarningHook`.
package(doir.core) extern(C) doir.core.host.HookResult diagnosticWarningHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return reportDiagnostic(host, site, argumentsOf(arguments, count), diagnose.Kind.warning, result);
}

// wrapper: C-ABI table entry for `diagnostics.error`
/// Package-internal `HostServices` hook `diagnosticErrorHook`.
package(doir.core) extern(C) doir.core.host.HookResult diagnosticErrorHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return reportDiagnostic(host, site, argumentsOf(arguments, count), diagnose.Kind.error, result);
}


// --- Group B: packs (`F-Pack`, `F-Access`) -----------------------------------

/// Package-internal `HostServices` hook `packsCountHook`.
package(doir.core) extern(C) doir.core.host.HookResult packsCountHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*evaluation.store, given[0].entity);
	if (pack is null) return doir.core.host.HookResult.pending;
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fp.dynarray.size(pack.items), doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `packsTypeOfHook`.
package(doir.core) extern(C) doir.core.host.HookResult packsTypeOfHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*evaluation.store, given[0].entity);
	if (pack is null) return doir.core.host.HookResult.pending;
	if (given[1].bits >= fp.dynarray.size(pack.items)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "F-Access: pack index is out of range", "check `std.packs.count` before indexing into a pack");
		return doir.core.host.HookResult.failed;
	}
	const item = pack.items[cast(size_t) given[1].bits];
	ecrs.registry.EntityId elemType = ecrs.registry.invalidEntity;
	if (item.source != ecrs.registry.invalidEntity) {
		if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, item.source))
			elemType = doir.core.types.demandThrough(*evaluation, declared.type);
	}
	if (elemType == ecrs.registry.invalidEntity && item.value.entity != ecrs.registry.invalidEntity)
		elemType = item.value.entity;
	if (elemType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	return answer(result, doir.core.components.semantics.Comptime([elemType], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `packsGetHook`.
package(doir.core) extern(C) doir.core.host.HookResult packsGetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	const pack = ecrs.context.findComponent!(doir.core.components.semantics.PackValue)(*evaluation.store, given[0].entity);
	if (pack is null) return doir.core.host.HookResult.pending;
	if (given[1].bits >= fp.dynarray.size(pack.items)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "F-Access: pack index is out of range", "check `std.packs.count` before indexing into a pack");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, pack.items[cast(size_t) given[1].bits].value);
}
