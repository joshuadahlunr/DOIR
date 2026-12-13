/// Reflection, numeric query, attribute, pack, source-location, and diagnostic `HostServices` hooks used by `doir.core.host` (`H-Services`, `AT-Type`, `AT-Id`, `AT-Set`, `AT-Source`, `DG-Report`, `F-Access`, `RF-Args`, `RF-Fields`, `RF-FieldPtr`, `N-Limits`, `T-Optional`).
module doir.core.host_reflection;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.locations;
static import doir.core.logs;
static import doir.core.modifiers;
static import doir.core.positions;
static import doir.core.resolution;
static import doir.core.std.numbers;
static import doir.core.std.vector;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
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
	if (layout.isNull || doir.core.types.shapeOf(*evaluation.store, typeEntity) != doir.core.types.Shape.base || layout.get.size == 0 || layout.get.size > 64)
		return doir.core.std.numbers.Number.init;
	immutable flags = doir.core.types.flagsAt(evaluation, typeEntity, doir.core.positions.end);
	return doir.core.std.numbers.Number(layout.get.size, (flags & doir.core.components.ast.Flags.Signed) != 0, (flags & doir.core.components.ast.Flags.Float) != 0, (flags & doir.core.components.ast.Flags.BFloat) != 0);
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

private ecrs.registry.EntityId functionTypeOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId candidate) {
	auto store = evaluation.store;
	immutable resolved = doir.core.types.demandThrough(evaluation, candidate);
	if (doir.core.types.shapeOf(*store, resolved) == doir.core.types.Shape.function_) return resolved;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, resolved);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable typeEntity = doir.core.types.demandThrough(evaluation, declared.type);
	return doir.core.types.shapeOf(*store, typeEntity) == doir.core.types.Shape.function_ ? typeEntity : ecrs.registry.invalidEntity;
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
			default: return null;
		}
	}
	switch (bits) {
		case 1: return "machine.u1";
		case 8: return "machine.u8";
		case 16: return "machine.u16";
		case 32: return "machine.u32";
		case 64: return "machine.u64";
		default: return null;
	}
}

private const(char)[] floatFeaturePath(ulong bits) {
	switch (bits) {
		case 16: return "machine.f16";
		case 32: return "machine.f32";
		case 64: return "machine.f64";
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

private enum FloatUnaryKind : ubyte { squareRoot, isInfinite, isNotANumber }

private doir.core.host.HookResult floatUnary(void* host, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)[] given, FloatUnaryKind kind, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.float_ || given[0].entity == ecrs.registry.invalidEntity)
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
	if (given.length == 2 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity && given[1].kind == doir.core.components.semantics.ComptimeKind.integer) {
		targetType = doir.core.types.demandThrough(*evaluation, given[0].entity);
		input = given[1];
	} else if (given.length == 1 && given[0].kind == doir.core.components.semantics.ComptimeKind.integer) {
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
		if (declared !is null) targetType = doir.core.types.demandThrough(*evaluation, declared.type);
		input = given[0];
	} else {
		return doir.core.host.HookResult.pending;
	}
	if (targetType == ecrs.registry.invalidEntity || input.entity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.pending;
	immutable from = numberOf(*evaluation, input.entity);
	immutable into = numberOf(*evaluation, targetType);
	immutable computed = doir.core.std.numbers.wouldOverflowTruncate(from, into, input.bits);
	if (computed.status != doir.core.std.numbers.Status.defined) {
		cast(void) site;
		return doir.core.host.HookResult.pending;
	}
	immutable retType = returnTypeOf(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], computed.bits, doir.core.components.semantics.ComptimeKind.integer));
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
	if (toIsVector && given[0].kind == doir.core.components.semantics.ComptimeKind.vector)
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
		kind = given[0].kind == doir.core.components.semantics.ComptimeKind.staticPointer ? doir.core.components.semantics.ComptimeKind.staticPointer : doir.core.components.semantics.ComptimeKind.pointer;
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

private enum NumberLimitKind : ubyte { minValue, maxValue, notANumber, infinity, bitsExcludingSign }

private doir.core.host.HookResult numberLimit(void* host, ecrs.registry.EntityId site, const(doir.core.components.semantics.Comptime)[] given, NumberLimitKind kind, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	immutable number = numberOf(*evaluation, typeEntity);
	doir.core.std.numbers.Answer computed;
	final switch (kind) {
		case NumberLimitKind.minValue:
			computed = doir.core.std.numbers.minValue(number);
			break;
		case NumberLimitKind.maxValue:
			computed = doir.core.std.numbers.maxValue(number);
			break;
		case NumberLimitKind.notANumber:
			computed = doir.core.std.numbers.notANumber(number);
			break;
		case NumberLimitKind.infinity:
			computed = doir.core.std.numbers.infinity(number);
			break;
		case NumberLimitKind.bitsExcludingSign:
			computed = doir.core.std.numbers.bitsExcludingSign(number);
			break;
	}
	if (computed.status != doir.core.std.numbers.Status.defined) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-Limits: this numeric query does not apply to the given type", "pass a supported integer or IEEE binary float type");
		return doir.core.host.HookResult.failed;
	}
	if (kind == NumberLimitKind.bitsExcludingSign)
		return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], computed.bits, doir.core.components.semantics.ComptimeKind.integer));
	immutable valueEntity = doir.core.evaluation.createEntity(*evaluation, site);
	auto store = evaluation.store;
	immutable valueKind = number.float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
	immutable made = valueEntity != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, valueEntity, doir.core.components.ast.TypeOf([typeEntity]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, valueEntity, doir.core.components.semantics.Comptime([typeEntity], computed.bits, valueKind))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, valueEntity, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(*evaluation, valueEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(*evaluation, valueEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*evaluation, valueEntity);
	if (!made) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([valueEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

// wrapper: C-ABI table entry for `meta.numbers.min_value`
/// Package-internal `HostServices` hook `minValueHook`.
package(doir.core) extern(C) doir.core.host.HookResult minValueHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return numberLimit(host, site, argumentsOf(arguments, count), NumberLimitKind.minValue, result);
}

// wrapper: C-ABI table entry for `meta.numbers.max_value`
/// Package-internal `HostServices` hook `maxValueHook`.
package(doir.core) extern(C) doir.core.host.HookResult maxValueHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return numberLimit(host, site, argumentsOf(arguments, count), NumberLimitKind.maxValue, result);
}

// wrapper: C-ABI table entry for `meta.numbers.not_a_number`
/// Package-internal `HostServices` hook `notANumberLimitHook`.
package(doir.core) extern(C) doir.core.host.HookResult notANumberLimitHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return numberLimit(host, site, argumentsOf(arguments, count), NumberLimitKind.notANumber, result);
}

// wrapper: C-ABI table entry for `meta.numbers.infinity`
/// Package-internal `HostServices` hook `infinityLimitHook`.
package(doir.core) extern(C) doir.core.host.HookResult infinityLimitHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return numberLimit(host, site, argumentsOf(arguments, count), NumberLimitKind.infinity, result);
}

// wrapper: C-ABI table entry for `meta.numbers.bits_excluding_sign`
/// Package-internal `HostServices` hook `bitsExcludingSignHook`.
package(doir.core) extern(C) doir.core.host.HookResult bitsExcludingSignHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	return numberLimit(host, site, argumentsOf(arguments, count), NumberLimitKind.bitsExcludingSign, result);
}


// --- Group B: store reflection -----------------------------------------------

/// Package-internal `HostServices` hook `nameOfHook`.
package(doir.core) extern(C) doir.core.host.HookResult nameOfHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || evaluation.strings is null)
		return doir.core.host.HookResult.pending;
	auto store = evaluation.store;
	const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, given[0].entity);
	doir.core.strings.StringId id = named !is null ? named.value : doir.core.strings.intern(*evaluation.strings, "");
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], id.value, doir.core.components.semantics.ComptimeKind.bytes));
}

/// Package-internal `HostServices` hook `memberCountHook`.
package(doir.core) extern(C) doir.core.host.HookResult memberCountHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, target);
	immutable total = block is null ? 0UL : cast(ulong) fp.dynarray.size(block.related);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], total, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `memberHook`.
package(doir.core) extern(C) doir.core.host.HookResult memberHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, target);
	if (block is null || given[1].bits >= fp.dynarray.size(block.related)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Members: member index is out of range", "check `meta.member_count` before indexing with `meta.member`");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([block.related[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `argumentCountHook`.
package(doir.core) extern(C) doir.core.host.HookResult argumentCountHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, given[0].entity);
	immutable total = inputs is null ? 0UL : cast(ulong) fp.dynarray.size(inputs.related);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], total, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `argumentHook`.
package(doir.core) extern(C) doir.core.host.HookResult argumentHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, given[0].entity);
	if (inputs is null || given[1].bits >= fp.dynarray.size(inputs.related)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Args: argument index is out of range", "check `meta.argument_count` before indexing with `meta.argument`");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([inputs.related[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity));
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

/// Package-internal `HostServices` hook `parameterCountHook`.
package(doir.core) extern(C) doir.core.host.HookResult parameterCountHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable fnType = functionTypeOf(*evaluation, given[0].entity);
	if (fnType == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Params: `meta.parameter_count` requires a function or function type", "pass a function declaration or function type entity");
		return doir.core.host.HookResult.failed;
	}
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, fnType);
	immutable total = inputs is null ? 0UL : cast(ulong) fp.dynarray.size(inputs.related);
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], total, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `parameterHook`.
package(doir.core) extern(C) doir.core.host.HookResult parameterHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable fnType = functionTypeOf(*evaluation, given[0].entity);
	if (fnType == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Params: `meta.parameter` requires a function or function type", "pass a function declaration or function type entity");
		return doir.core.host.HookResult.failed;
	}
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, fnType);
	if (inputs is null || given[1].bits >= fp.dynarray.size(inputs.related)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Params: parameter index is out of range", "check `meta.parameter_count` before indexing with `meta.parameter`");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([inputs.related[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `returnTypeHook`.
package(doir.core) extern(C) doir.core.host.HookResult returnTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable fnType = functionTypeOf(*evaluation, given[0].entity);
	if (fnType == ecrs.registry.invalidEntity) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Params: `meta.return_type` requires a function or function type", "pass a function declaration or function type entity");
		return doir.core.host.HookResult.failed;
	}
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType);
	immutable target = returned !is null ? doir.core.types.demandThrough(*evaluation, returned.type) : doir.core.resolution.builtinNamed(*evaluation, "void");
	return answer(result, doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity));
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

/// Package-internal `HostServices` hook `fieldHook`.
package(doir.core) extern(C) doir.core.host.HookResult fieldHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*evaluation, typeEntity, fields)) return doir.core.host.HookResult.failed;
	if (given[1].bits >= fp.dynarray.size(fields)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Fields: field index is out of range", "check `meta.types.field_count` before indexing with `meta.types.field`");
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([fields[cast(size_t) given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `fieldTypeHook`.
package(doir.core) extern(C) doir.core.host.HookResult fieldTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*evaluation, typeEntity, fields)) return doir.core.host.HookResult.failed;
	if (given[1].bits >= fp.dynarray.size(fields)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-Fields: field index is out of range", "check `meta.types.field_count` before indexing with `meta.types.field_type`");
		return doir.core.host.HookResult.failed;
	}
	immutable fieldEntity = fields[cast(size_t) given[1].bits];
	doir.core.types.demand(*evaluation, fieldEntity);
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, fieldEntity);
	if (declared is null) return doir.core.host.HookResult.pending;
	immutable fieldType = doir.core.types.demandThrough(*evaluation, declared.type);
	return answer(result, doir.core.components.semantics.Comptime([fieldType], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `fieldPointerHook`.
package(doir.core) extern(C) doir.core.host.HookResult fieldPointerHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.entity)
		return doir.core.host.HookResult.pending;
	auto store = evaluation.store;
	const objectTypeComp = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, given[0].entity);
	if (objectTypeComp is null) return doir.core.host.HookResult.pending;
	ecrs.registry.EntityId aggregate = doir.core.types.demandThrough(*evaluation, objectTypeComp.type);
	if (const ptr = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, aggregate))
		aggregate = doir.core.types.demandThrough(*evaluation, ptr.pointee);
	immutable offset = doir.core.types.fieldOffsetOf(*evaluation, aggregate, given[1].entity, positionOf(*evaluation, site));
	if (offset.isNull) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-FieldPtr: field does not belong to this object's type", "pass a field declared on the object's aggregate type");
		return doir.core.host.HookResult.failed;
	}
	if (offset.get % 8 != 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "RF-FieldPtr: cannot take a pointer to a bit-packed field off a byte boundary", "use `pointers.load_field` and `pointers.store_field` for packed fields");
		return doir.core.host.HookResult.failed;
	}
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, given[0].entity)) {
		if (folded.kind == doir.core.components.semantics.ComptimeKind.staticPointer || folded.kind == doir.core.components.semantics.ComptimeKind.pointer) {
			immutable shifted = doir.core.components.semantics.Comptime([folded.entity], folded.bits + offset.get / 8, folded.kind);
			return answer(result, shifted);
		}
	}
	return doir.core.host.HookResult.pending;
}


// --- Group B: source locations and diagnostics -------------------------------

private bool resolveLocationValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target, ref doir.core.components.types.SourceLocationValue output) {
	auto store = evaluation.store;
	if (evaluation.strings is null) return false;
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

/// Package-internal `HostServices` hook `sourceLocationGetHook`.
package(doir.core) extern(C) doir.core.host.HookResult sourceLocationGetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || evaluation.strings is null)
		return doir.core.host.HookResult.pending;
	doir.core.components.types.SourceLocationValue value;
	if (!resolveLocationValue(*evaluation, given[0].entity, value)) {
		value.file = doir.core.strings.intern(*evaluation.strings, "");
	}
	immutable locEntity = doir.core.evaluation.createEntity(*evaluation, site);
	immutable locType = returnTypeOf(*evaluation, prototype);
	auto store = evaluation.store;
	immutable made = locEntity != ecrs.registry.invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(*store, locEntity, value)
		&& (locType == ecrs.registry.invalidEntity || ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, locEntity, doir.core.components.ast.TypeOf([locType])))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, locEntity, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.types.SourceLocationValue)(*evaluation, locEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(*evaluation, locEntity);
	if (!made) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([locEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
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


// --- Group B: attributes (`AT-Id`, `AT-Type`, `AT-Set`, `C-Order`) -----------

private bool attributeIdTaken(ref const doir.core.evaluation.Evaluation evaluation, ulong id, ecrs.registry.EntityId excluding) {
	immutable compId = ecrs.registry.componentId!(doir.core.components.types.AttributeId)();
	auto storage = compId == fp.pointer.notFound ? null : ecrs.context.getStorage(*evaluation.store, compId);
	if (storage !is null) {
		foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
			if (owner == ecrs.registry.invalidEntity || owner == excluding) continue;
			if (ecrs.context.getComponent!(doir.core.components.types.AttributeId)(*evaluation.store, owner).value == id) return true;
		}
	}
	foreach (ref item; fp.dynarray.slice(evaluation.namedAttributeIds))
		if (item.id == id) return true;
	return false;
}

private ulong allocateAttributeId(ref doir.core.evaluation.Evaluation evaluation) {
	while (evaluation.nextAttributeId == 0 || attributeIdTaken(evaluation, evaluation.nextAttributeId, ecrs.registry.invalidEntity))
		++evaluation.nextAttributeId;
	return evaluation.nextAttributeId++;
}

/// Package-internal `HostServices` hook `setAttributeIdHook`.
package(doir.core) extern(C) doir.core.host.HookResult setAttributeIdHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	if (given.length != 2 || given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
	immutable wanted = given[1].bits;
	if (wanted == 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: attribute id must be non-zero", "choose a positive attribute id");
		return doir.core.host.HookResult.failed;
	}
	if (const existing = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity)) {
		if (existing.value == wanted) return answer(result, doir.core.components.semantics.Comptime([typeEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: type already has a different attribute id", "pin a type's attribute id at most once");
		return doir.core.host.HookResult.failed;
	}
	if (attributeIdTaken(*evaluation, wanted, typeEntity)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Id: attribute id is already taken by another type or name", "choose an unused positive attribute id");
		return doir.core.host.HookResult.failed;
	}
	if (!ecrs.context.setComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity, doir.core.components.types.AttributeId(wanted))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.AttributeId)(*evaluation, typeEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([typeEntity], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `idOfTypeHook`.
package(doir.core) extern(C) doir.core.host.HookResult idOfTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	immutable typeEntity = typeArgument(*evaluation, site, given, 0);
	if (typeEntity == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	if (const existing = ecrs.context.findComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity))
		return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], existing.value, doir.core.components.semantics.ComptimeKind.integer));
	immutable fresh = allocateAttributeId(*evaluation);
	if (!ecrs.context.setComponent!(doir.core.components.types.AttributeId)(*evaluation.store, typeEntity, doir.core.components.types.AttributeId(fresh))
		|| !doir.core.evaluation.wrote!(doir.core.components.types.AttributeId)(*evaluation, typeEntity)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fresh, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `idOfNameHook`.
package(doir.core) extern(C) doir.core.host.HookResult idOfNameHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.bytes) return doir.core.host.HookResult.pending;
	immutable nameId = doir.core.strings.StringId(cast(uint) given[0].bits);
	foreach (ref item; fp.dynarray.slice(evaluation.namedAttributeIds))
		if (item.name == nameId)
			return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], item.id, doir.core.components.semantics.ComptimeKind.integer));
	immutable fresh = allocateAttributeId(*evaluation);
	if (!fp.dynarray.pushBack(evaluation.namedAttributeIds, doir.core.evaluation.NamedAttributeId(nameId, fresh))) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], fresh, doir.core.components.semantics.ComptimeKind.integer));
}

private bool isFrozenAttributeTarget(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	immutable siteRoot = doir.core.modifiers.rootOf(*evaluation.store, site);
	immutable targetRoot = doir.core.modifiers.rootOf(*evaluation.store, target);
	if (targetRoot == ecrs.registry.invalidEntity || siteRoot == targetRoot) return false;
	if (ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*evaluation.store, targetRoot)) return true;
	if (siteRoot == ecrs.registry.invalidEntity) return false;
	immutable siteLevel = doir.core.evaluation.levelOf(evaluation, siteRoot);
	immutable targetLevel = doir.core.evaluation.levelOf(evaluation, targetRoot);
	return siteLevel != fp.pointer.notFound && targetLevel != fp.pointer.notFound && targetLevel > siteLevel;
}

private bool appendAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ecrs.registry.EntityId attrType, ecrs.registry.EntityId valueEntity) {
	auto store = evaluation.store;
	if (isFrozenAttributeTarget(evaluation, site, target)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], "declared in a frozen level or imported file here")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "M-Freeze: cannot attach an attribute to a frozen declaration (I-Import)", "attach attributes inside the level or file that declares the entity", related[]);
		return false;
	}
	auto log = ecrs.context.findForWriting!(doir.core.components.effects.AttributesLog)(*store, target);
	if (log is null) log = ecrs.context.addComponent!(doir.core.components.effects.AttributesLog)(*store, target);
	if (log is null) {
		evaluation.refused = true;
		return false;
	}
	immutable owner = evaluation.logOwner != ecrs.registry.invalidEntity ? evaluation.logOwner : site;
	ecrs.relation.Relation!2 pair;
	pair.related = [attrType, valueEntity];
	immutable entry = doir.core.logs.Entry!(ecrs.relation.Relation!2)([owner], positionOf(evaluation, site), pair);
	if (!fp.dynarray.pushBack(log.entries, entry)
		|| !doir.core.evaluation.wrote!(doir.core.components.effects.AttributesLog)(evaluation, target)) {
		evaluation.refused = true;
		return false;
	}
	return true;
}

private bool entryVisibleAt(ref const doir.core.evaluation.Evaluation evaluation, doir.core.positions.Position entryAt, doir.core.positions.Position readAt) {
	if (evaluation.positions is null || readAt == doir.core.positions.end) return true;
	return doir.core.positions.compare(*evaluation.positions, entryAt, readAt) <= 0;
}

/// Package-internal `HostServices` hook `attributesHasHook`.
package(doir.core) extern(C) doir.core.host.HookResult attributesHasHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	immutable attrType = typeArgument(*evaluation, site, given, 1);
	if (attrType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	const log = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*evaluation.store, target);
	bool found = false;
	if (log !is null) {
		immutable at = isFrozenAttributeTarget(*evaluation, site, target) ? doir.core.positions.end : positionOf(*evaluation, site);
		foreach (ref entry; fp.dynarray.slice(log.entries)) {
			if (entryVisibleAt(*evaluation, entry.at, at) && entry.effect.related[0] == attrType)
				found = true;
		}
	}
	return answer(result, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], found ? 1 : 0, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `attributesMarkHook`.
package(doir.core) extern(C) doir.core.host.HookResult attributesMarkHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	immutable attrType = typeArgument(*evaluation, site, given, 1);
	if (attrType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(*evaluation, attrType, fields)) return doir.core.host.HookResult.failed;
	if (fp.dynarray.size(fields) != 0) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Set: `attributes.mark` requires a marker attribute type with no fields", "use `attributes.set` to supply a value for an attribute with fields");
		return doir.core.host.HookResult.failed;
	}
	if (!appendAttribute(*evaluation, site, target, attrType, ecrs.registry.invalidEntity)) return doir.core.host.HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([attrType], 0, doir.core.components.semantics.ComptimeKind.none));
}

/// Package-internal `HostServices` hook `attributesSetHook`.
package(doir.core) extern(C) doir.core.host.HookResult attributesSetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	immutable attrType = typeArgument(*evaluation, site, given, 1);
	if (attrType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	ecrs.registry.EntityId valueType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId storedEntity = ecrs.registry.invalidEntity;
	if (given[2].kind == doir.core.components.semantics.ComptimeKind.entity) {
		storedEntity = given[2].entity;
		if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, storedEntity))
			valueType = doir.core.types.demandThrough(*evaluation, declared.type);
	} else if (given[2].entity != ecrs.registry.invalidEntity) {
		valueType = doir.core.types.demandThrough(*evaluation, given[2].entity);
		storedEntity = doir.core.evaluation.createEntity(*evaluation, site);
		if (storedEntity == ecrs.registry.invalidEntity
			|| !ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, storedEntity, doir.core.components.ast.TypeOf([valueType]))
			|| !ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, storedEntity, given[2])) {
			evaluation.refused = true;
			return doir.core.host.HookResult.failed;
		}
	}
	if (valueType == ecrs.registry.invalidEntity || !doir.core.types.equivalent(*evaluation, attrType, valueType)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Set: attribute value does not match the attribute type", "pass a value whose type is the attribute type");
		return doir.core.host.HookResult.failed;
	}
	if (!appendAttribute(*evaluation, site, target, attrType, storedEntity)) return doir.core.host.HookResult.failed;
	return answer(result, given[2]);
}

/// Package-internal `HostServices` hook `attributesGetHook`.
package(doir.core) extern(C) doir.core.host.HookResult attributesGetHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return doir.core.host.HookResult.pending;
	immutable target = doir.core.types.demandThrough(*evaluation, given[0].entity);
	immutable attrType = typeArgument(*evaluation, site, given, 1);
	if (attrType == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	const log = ecrs.context.findComponent!(doir.core.components.effects.AttributesLog)(*evaluation.store, target);
	ecrs.registry.EntityId stored = ecrs.registry.invalidEntity;
	bool found = false;
	if (log !is null) {
		immutable at = isFrozenAttributeTarget(*evaluation, site, target) ? doir.core.positions.end : positionOf(*evaluation, site);
		foreach (ref entry; fp.dynarray.slice(log.entries)) {
			if (entryVisibleAt(*evaluation, entry.at, at) && entry.effect.related[0] == attrType) {
				found = true;
				stored = entry.effect.related[1];
			}
		}
	}
	if (!found) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "AT-Get: entity does not carry the requested attribute", "check with `std.attributes.has` before calling `std.attributes.get`");
		return doir.core.host.HookResult.failed;
	}
	if (stored == ecrs.registry.invalidEntity)
		return answer(result, doir.core.components.semantics.Comptime([attrType], 0, doir.core.components.semantics.ComptimeKind.none));
	if (const scalar = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, stored))
		return answer(result, *scalar);
	return answer(result, doir.core.components.semantics.Comptime([stored], 0, doir.core.components.semantics.ComptimeKind.entity));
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
