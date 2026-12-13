/// Portable fixed-width SIMD vector operations and comptime `HostServices` hooks (`SIMD-Vector`, `N-Wrap`, `N-Float`, `N-Overflow`).
/// Provides target-independent byte-buffer evaluators shared by comptime folding and the baked-in Mizu backend, storing arbitrary-width vector comptime values in `ComptimeKind.vector` (`Strings`-interned raw little-endian bytes).
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(32, false, false);
/// descriptor.laneCount = 4;
/// descriptor.laneBytes = 4;
/// descriptor.totalBytes = 16;
/// ubyte[16] splatted;
/// evalSplat(descriptor, 7, splatted[]);
/// assert(evalExtractLane(descriptor, splatted[], 2) == 7);
/// ---
module doir.core.std.vector;

static import core.math;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.std.numbers;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.lifecycle;

version(LDC) static import ldc.intrinsics;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Maximum vector payload width in bytes supported by comptime folding and software evaluation (`2048` bits).
enum size_t maxVectorBytes = 256;

/// Resolved layout and lane numeric metadata for a `std.types.vector(T, N)` type.
struct VectorDescriptor {
	ecrs.registry.EntityId vectorType = ecrs.registry.invalidEntity; /// Resolved vector type entity.
	ecrs.registry.EntityId elementType = ecrs.registry.invalidEntity; /// Resolved scalar element type entity.
	doir.core.primitives.Number element; /// Lane numeric descriptor (`8`/`16`/`32`/`64`-bit integer or supported float).
	ulong laneCount = 0; /// Number of lanes `N`.
	ulong laneBytes = 0; /// Byte width of one lane (`1`, `2`, `4`, or `8`).
	ulong totalBytes = 0; /// Active byte length `laneCount * laneBytes`.
}

/// Bitwise vector binary operation selector.
enum VectorBitwiseOp : ubyte {
	and_, /// Per-bit logical AND.
	or_, /// Per-bit logical OR.
	xor_, /// Per-bit logical XOR.
}

/// Lane-wise binary arithmetic or extremum selector.
enum VectorBinaryOp : ubyte {
	add, /// Wrapping integer or IEEE float addition.
	subtract, /// Wrapping integer or IEEE float subtraction.
	multiply, /// Wrapping integer or IEEE float multiplication.
	divide, /// Integer or IEEE float division.
	maximum, /// Signed/unsigned integer or NaN-propagating float maximum.
	minimum, /// Signed/unsigned integer or NaN-propagating float minimum.
}

/// Lane-wise shift direction selector.
enum VectorShiftDirection : ubyte {
	left, /// Logical left shift with count masked modulo lane bit width.
	right, /// Logical right shift for unsigned lanes, arithmetic for signed lanes.
}

/// Lane-wise comparison operator selector.
enum VectorCompareOp : ubyte {
	equal, /// Ordered equality (`==`).
	less, /// Ordered less-than (`<`).
}

/// Lane-wise integer overflow predicate selector (`N-Overflow`).
enum VectorOverflowOp : ubyte {
	add, /// Lane-wise addition overflow predicate.
	subtract, /// Lane-wise subtraction overflow predicate.
	multiply, /// Lane-wise multiplication overflow predicate.
	shiftLeft, /// Lane-wise left-shift overflow predicate.
}


// --- descriptor and comptime byte codec --------------------------------------

/// Describes `typeEntity` if it is a valid `std.types.vector(T, N)` type (`SIMD-Vector`), populating `descriptor`.
///
/// Params:
///   evaluation = Core evaluation holding the entity store.
///   typeEntity = Candidate vector type entity (or alias).
///   descriptor = Receives the resolved vector metadata on success.
///
/// Returns: True if `typeEntity` is a valid vector type within `maxVectorBytes`.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// VectorDescriptor descriptor;
/// assert(!describeVector(evaluation, ecrs.context.addEntity(store), descriptor));
/// ---
bool describeVector(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity, ref VectorDescriptor descriptor) {
	descriptor = VectorDescriptor.init;
	if (typeEntity == ecrs.registry.invalidEntity) return false;
	auto store = evaluation.store;
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	const pointer = ecrs.context.findComponent!(doir.core.components.types.PointerInformation)(*store, resolved);
	if (pointer is null || pointer.kind != doir.core.components.types.PointerKind.vector || pointer.elementCount == 0)
		return false;
	immutable elementType = doir.core.types.demandThrough(evaluation, pointer.pointee);
	if (doir.core.types.shapeOf(*store, elementType) != doir.core.types.Shape.base)
		return false;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, elementType);
	if (definition is null) return false;
	immutable ulong width = definition.size;
	if (width != 8 && width != 16 && width != 32 && width != 64) return false;
	immutable flags = doir.core.types.flagsAt(evaluation, elementType, doir.core.positions.end);
	immutable elemNumber = doir.core.primitives.Number(
		width,
		(flags & doir.core.components.ast.Flags.Signed) != 0,
		(flags & doir.core.components.ast.Flags.Float) != 0,
		(flags & doir.core.components.ast.Flags.BFloat) != 0,
	);
	if (elemNumber.float_ && !doir.core.primitives.isSupportedFloat(elemNumber)) return false;
	immutable ulong laneBytes = width / 8;
	if (pointer.elementCount > maxVectorBytes / laneBytes) return false;
	descriptor.vectorType = resolved;
	descriptor.elementType = elementType;
	descriptor.element = elemNumber;
	descriptor.laneCount = pointer.elementCount;
	descriptor.laneBytes = laneBytes;
	descriptor.totalBytes = pointer.elementCount * laneBytes;
	return true;
}

/// Copies the raw little-endian bytes of comptime vector value `value` into `output`.
///
/// Params:
///   evaluation = Core evaluation owning the interned string table.
///   value = Comptime vector value (`ComptimeKind.vector`).
///   output = Destination byte slice matching the vector's active byte length.
///
/// Returns: True if `value` is a valid `ComptimeKind.vector` matching `output.length`.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// ubyte[16] buffer;
/// immutable empty = doir.core.components.semantics.Comptime.init;
/// assert(!readVectorBytes(evaluation, empty, buffer[]));
/// ---
bool readVectorBytes(ref const doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value, ubyte[] output) @trusted {
	if (value.kind != doir.core.components.semantics.ComptimeKind.vector || evaluation.strings is null)
		return false;
	const raw = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.bits));
	if (raw.length != output.length) return false;
	if (output.length > 0) fp.lifecycle.copy(output, cast(const(ubyte)[]) raw);
	return true;
}

/// Interns raw little-endian vector `bytes` into `evaluation.strings` and populates `output` as `ComptimeKind.vector`.
///
/// Params:
///   evaluation = Core evaluation owning the interned string table.
///   vectorType = Resolved vector type entity.
///   bytes = Exact raw byte representation of the vector lanes.
///   output = Receives the interned `ComptimeKind.vector` value on success.
///
/// Returns: True on success, false if `evaluation.strings` is null or allocation was refused.
///
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable ubyte[4] bytes = [1, 2, 3, 4];
/// doir.core.components.semantics.Comptime value;
/// assert(writeVectorValue(evaluation, 1, bytes[], value));
/// ubyte[4] roundtrip;
/// assert(readVectorBytes(evaluation, value, roundtrip[]));
/// assert(roundtrip == bytes);
/// ---
bool writeVectorValue(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId vectorType, const(ubyte)[] bytes, ref doir.core.components.semantics.Comptime output) @trusted {
	if (evaluation.strings is null) return false;
	immutable id = doir.core.strings.intern(*evaluation.strings, cast(const(char)[]) bytes);
	if (id == doir.core.strings.unnamed) {
		evaluation.refused = true;
		return false;
	}
	output = doir.core.components.semantics.Comptime([vectorType], id.value, doir.core.components.semantics.ComptimeKind.vector);
	return true;
}


// --- pure byte-buffer SIMD evaluators ----------------------------------------

/// Reads lane `laneIndex` (little-endian) from `bytes`.
///
/// Params:
///   bytes = Raw vector bytes.
///   laneIndex = Zero-based lane index (`< bytes.length / laneBytes`).
///   laneBytes = Lane byte width (`1`, `2`, `4`, or `8`).
///
/// Returns: Zero-extended lane bit pattern.
///
/// Examples:
/// ---
/// immutable ubyte[4] bytes = [0x34, 0x12, 0x78, 0x56];
/// assert(readLaneBits(bytes[], 1, 2) == 0x5678);
/// ---
ulong readLaneBits(const(ubyte)[] bytes, ulong laneIndex, ulong laneBytes) {
	immutable size_t base = cast(size_t) (laneIndex * laneBytes);
	ulong bits = 0;
	foreach (offset; 0 .. cast(size_t) laneBytes)
		bits |= cast(ulong) bytes[base + offset] << (offset * 8);
	return bits;
}

/// Writes `value` into lane `laneIndex` (little-endian) of `bytes`.
///
/// Params:
///   bytes = Mutable vector byte buffer.
///   laneIndex = Zero-based lane index.
///   laneBytes = Lane byte width (`1`, `2`, `4`, or `8`).
///   value = Lane bit pattern to store.
///
/// Examples:
/// ---
/// ubyte[4] bytes;
/// writeLaneBits(bytes[], 1, 2, 0xABCD);
/// assert(bytes[2] == 0xCD);
/// assert(bytes[3] == 0xAB);
/// ---
void writeLaneBits(ubyte[] bytes, ulong laneIndex, ulong laneBytes, ulong value) {
	immutable size_t base = cast(size_t) (laneIndex * laneBytes);
	foreach (offset; 0 .. cast(size_t) laneBytes)
		bytes[base + offset] = cast(ubyte) ((value >> (offset * 8)) & 0xFF);
}

/// Broadcasts `scalarBits` into every lane of `output` (`std.vector.splat`).
///
/// Params:
///   descriptor = Destination vector descriptor.
///   scalarBits = Scalar lane bit pattern.
///   output = Output buffer of length `descriptor.totalBytes`.
///
/// Examples:
/// ---
/// VectorDescriptor descriptor;
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 4;
/// descriptor.totalBytes = 8;
/// ubyte[8] output;
/// evalSplat(descriptor, 0x1122_3344, output[]);
/// assert(readLaneBits(output[], 0, 4) == 0x1122_3344);
/// assert(readLaneBits(output[], 1, 4) == 0x1122_3344);
/// ---
void evalSplat(ref const VectorDescriptor descriptor, ulong scalarBits, ubyte[] output) {
	foreach (lane; 0 .. descriptor.laneCount)
		writeLaneBits(output, lane, descriptor.laneBytes, scalarBits);
}

/// Extracts lane `laneIndex % descriptor.laneCount` from `source` (`std.vector.extract_lane`).
///
/// Params:
///   descriptor = Source vector descriptor.
///   source = Input vector bytes.
///   laneIndex = Lane index (masked modulo `laneCount`).
///
/// Returns: Extracted lane bit pattern.
///
/// Examples:
/// ---
/// VectorDescriptor descriptor;
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 2;
/// descriptor.totalBytes = 4;
/// immutable ubyte[4] source = [1, 0, 9, 0];
/// assert(evalExtractLane(descriptor, source[], 3) == 9);
/// ---
ulong evalExtractLane(ref const VectorDescriptor descriptor, const(ubyte)[] source, ulong laneIndex) {
	return readLaneBits(source, laneIndex % descriptor.laneCount, descriptor.laneBytes);
}

/// Copies `source` into `output` with lane `laneIndex % descriptor.laneCount` replaced by `valueBits` (`std.vector.insert_lane`).
///
/// Params:
///   descriptor = Vector descriptor.
///   source = Input vector bytes.
///   valueBits = Replacement scalar lane bit pattern.
///   laneIndex = Lane index (masked modulo `laneCount`).
///   output = Output vector bytes.
///
/// Examples:
/// ---
/// VectorDescriptor descriptor;
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 2;
/// descriptor.totalBytes = 4;
/// immutable ubyte[4] source = [1, 0, 2, 0];
/// ubyte[4] output;
/// evalInsertLane(descriptor, source[], 42, 0, output[]);
/// assert(evalExtractLane(descriptor, output[], 0) == 42);
/// ---
void evalInsertLane(ref const VectorDescriptor descriptor, const(ubyte)[] source, ulong valueBits, ulong laneIndex, ubyte[] output) {
	fp.lifecycle.copy(output[0 .. cast(size_t) descriptor.totalBytes], source[0 .. cast(size_t) descriptor.totalBytes]);
	writeLaneBits(output, laneIndex % descriptor.laneCount, descriptor.laneBytes, valueBits);
}

/// Performs single-table byte permutation (`std.vector.shuffle_bytes`): any index with bit 7 set or `>= table.length` writes zero.
///
/// Params:
///   table = Source byte table.
///   indices = Per-byte selector indices (same length as `table`).
///   output = Output byte buffer (same length as `table`).
///
/// Examples:
/// ---
/// immutable ubyte[4] table = [10, 20, 30, 40];
/// immutable ubyte[4] indices = [3, 0x80, 1, 9];
/// ubyte[4] output;
/// evalShuffleBytes(table[], indices[], output[]);
/// assert(output == [40, 0, 20, 0]);
/// ---
void evalShuffleBytes(const(ubyte)[] table, const(ubyte)[] indices, ubyte[] output) {
	foreach (i; 0 .. table.length) {
		immutable ubyte selector = indices[i];
		output[i] = ((selector & 0x80u) != 0 || selector >= table.length) ? 0 : table[selector];
	}
}

/// Packs the sign bit (MSB) of each lane of `source` into bits `0 .. laneCount - 1` (`std.vector.lane_bitmask`).
///
/// Params:
///   descriptor = Source vector descriptor.
///   source = Input vector bytes.
///
/// Returns: Bitmask with bit `lane` set iff the MSB of lane `lane` is 1.
///
/// Examples:
/// ---
/// VectorDescriptor descriptor;
/// descriptor.laneCount = 4;
/// descriptor.laneBytes = 1;
/// descriptor.totalBytes = 4;
/// immutable ubyte[4] source = [0x80, 0x00, 0xFF, 0x7F];
/// assert(evalLaneBitmask(descriptor, source[]) == 0b0101);
/// ---
ulong evalLaneBitmask(ref const VectorDescriptor descriptor, const(ubyte)[] source) {
	ulong mask = 0;
	immutable ulong limit = descriptor.laneCount > 64 ? 64 : descriptor.laneCount;
	foreach (lane; 0 .. limit) {
		immutable size_t msbIndex = cast(size_t) ((lane + 1) * descriptor.laneBytes - 1);
		if ((source[msbIndex] & 0x80u) != 0) mask |= (1UL << lane);
	}
	return mask;
}

/// Evaluates bitwise AND, OR, or XOR across all vector bytes (`std.vector.bitwise_*`).
///
/// Params:
///   operation = Bitwise operator kind.
///   left = Left operand bytes.
///   right = Right operand bytes.
///   output = Output byte buffer.
///
/// Examples:
/// ---
/// immutable ubyte[2] left = [0xF0, 0x0F];
/// immutable ubyte[2] right = [0x3C, 0x3C];
/// ubyte[2] output;
/// evalBitwise(VectorBitwiseOp.and_, left[], right[], output[]);
/// assert(output == [0x30, 0x0C]);
/// ---
void evalBitwise(VectorBitwiseOp operation, const(ubyte)[] left, const(ubyte)[] right, ubyte[] output) {
	foreach (i; 0 .. left.length) {
		final switch (operation) {
			case VectorBitwiseOp.and_:
				output[i] = cast(ubyte) (left[i] & right[i]);
				break;
			case VectorBitwiseOp.or_:
				output[i] = cast(ubyte) (left[i] | right[i]);
				break;
			case VectorBitwiseOp.xor_:
				output[i] = cast(ubyte) (left[i] ^ right[i]);
				break;
		}
	}
}

/// Selects bits from `whenTrue` where `mask` has 1 and `whenFalse` where `mask` has 0 (`std.vector.select_bits`).
///
/// Params:
///   mask = Bitmask vector bytes.
///   whenTrue = Source bytes chosen on 1 bits.
///   whenFalse = Source bytes chosen on 0 bits.
///   output = Output byte buffer.
///
/// Examples:
/// ---
/// immutable ubyte[2] mask = [0xFF, 0x00];
/// immutable ubyte[2] whenTrue = [0xAA, 0xBB];
/// immutable ubyte[2] whenFalse = [0x11, 0x22];
/// ubyte[2] output;
/// evalSelectBits(mask[], whenTrue[], whenFalse[], output[]);
/// assert(output == [0xAA, 0x22]);
/// ---
void evalSelectBits(const(ubyte)[] mask, const(ubyte)[] whenTrue, const(ubyte)[] whenFalse, ubyte[] output) {
	foreach (i; 0 .. mask.length)
		output[i] = cast(ubyte) ((whenTrue[i] & mask[i]) | (whenFalse[i] & ~mask[i]));
}

/// Evaluates a lane-wise binary arithmetic or extremum operation (`std.vector.{add,subtract,multiply,divide,maximum,minimum}`).
///
/// Params:
///   operation = Binary lane operation.
///   descriptor = Operand vector descriptor.
///   left = Left operand bytes.
///   right = Right operand bytes.
///   output = Output byte buffer.
///
/// Returns: `Status.defined` or `Status.unsupported` (integer divide is total: `x / 0 == 0` and signed `MIN / -1 == MIN`, `SIMD-Vector`).
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(8, false, false);
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 1;
/// descriptor.totalBytes = 2;
/// immutable ubyte[2] left = [200, 10];
/// immutable ubyte[2] right = [100, 20];
/// ubyte[2] output;
/// assert(evalLaneBinary(VectorBinaryOp.add, descriptor, left[], right[], output[]) == doir.core.primitives.Status.defined);
/// assert(output == [44, 30]);
/// ---
doir.core.primitives.Status evalLaneBinary(VectorBinaryOp operation, ref const VectorDescriptor descriptor, const(ubyte)[] left, const(ubyte)[] right, ubyte[] output) {
	immutable primitiveOp = mapBinaryOp(operation);
	immutable mask = doir.core.primitives.maskOf(descriptor.element.width);
	immutable signMin = 1UL << (descriptor.element.width - 1);
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable leftLane = readLaneBits(left, lane, descriptor.laneBytes);
		immutable rightLane = readLaneBits(right, lane, descriptor.laneBytes);
		if (operation == VectorBinaryOp.divide && !descriptor.element.float_) {
			if ((rightLane & mask) == 0) {
				writeLaneBits(output, lane, descriptor.laneBytes, 0);
				continue;
			}
			if (descriptor.element.signed && (leftLane & mask) == signMin && (rightLane & mask) == mask) {
				writeLaneBits(output, lane, descriptor.laneBytes, signMin);
				continue;
			}
		}
		immutable answer = doir.core.primitives.evaluate(primitiveOp, descriptor.element, leftLane, rightLane);
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, descriptor.laneBytes, answer.bits);
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates lane-wise fused multiply-add `left * right + accumulator` with single IEEE rounding for floats (`std.vector.fused_multiply_add`).
///
/// Params:
///   descriptor = Vector descriptor.
///   accumulator = Accumulator vector bytes.
///   left = First factor vector bytes.
///   right = Second factor vector bytes.
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(32, false, false);
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 4;
/// descriptor.totalBytes = 8;
/// ubyte[8] accumulator, left, right, output;
/// writeLaneBits(accumulator[], 0, 4, 1);
/// writeLaneBits(left[], 0, 4, 3);
/// writeLaneBits(right[], 0, 4, 4);
/// assert(evalFusedMultiplyAdd(descriptor, accumulator[], left[], right[], output[]) == doir.core.primitives.Status.defined);
/// assert(readLaneBits(output[], 0, 4) == 13);
/// ---
doir.core.primitives.Status evalFusedMultiplyAdd(ref const VectorDescriptor descriptor, const(ubyte)[] accumulator, const(ubyte)[] left, const(ubyte)[] right, ubyte[] output) @trusted {
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable accBits = readLaneBits(accumulator, lane, descriptor.laneBytes);
		immutable leftBits = readLaneBits(left, lane, descriptor.laneBytes);
		immutable rightBits = readLaneBits(right, lane, descriptor.laneBytes);
		if (!descriptor.element.float_) {
			immutable product = doir.core.primitives.evaluate(doir.core.primitives.Operation.multiply, descriptor.element, leftBits, rightBits);
			if (product.status != doir.core.primitives.Status.defined) return product.status;
			immutable sum = doir.core.primitives.evaluate(doir.core.primitives.Operation.add, descriptor.element, product.bits, accBits);
			if (sum.status != doir.core.primitives.Status.defined) return sum.status;
			writeLaneBits(output, lane, descriptor.laneBytes, sum.bits);
		} else if (descriptor.element.width == 32) {
			immutable float fLeft = bitsToFloat32(leftBits);
			immutable float fRight = bitsToFloat32(rightBits);
			immutable float fAcc = bitsToFloat32(accBits);
			version(LDC) immutable float fmaValue = ldc.intrinsics.llvm_fma(fLeft, fRight, fAcc);
			else immutable float fmaValue = fLeft * fRight + fAcc;
			writeLaneBits(output, lane, 4, float32ToBits(fmaValue));
		} else {
			immutable double dLeft = doir.core.primitives.decodeFloat64(descriptor.element, leftBits);
			immutable double dRight = doir.core.primitives.decodeFloat64(descriptor.element, rightBits);
			immutable double dAcc = doir.core.primitives.decodeFloat64(descriptor.element, accBits);
			version(LDC) immutable double fmaValue = ldc.intrinsics.llvm_fma(dLeft, dRight, dAcc);
			else immutable double fmaValue = dLeft * dRight + dAcc;
			writeLaneBits(output, lane, descriptor.laneBytes, doir.core.primitives.encodeFloatBits(descriptor.element, fmaValue));
		}
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates lane-wise IEEE 754 square root (`std.vector.square_root`).
///
/// Params:
///   descriptor = Floating-point vector descriptor.
///   source = Input vector bytes.
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported` for non-float vectors.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(32, false, true);
/// descriptor.laneCount = 1;
/// descriptor.laneBytes = 4;
/// descriptor.totalBytes = 4;
/// ubyte[4] source, output;
/// writeLaneBits(source[], 0, 4, 0x4110_0000);
/// assert(evalSquareRoot(descriptor, source[], output[]) == doir.core.primitives.Status.defined);
/// assert(readLaneBits(output[], 0, 4) == 0x4040_0000);
/// ---
doir.core.primitives.Status evalSquareRoot(ref const VectorDescriptor descriptor, const(ubyte)[] source, ubyte[] output) {
	if (!descriptor.element.float_) return doir.core.primitives.Status.unsupported;
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable answer = doir.core.std.numbers.squareRoot(descriptor.element, readLaneBits(source, lane, descriptor.laneBytes));
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, descriptor.laneBytes, answer.bits);
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates lane-wise left or right shift with shift count masked modulo lane bit width (`std.vector.shift_left`, `std.vector.shift_right`).
///
/// Params:
///   direction = Left or right shift direction (`VectorShiftDirection`).
///   descriptor = Integer vector descriptor.
///   source = Input vector bytes.
///   shiftAmount = Shift count (masked modulo `descriptor.element.width`).
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported` for float vectors.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(8, false, false);
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 1;
/// descriptor.totalBytes = 2;
/// immutable ubyte[2] source = [1, 4];
/// ubyte[2] output;
/// assert(evalShift(VectorShiftDirection.left, descriptor, source[], 10, output[]) == doir.core.primitives.Status.defined);
/// assert(output == [4, 16]);
/// ---
doir.core.primitives.Status evalShift(VectorShiftDirection direction, ref const VectorDescriptor descriptor, const(ubyte)[] source, ulong shiftAmount, ubyte[] output) {
	if (descriptor.element.float_) return doir.core.primitives.Status.unsupported;
	immutable ulong maskedShift = shiftAmount & (descriptor.element.width - 1);
	immutable operation = direction == VectorShiftDirection.right ? doir.core.primitives.Operation.shiftRight : doir.core.primitives.Operation.shiftLeft;
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable answer = doir.core.primitives.evaluate(operation, descriptor.element, readLaneBits(source, lane, descriptor.laneBytes), maskedShift);
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, descriptor.laneBytes, answer.bits);
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates lane-wise equality or less-than comparisons, writing all-ones or all-zeros per lane into `maskDescriptor` (`std.vector.is_equal`, `std.vector.is_less`).
///
/// Params:
///   comparison = Comparison operator (`VectorCompareOp`).
///   descriptor = Operand vector descriptor.
///   maskDescriptor = Output mask vector descriptor (must match `laneCount`).
///   left = Left operand bytes.
///   right = Right operand bytes.
///   output = Output mask bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(8, false, false);
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 1;
/// descriptor.totalBytes = 2;
/// immutable ubyte[2] left = [1, 5];
/// immutable ubyte[2] right = [2, 5];
/// ubyte[2] output;
/// assert(evalCompare(VectorCompareOp.less, descriptor, descriptor, left[], right[], output[]) == doir.core.primitives.Status.defined);
/// assert(output == [0xFF, 0x00]);
/// ---
doir.core.primitives.Status evalCompare(VectorCompareOp comparison, ref const VectorDescriptor descriptor, ref const VectorDescriptor maskDescriptor, const(ubyte)[] left, const(ubyte)[] right, ubyte[] output) {
	if (descriptor.laneCount != maskDescriptor.laneCount) return doir.core.primitives.Status.unsupported;
	immutable operation = comparison == VectorCompareOp.less ? doir.core.primitives.Operation.isLess : doir.core.primitives.Operation.isEqual;
	immutable ulong allOnes = doir.core.primitives.maskOf(maskDescriptor.element.width);
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable answer = doir.core.primitives.evaluate(operation, descriptor.element, readLaneBits(left, lane, descriptor.laneBytes), readLaneBits(right, lane, descriptor.laneBytes));
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, maskDescriptor.laneBytes, answer.bits != 0 ? allOnes : 0);
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates lane-wise integer overflow predicates, writing all-ones for overflowing lanes and all-zeros otherwise (`std.vector.*_would_overflow`, `N-Overflow`).
///
/// Params:
///   operation = Overflow check kind.
///   descriptor = Integer operand vector descriptor.
///   maskDescriptor = Output mask vector descriptor (must match `laneCount`).
///   left = Left operand bytes.
///   right = Right operand bytes (ignored for `VectorOverflowOp.shiftLeft`).
///   shiftAmount = Shift count for `VectorOverflowOp.shiftLeft`.
///   output = Output mask bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor descriptor;
/// descriptor.element = doir.core.primitives.Number(8, false, false);
/// descriptor.laneCount = 2;
/// descriptor.laneBytes = 1;
/// descriptor.totalBytes = 2;
/// immutable ubyte[2] left = [200, 10];
/// immutable ubyte[2] right = [100, 20];
/// ubyte[2] output;
/// assert(evalOverflow(VectorOverflowOp.add, descriptor, descriptor, left[], right[], 0, output[]) == doir.core.primitives.Status.defined);
/// assert(output == [0xFF, 0x00]);
/// ---
doir.core.primitives.Status evalOverflow(VectorOverflowOp operation, ref const VectorDescriptor descriptor, ref const VectorDescriptor maskDescriptor, const(ubyte)[] left, const(ubyte)[] right, ulong shiftAmount, ubyte[] output) {
	if (descriptor.element.float_ || descriptor.laneCount != maskDescriptor.laneCount)
		return doir.core.primitives.Status.unsupported;
	immutable ulong allOnes = doir.core.primitives.maskOf(maskDescriptor.element.width);
	if (operation == VectorOverflowOp.shiftLeft) {
		foreach (lane; 0 .. descriptor.laneCount) {
			immutable ulong laneBits = readLaneBits(left, lane, descriptor.laneBytes);
			bool overflows;
			if (shiftAmount >= descriptor.element.width) {
				overflows = laneBits != 0;
			} else {
				immutable answer = doir.core.primitives.wouldOverflow(doir.core.primitives.Operation.shiftLeft, descriptor.element, laneBits, shiftAmount);
				if (answer.status != doir.core.primitives.Status.defined) return answer.status;
				overflows = answer.bits != 0;
			}
			writeLaneBits(output, lane, maskDescriptor.laneBytes, overflows ? allOnes : 0);
		}
		return doir.core.primitives.Status.defined;
	}
	immutable primOp = operation == VectorOverflowOp.add ? doir.core.primitives.Operation.add
		: operation == VectorOverflowOp.subtract ? doir.core.primitives.Operation.subtract
		: doir.core.primitives.Operation.multiply;
	foreach (lane; 0 .. descriptor.laneCount) {
		immutable answer = doir.core.primitives.wouldOverflow(primOp, descriptor.element, readLaneBits(left, lane, descriptor.laneBytes), readLaneBits(right, lane, descriptor.laneBytes));
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, maskDescriptor.laneBytes, answer.bits != 0 ? allOnes : 0);
	}
	return doir.core.primitives.Status.defined;
}

/// Evaluates same-width lane-wise integer-float conversion with saturating float-to-integer truncation (`std.vector.convert_lanes`).
///
/// Params:
///   inputDescriptor = Source vector descriptor.
///   outputDescriptor = Destination vector descriptor (same lane count and lane bit width).
///   source = Input vector bytes.
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor inDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(32, true, false), 2, 4, 8);
/// VectorDescriptor outDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(32, false, true), 2, 4, 8);
/// ubyte[8] source, output;
/// writeLaneBits(source[], 0, 4, 3);
/// writeLaneBits(source[], 1, 4, cast(uint) -2);
/// assert(evalConvertLanes(inDescriptor, outDescriptor, source[], output[]) == doir.core.primitives.Status.defined);
/// assert(readLaneBits(output[], 0, 4) == 0x4040_0000);
/// assert(readLaneBits(output[], 1, 4) == 0xC000_0000);
/// ---
doir.core.primitives.Status evalConvertLanes(ref const VectorDescriptor inputDescriptor, ref const VectorDescriptor outputDescriptor, const(ubyte)[] source, ubyte[] output) {
	if (inputDescriptor.laneCount != outputDescriptor.laneCount || inputDescriptor.element.width != outputDescriptor.element.width)
		return doir.core.primitives.Status.unsupported;
	foreach (lane; 0 .. inputDescriptor.laneCount) {
		immutable ulong laneBits = readLaneBits(source, lane, inputDescriptor.laneBytes);
		ulong converted;
		if (inputDescriptor.element.float_ && !outputDescriptor.element.float_) {
			converted = saturateFloatToInt(doir.core.primitives.decodeFloat64(inputDescriptor.element, laneBits), outputDescriptor.element);
		} else {
			immutable answer = doir.core.primitives.convert(inputDescriptor.element, outputDescriptor.element, laneBits);
			if (answer.status != doir.core.primitives.Status.defined) return answer.status;
			converted = answer.bits;
		}
		writeLaneBits(output, lane, outputDescriptor.laneBytes, converted);
	}
	return doir.core.primitives.Status.defined;
}

/// Widens floating-point lanes (`f16 -> f32`, `bf16 -> f32`, `f32 -> f64`), accepting either identical lane counts or a `2:1` low-half promotion (`std.vector.promote_lanes`).
///
/// Params:
///   inputDescriptor = Narrower floating-point vector descriptor.
///   outputDescriptor = Wider floating-point vector descriptor.
///   source = Input vector bytes.
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor inDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(16, false, true, false), 4, 2, 8);
/// VectorDescriptor outDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(32, false, true, false), 4, 4, 16);
/// ubyte[8] source;
/// ubyte[16] output;
/// writeLaneBits(source[], 0, 2, 0x3E00);
/// assert(evalPromoteLanes(inDescriptor, outDescriptor, source[], output[]) == doir.core.primitives.Status.defined);
/// assert(readLaneBits(output[], 0, 4) == 0x3FC0_0000);
/// ---
doir.core.primitives.Status evalPromoteLanes(ref const VectorDescriptor inputDescriptor, ref const VectorDescriptor outputDescriptor, const(ubyte)[] source, ubyte[] output) {
	if (!inputDescriptor.element.float_ || !outputDescriptor.element.float_ || outputDescriptor.element.width <= inputDescriptor.element.width)
		return doir.core.primitives.Status.unsupported;
	immutable bool sameCount = inputDescriptor.laneCount == outputDescriptor.laneCount;
	immutable bool halfCount = inputDescriptor.laneCount == outputDescriptor.laneCount * 2;
	if (!sameCount && !halfCount) return doir.core.primitives.Status.unsupported;
	foreach (lane; 0 .. outputDescriptor.laneCount) {
		immutable answer = doir.core.primitives.convert(inputDescriptor.element, outputDescriptor.element, readLaneBits(source, lane, inputDescriptor.laneBytes));
		if (answer.status != doir.core.primitives.Status.defined) return answer.status;
		writeLaneBits(output, lane, outputDescriptor.laneBytes, answer.bits);
	}
	return doir.core.primitives.Status.defined;
}

/// Narrows `low` and `high` floating-point vectors (`f32 -> f16`, `f32 -> bf16`, `f64 -> f32`) into one vector of twice as many lanes (`std.vector.pack_lanes`).
///
/// Params:
///   inputDescriptor = Wider floating-point input vector descriptor (`N` lanes).
///   outputDescriptor = Narrower floating-point output vector descriptor (`2 * N` lanes).
///   low = Lower-half input vector bytes.
///   high = Upper-half input vector bytes.
///   output = Output vector bytes.
///
/// Returns: `Status.defined` or `Status.unsupported`.
///
/// Examples:
/// ---
/// static import doir.core.primitives;
/// VectorDescriptor inDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(32, false, true, false), 2, 4, 8);
/// VectorDescriptor outDescriptor = VectorDescriptor(0, 0, doir.core.primitives.Number(16, false, true, false), 4, 2, 8);
/// ubyte[8] low, high, output;
/// writeLaneBits(low[], 0, 4, 0x3FC0_0000);
/// writeLaneBits(high[], 1, 4, 0xC000_0000);
/// assert(evalPackLanes(inDescriptor, outDescriptor, low[], high[], output[]) == doir.core.primitives.Status.defined);
/// assert(readLaneBits(output[], 0, 2) == 0x3E00);
/// assert(readLaneBits(output[], 3, 2) == 0xC000);
/// ---
doir.core.primitives.Status evalPackLanes(ref const VectorDescriptor inputDescriptor, ref const VectorDescriptor outputDescriptor, const(ubyte)[] low, const(ubyte)[] high, ubyte[] output) {
	if (!inputDescriptor.element.float_ || !outputDescriptor.element.float_ || outputDescriptor.element.width >= inputDescriptor.element.width)
		return doir.core.primitives.Status.unsupported;
	if (outputDescriptor.laneCount != inputDescriptor.laneCount * 2) return doir.core.primitives.Status.unsupported;
	foreach (lane; 0 .. inputDescriptor.laneCount) {
		immutable lowAnswer = doir.core.primitives.convert(inputDescriptor.element, outputDescriptor.element, readLaneBits(low, lane, inputDescriptor.laneBytes));
		immutable highAnswer = doir.core.primitives.convert(inputDescriptor.element, outputDescriptor.element, readLaneBits(high, lane, inputDescriptor.laneBytes));
		if (lowAnswer.status != doir.core.primitives.Status.defined || highAnswer.status != doir.core.primitives.Status.defined)
			return doir.core.primitives.Status.unsupported;
		writeLaneBits(output, lane, outputDescriptor.laneBytes, lowAnswer.bits);
		writeLaneBits(output, lane + inputDescriptor.laneCount, outputDescriptor.laneBytes, highAnswer.bits);
	}
	return doir.core.primitives.Status.defined;
}


// --- HostServices hooks (`meta.types.vector`, `vector.*`) --------------------

/// Package-internal `HostServices` hook `vectorTypeHook` (`meta.types.vector`).
package(doir.core) extern(C) doir.core.host.HookResult vectorTypeHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	immutable elemType = doir.core.types.demandThrough(*evaluation, given[0].entity);
	if (doir.core.types.shapeOf(*evaluation.store, elemType) != doir.core.types.Shape.base) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "SIMD-Vector: vector element type must be a scalar numeric base type", "pass an integer or floating-point base type such as `std.numbers.f32` or `std.numbers.u32`");
		return doir.core.host.HookResult.failed;
	}
	immutable elemLayout = doir.core.types.layoutOf(*evaluation, elemType);
	immutable ulong laneCount = given[1].bits;
	if (elemLayout.isNull || laneCount == 0 || (elemLayout.get.size != 8 && elemLayout.get.size != 16 && elemLayout.get.size != 32 && elemLayout.get.size != 64)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "SIMD-Vector: vector requires positive lane count and 8-, 16-, 32-, or 64-bit scalar lanes", "pass a non-zero lane count and an 8/16/32/64-bit numeric type");
		return doir.core.host.HookResult.failed;
	}
	if (laneCount > maxVectorBytes / (elemLayout.get.size / 8)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "SIMD-Vector: vector byte size exceeds maximum supported SIMD width", "choose a smaller lane count");
		return doir.core.host.HookResult.failed;
	}
	immutable layout = doir.core.types.vectorLayout(elemLayout.get, laneCount);
	immutable made = doir.core.types.constructed(*evaluation, prototype, site, elemType, laneCount, doir.core.components.ast.ReservedUnique.structural, layout, doir.core.components.types.PointerKind.vector);
	if (made == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	return answer(result, doir.core.components.semantics.Comptime([made], 0, doir.core.components.semantics.ComptimeKind.entity));
}

/// Package-internal `HostServices` hook `vectorSplatHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorSplatHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || (given[0].kind != doir.core.components.semantics.ComptimeKind.integer && given[0].kind != doir.core.components.semantics.ComptimeKind.float_))
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	if (!describeVector(*evaluation, destinationType(*evaluation, call), descriptor)) return doir.core.host.HookResult.pending;
	ubyte[maxVectorBytes] outBuf;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	evalSplat(descriptor, given[0].bits, outBuf[0 .. byteLength]);
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorExtractLaneHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorExtractLaneHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] srcBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	immutable bits = evalExtractLane(descriptor, srcBuf[0 .. byteLength], given[1].bits);
	immutable kind = descriptor.element.float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
	return answer(result, doir.core.components.semantics.Comptime([descriptor.elementType], bits, kind));
}

/// Package-internal `HostServices` hook `vectorInsertLaneHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorInsertLaneHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[2].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	if (given[1].kind != doir.core.components.semantics.ComptimeKind.integer && given[1].kind != doir.core.components.semantics.ComptimeKind.float_)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] srcBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	evalInsertLane(descriptor, srcBuf[0 .. byteLength], given[1].bits, given[2].bits, outBuf[0 .. byteLength]);
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorShuffleBytesHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorShuffleBytesHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] tableBuf, idxBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], tableBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], idxBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	evalShuffleBytes(tableBuf[0 .. byteLength], idxBuf[0 .. byteLength], outBuf[0 .. byteLength]);
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorLaneBitmaskHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorLaneBitmaskHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] srcBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	immutable mask = evalLaneBitmask(descriptor, srcBuf[0 .. byteLength]);
	immutable retType = prototypeReturnType(*evaluation, prototype);
	return answer(result, doir.core.components.semantics.Comptime([retType], mask, doir.core.components.semantics.ComptimeKind.integer));
}

/// Package-internal `HostServices` hook `vectorBitwiseHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorBitwiseHook(VectorBitwiseOp operation)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] leftBuf, rightBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], leftBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], rightBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	evalBitwise(operation, leftBuf[0 .. byteLength], rightBuf[0 .. byteLength], outBuf[0 .. byteLength]);
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorSelectBitsHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorSelectBitsHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector
		|| given[1].kind != doir.core.components.semantics.ComptimeKind.vector || given[2].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] maskBuf, trueBuf, falseBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], maskBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], trueBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[2], falseBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	evalSelectBits(maskBuf[0 .. byteLength], trueBuf[0 .. byteLength], falseBuf[0 .. byteLength], outBuf[0 .. byteLength]);
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorBinaryHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorBinaryHook(VectorBinaryOp operation)(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] leftBuf, rightBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], leftBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], rightBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	immutable status = evalLaneBinary(operation, descriptor, leftBuf[0 .. byteLength], rightBuf[0 .. byteLength], outBuf[0 .. byteLength]);
	if (status == doir.core.primitives.Status.undefined) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "N-Undefined: vector division by zero during comptime evaluation", doir.core.host.undefinedHint);
		return doir.core.host.HookResult.failed;
	}
	if (status != doir.core.primitives.Status.defined) return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorFusedMultiplyAddHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorFusedMultiplyAddHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 3 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector
		|| given[1].kind != doir.core.components.semantics.ComptimeKind.vector || given[2].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] accBuf, leftBuf, rightBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], accBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], leftBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[2], rightBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	if (evalFusedMultiplyAdd(descriptor, accBuf[0 .. byteLength], leftBuf[0 .. byteLength], rightBuf[0 .. byteLength], outBuf[0 .. byteLength]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorSquareRootHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorSquareRootHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] srcBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	if (evalSquareRoot(descriptor, srcBuf[0 .. byteLength], outBuf[0 .. byteLength]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorShiftHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorShiftHook(bool shiftRight)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.integer)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor;
	ubyte[maxVectorBytes] srcBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor)) return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	immutable direction = shiftRight ? VectorShiftDirection.right : VectorShiftDirection.left;
	if (evalShift(direction, descriptor, srcBuf[0 .. byteLength], given[1].bits, outBuf[0 .. byteLength]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, descriptor.vectorType, outBuf[0 .. byteLength], result);
}

/// Package-internal `HostServices` hook `vectorCompareHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorCompareHook(bool lessThan)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor, maskDescriptor;
	ubyte[maxVectorBytes] leftBuf, rightBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor) || !describeVector(*evaluation, destinationType(*evaluation, call), maskDescriptor))
		return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], leftBuf[0 .. byteLength]) || !readVectorBytes(*evaluation, given[1], rightBuf[0 .. byteLength]))
		return doir.core.host.HookResult.pending;
	immutable comparison = lessThan ? VectorCompareOp.less : VectorCompareOp.equal;
	if (evalCompare(comparison, descriptor, maskDescriptor, leftBuf[0 .. byteLength], rightBuf[0 .. byteLength], outBuf[0 .. cast(size_t) maskDescriptor.totalBytes]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, maskDescriptor.vectorType, outBuf[0 .. cast(size_t) maskDescriptor.totalBytes], result);
}

/// Package-internal `HostServices` hook `vectorOverflowHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorOverflowHook(VectorOverflowOp operation)(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor descriptor, maskDescriptor;
	ubyte[maxVectorBytes] leftBuf, rightBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, descriptor) || !describeVector(*evaluation, destinationType(*evaluation, call), maskDescriptor))
		return doir.core.host.HookResult.pending;
	immutable size_t byteLength = cast(size_t) descriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], leftBuf[0 .. byteLength])) return doir.core.host.HookResult.pending;
	ulong shiftAmount = 0;
	if (operation == VectorOverflowOp.shiftLeft) {
		if (given[1].kind != doir.core.components.semantics.ComptimeKind.integer) return doir.core.host.HookResult.pending;
		shiftAmount = given[1].bits;
	} else {
		if (given[1].kind != doir.core.components.semantics.ComptimeKind.vector || !readVectorBytes(*evaluation, given[1], rightBuf[0 .. byteLength]))
			return doir.core.host.HookResult.pending;
	}
	if (evalOverflow(operation, descriptor, maskDescriptor, leftBuf[0 .. byteLength], rightBuf[0 .. byteLength], shiftAmount, outBuf[0 .. cast(size_t) maskDescriptor.totalBytes]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, maskDescriptor.vectorType, outBuf[0 .. cast(size_t) maskDescriptor.totalBytes], result);
}

/// Package-internal `HostServices` hook `vectorConvertLanesHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorConvertLanesHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor inDescriptor, outDescriptor;
	ubyte[maxVectorBytes] srcBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, inDescriptor) || !describeVector(*evaluation, destinationType(*evaluation, call), outDescriptor))
		return doir.core.host.HookResult.pending;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. cast(size_t) inDescriptor.totalBytes])) return doir.core.host.HookResult.pending;
	if (evalConvertLanes(inDescriptor, outDescriptor, srcBuf[0 .. cast(size_t) inDescriptor.totalBytes], outBuf[0 .. cast(size_t) outDescriptor.totalBytes]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, outDescriptor.vectorType, outBuf[0 .. cast(size_t) outDescriptor.totalBytes], result);
}

/// Package-internal `HostServices` hook `vectorPromoteLanesHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorPromoteLanesHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor inDescriptor, outDescriptor;
	ubyte[maxVectorBytes] srcBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, inDescriptor) || !describeVector(*evaluation, destinationType(*evaluation, call), outDescriptor))
		return doir.core.host.HookResult.pending;
	if (!readVectorBytes(*evaluation, given[0], srcBuf[0 .. cast(size_t) inDescriptor.totalBytes])) return doir.core.host.HookResult.pending;
	if (evalPromoteLanes(inDescriptor, outDescriptor, srcBuf[0 .. cast(size_t) inDescriptor.totalBytes], outBuf[0 .. cast(size_t) outDescriptor.totalBytes]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, outDescriptor.vectorType, outBuf[0 .. cast(size_t) outDescriptor.totalBytes], result);
}

/// Package-internal `HostServices` hook `vectorPackLanesHook`.
package(doir.core) extern(C) doir.core.host.HookResult vectorPackLanesHook(void* host, ecrs.registry.EntityId, ecrs.registry.EntityId call, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) {
	auto evaluation = &evaluationOf(host);
	const given = argumentsOf(arguments, count);
	if (given.length != 2 || given[0].kind != doir.core.components.semantics.ComptimeKind.vector || given[1].kind != doir.core.components.semantics.ComptimeKind.vector)
		return doir.core.host.HookResult.pending;
	VectorDescriptor inDescriptor, outDescriptor;
	ubyte[maxVectorBytes] lowBuf, highBuf, outBuf;
	if (!describeVector(*evaluation, given[0].entity, inDescriptor) || !describeVector(*evaluation, destinationType(*evaluation, call), outDescriptor))
		return doir.core.host.HookResult.pending;
	immutable size_t inBytes = cast(size_t) inDescriptor.totalBytes;
	if (!readVectorBytes(*evaluation, given[0], lowBuf[0 .. inBytes]) || !readVectorBytes(*evaluation, given[1], highBuf[0 .. inBytes]))
		return doir.core.host.HookResult.pending;
	if (evalPackLanes(inDescriptor, outDescriptor, lowBuf[0 .. inBytes], highBuf[0 .. inBytes], outBuf[0 .. cast(size_t) outDescriptor.totalBytes]) != doir.core.primitives.Status.defined)
		return doir.core.host.HookResult.pending;
	return finishVector(*evaluation, outDescriptor.vectorType, outBuf[0 .. cast(size_t) outDescriptor.totalBytes], result);
}


// --- helpers -----------------------------------------------------------------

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

private doir.core.host.HookResult finishVector(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId vectorType, const(ubyte)[] bytes, doir.core.components.semantics.Comptime* result) @trusted {
	doir.core.components.semantics.Comptime packed;
	if (!writeVectorValue(evaluation, vectorType, bytes, packed))
		return doir.core.host.HookResult.failed;
	*result = packed;
	return doir.core.host.HookResult.done;
}

private ecrs.registry.EntityId destinationType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
	if (declared is null) return ecrs.registry.invalidEntity;
	ecrs.registry.EntityId resolved = doir.core.types.demandThrough(evaluation, declared.type);
	if (evaluation.typeHook !is null) resolved = evaluation.typeHook(evaluation.typeContext, resolved);
	return resolved;
}

private ecrs.registry.EntityId prototypeReturnType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId prototype) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, prototype);
	if (declared is null) return ecrs.registry.invalidEntity;
	immutable fnType = doir.core.types.demandThrough(evaluation, declared.type);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType);
	return returned is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, returned.type);
}

private doir.core.primitives.Operation mapBinaryOp(VectorBinaryOp operation) {
	final switch (operation) {
		case VectorBinaryOp.add: return doir.core.primitives.Operation.add;
		case VectorBinaryOp.subtract: return doir.core.primitives.Operation.subtract;
		case VectorBinaryOp.multiply: return doir.core.primitives.Operation.multiply;
		case VectorBinaryOp.divide: return doir.core.primitives.Operation.divide;
		case VectorBinaryOp.maximum: return doir.core.primitives.Operation.max;
		case VectorBinaryOp.minimum: return doir.core.primitives.Operation.min;
	}
}

private ulong saturateFloatToInt(double value, doir.core.primitives.Number target) {
	if (value != value) return 0;
	immutable ulong mask = doir.core.primitives.maskOf(target.width);
	if (!target.signed) {
		if (value <= 0.0) return 0;
		immutable double upper = target.width == 64 ? 18_446_744_073_709_551_616.0 : cast(double) (1UL << target.width);
		if (value >= upper) return mask;
		return cast(ulong) value & mask;
	}
	immutable double limit = cast(double) (1UL << (target.width - 1));
	if (value >= limit) return target.width == 64 ? cast(ulong) long.max : (1UL << (target.width - 1)) - 1;
	if (value <= -limit) return (1UL << (target.width - 1)) & mask;
	return cast(ulong) cast(long) value & mask;
}

private float bitsToFloat32(ulong bits) @trusted {
	uint narrow = cast(uint) bits;
	return *cast(const(float)*) &narrow;
}

// wrapper: reinterprets float bits safely through a pointer
private uint float32ToBits(float value) @trusted {
	return *cast(const(uint)*) &value;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Exercise all vector evaluators across integer, float, f16, bf16, overflow, and promote/pack lanes.
	VectorDescriptor f32x4 = VectorDescriptor(0, 0, doir.core.primitives.Number(32, false, true), 4, 4, 16);
	VectorDescriptor u32x4 = VectorDescriptor(0, 0, doir.core.primitives.Number(32, false, false), 4, 4, 16);
	VectorDescriptor i32x4 = VectorDescriptor(0, 0, doir.core.primitives.Number(32, true, false), 4, 4, 16);
	VectorDescriptor f16x8 = VectorDescriptor(0, 0, doir.core.primitives.Number(16, false, true, false), 8, 2, 16);
	VectorDescriptor bf16x8 = VectorDescriptor(0, 0, doir.core.primitives.Number(16, false, true, true), 8, 2, 16);

	ubyte[16] left, right, accumulator, outBuf;
	evalSplat(f32x4, 0x4000_0000, left[]);
	evalSplat(f32x4, 0x3FC0_0000, right[]);
	evalSplat(f32x4, 0x3F80_0000, accumulator[]);
	assert(evalFusedMultiplyAdd(f32x4, accumulator[], left[], right[], outBuf[]) == doir.core.primitives.Status.defined, "f32x4 FMA succeeds");
	foreach (lane; 0 .. 4)
		assert(readLaneBits(outBuf[], lane, 4) == 0x4080_0000, "2.0 * 1.5 + 1.0 == 4.0");

	// Pack 2x4 f32 -> 8 f16 / 8 bf16, then promote low 4 lanes back to f32.
	ubyte[16] packed16, packedBF, promoted;
	assert(evalPackLanes(f32x4, f16x8, left[], right[], packed16[]) == doir.core.primitives.Status.defined, "pack f32 -> f16 succeeds");
	assert(evalPackLanes(f32x4, bf16x8, left[], right[], packedBF[]) == doir.core.primitives.Status.defined, "pack f32 -> bf16 succeeds");
	assert(readLaneBits(packed16[], 0, 2) == 0x4000, "low f16 lane is 2.0");
	assert(readLaneBits(packed16[], 4, 2) == 0x3E00, "high f16 lane is 1.5");
	assert(readLaneBits(packedBF[], 0, 2) == 0x4000, "low bf16 lane is 2.0");
	assert(readLaneBits(packedBF[], 4, 2) == 0x3FC0, "high bf16 lane is 1.5");
	assert(evalPromoteLanes(f16x8, f32x4, packed16[], promoted[]) == doir.core.primitives.Status.defined, "promote low f16 -> f32 succeeds");
	assert(readLaneBits(promoted[], 0, 4) == 0x4000_0000, "promoted f16 matches 2.0f");
	assert(evalPromoteLanes(bf16x8, f32x4, packedBF[], promoted[]) == doir.core.primitives.Status.defined, "promote low bf16 -> f32 succeeds");
	assert(readLaneBits(promoted[], 0, 4) == 0x4000_0000, "promoted bf16 matches 2.0f");

	// Saturating float -> int conversion matches Mizu.
	ubyte[16] fltSrc, intDst;
	writeLaneBits(fltSrc[], 0, 4, 0xC060_0000); // -3.5f
	writeLaneBits(fltSrc[], 1, 4, 0x7FC0_0000); // NaN
	writeLaneBits(fltSrc[], 2, 4, 0x7F80_0000); // +inf
	writeLaneBits(fltSrc[], 3, 4, 0xFF80_0000); // -inf
	assert(evalConvertLanes(f32x4, i32x4, fltSrc[], intDst[]) == doir.core.primitives.Status.defined, "f32 -> i32 saturating convert succeeds");
	assert(cast(int) readLaneBits(intDst[], 0, 4) == -3, "-3.5f truncates to -3");
	assert(cast(int) readLaneBits(intDst[], 1, 4) == 0, "NaN saturates to 0");
	assert(cast(int) readLaneBits(intDst[], 2, 4) == int.max, "+inf saturates to int.max");
	assert(cast(int) readLaneBits(intDst[], 3, 4) == int.min, "-inf saturates to int.min");

	// Overflow mask on shift_left with shift >= width flags non-zero lanes only.
	ubyte[16] intSrc, ovMask;
	writeLaneBits(intSrc[], 0, 4, 0);
	writeLaneBits(intSrc[], 1, 4, 1);
	writeLaneBits(intSrc[], 2, 4, 0x8000_0000);
	writeLaneBits(intSrc[], 3, 4, 5);
	assert(evalOverflow(VectorOverflowOp.shiftLeft, u32x4, u32x4, intSrc[], intSrc[], 32, ovMask[]) == doir.core.primitives.Status.defined, "shift overflow succeeds");
	assert(readLaneBits(ovMask[], 0, 4) == 0, "zero lane does not overflow on shift >= width");
	assert(readLaneBits(ovMask[], 1, 4) == uint.max, "non-zero lane overflows on shift >= width");
	assert(evalLaneBitmask(u32x4, ovMask[]) == 0b1110, "laneBitmask packs lane sign bits");
}

@system unittest { // end-to-end DOIR comptime evaluation of f16, bf16, std.types.vector (including vec3 layout), and 28-op std.vector.*
	static import doir.core.capi;
	static import fp.io;
	static import fp.string;

	const(char)* preludeDir = null;
	auto direct = fp.io.readFile("reference/compiler.doir");
	if (!direct.isNull) {
		fp.string.free(direct.get);
		preludeDir = ".";
	} else {
		auto parent = fp.io.readFile("../reference/compiler.doir");
		if (!parent.isNull) {
			fp.string.free(parent.get);
			preludeDir = "..";
		}
	}
	if (preludeDir is null) return;

	doir.core.capi.DoirOptions opts;
	doir.core.capi.doir_options_init(&opts);
	opts.prelude_dir = preludeDir;
	doir.core.capi.DoirContext* context = null;
	assert(doir.core.capi.doir_mizu_jit_create(&opts, &context) == doir.core.capi.DoirStatus.DOIR_OK, "creates Mizu JIT context");
	scope(exit) doir.core.capi.doir_context_destroy(context);

	static immutable string source =
		"b16 : std.pointer_sized = 16\n"
		~ "has_f16 : std.u1 = std.numbers.float_available(b16)\n"
		~ "has_bf16 : std.u1 = std.numbers.bfloat_available(b16)\n"
		~ "f16_is_bf : std.u1 = std.numbers.is_bfloat(std.numbers.f16)\n"
		~ "bf16_is_bf : std.u1 = std.numbers.is_bfloat(std.numbers.bf16)\n"
		~ "h1 : std.numbers.f16 = 1.5\n"
		~ "h2 : std.numbers.f16 = 2.0\n"
		~ "h_prod : std.numbers.f16 = std.float.multiply(h1, h2)\n"
		~ "h_as_u16 : std.numbers.u16 = std.reinterpret_bits(h_prod)\n"
		~ "b1 : std.numbers.bf16 = 1.5\n"
		~ "b2 : std.numbers.bf16 = 2.0\n"
		~ "b_prod : std.numbers.bf16 = std.float.multiply(b1, b2)\n"
		~ "b_as_u16 : std.numbers.u16 = std.reinterpret_bits(b_prod)\n"
		~ "n3 : std.pointer_sized = 3\n"
		~ "n4 : std.pointer_sized = 4\n"
		~ "n8 : std.pointer_sized = 8\n"
		~ "v3f32 : type = std.types.vector(std.numbers.f32, n3)\n"
		~ "v4f32 : type = std.types.vector(std.numbers.f32, n4)\n"
		~ "v4u32 : type = std.types.vector(std.numbers.u32, n4)\n"
		~ "v8f16 : type = std.types.vector(std.numbers.f16, n8)\n"
		~ "v3_size : std.pointer_sized = std.types.size_bits(v3f32)\n"
		~ "v3_align : std.pointer_sized = std.types.align_bits(v3f32)\n"
		~ "v3_stride : std.pointer_sized = std.types.stride_bits(v3f32)\n"
		~ "v3_is_vec : std.u1 = std.types.is_vector(v3f32)\n"
		~ "v3_lanes : std.pointer_sized = std.types.vector_lane_count(v3f32)\n"
		~ "f2 : std.numbers.f32 = 2.0\n"
		~ "f3 : std.numbers.f32 = 3.0\n"
		~ "f1 : std.numbers.f32 = 1.0\n"
		~ "vf_a : v4f32 = std.vector.splat(f2)\n"
		~ "vf_b : v4f32 = std.vector.splat(f3)\n"
		~ "vf_c : v4f32 = std.vector.splat(f1)\n"
		~ "vf_fma : v4f32 = std.vector.fused_multiply_add(vf_c, vf_a, vf_b)\n"
		~ "idx0 : std.pointer_sized = 0\n"
		~ "idx2 : std.pointer_sized = 2\n"
		~ "f_lane0 : std.numbers.f32 = std.vector.extract_lane(vf_fma, idx0)\n"
		~ "f_lane0_bits : std.numbers.u32 = std.reinterpret_bits(f_lane0)\n"
		~ "vf_less : v4u32 = std.vector.is_less(vf_a, vf_b)\n"
		~ "vf_mask : std.pointer_sized = std.vector.lane_bitmask(vf_less)\n"
		~ "packed_h : v8f16 = std.vector.pack_lanes(vf_a, vf_b)\n"
		~ "promoted_h : v4f32 = std.vector.promote_lanes(packed_h)\n"
		~ "prom_lane2 : std.numbers.f32 = std.vector.extract_lane(promoted_h, idx2)\n"
		~ "prom_lane2_bits : std.numbers.u32 = std.reinterpret_bits(prom_lane2)\n"
		~ "check_all : () -> std.numbers.u64 = {\n"
		~ "\tc1 : std.numbers.u16 = std.comptime_to_runtime(h_as_u16)\n"
		~ "\tc2 : std.numbers.u16 = std.comptime_to_runtime(b_as_u16)\n"
		~ "\tc3 : std.pointer_sized = std.comptime_to_runtime(v3_size)\n"
		~ "\tc4 : std.pointer_sized = std.comptime_to_runtime(v3_align)\n"
		~ "\tc5 : std.pointer_sized = std.comptime_to_runtime(v3_stride)\n"
		~ "\tc6 : std.numbers.u32 = std.comptime_to_runtime(f_lane0_bits)\n"
		~ "\tc7 : std.pointer_sized = std.comptime_to_runtime(vf_mask)\n"
		~ "\tc8 : std.numbers.u32 = std.comptime_to_runtime(prom_lane2_bits)\n"
		~ "\tflag_a : std.u1 = std.logical_and(has_f16, has_bf16)\n"
		~ "\tflag_b : std.u1 = std.logical_not(f16_is_bf)\n"
		~ "\tflag_c : std.u1 = std.logical_and(flag_a, flag_b)\n"
		~ "\tflag_d : std.u1 = std.logical_and(flag_c, bf16_is_bf)\n"
		~ "\tflag_e : std.u1 = std.logical_and(flag_d, v3_is_vec)\n"
		~ "\tflag_rt : std.u1 = std.comptime_to_runtime(flag_e)\n"
		~ "\tmsg : std.c_string = \"flags\"\n"
		~ "\t_ : void = std.diagnostics.assert(flag_rt, msg)\n"
		~ "\tlanes_rt : std.pointer_sized = std.comptime_to_runtime(v3_lanes)\n"
		~ "\tu1 : std.numbers.u64 = std.numbers.widen(c1)\n"
		~ "\tu2 : std.numbers.u64 = std.numbers.widen(c2)\n"
		~ "\tu3 : std.numbers.u64 = std.numbers.widen(c3)\n"
		~ "\tu4 : std.numbers.u64 = std.numbers.widen(c4)\n"
		~ "\tu5 : std.numbers.u64 = std.numbers.widen(c5)\n"
		~ "\tu6 : std.numbers.u64 = std.numbers.widen(c6)\n"
		~ "\tu7 : std.numbers.u64 = std.numbers.widen(c7)\n"
		~ "\tu8 : std.numbers.u64 = std.numbers.widen(c8)\n"
		~ "\tu9 : std.numbers.u64 = std.numbers.widen(lanes_rt)\n"
		~ "\ts1 : std.numbers.u64 = std.integer.add(u1, u2)\n"
		~ "\ts2 : std.numbers.u64 = std.integer.add(s1, u3)\n"
		~ "\ts3 : std.numbers.u64 = std.integer.add(s2, u4)\n"
		~ "\ts4 : std.numbers.u64 = std.integer.add(s3, u5)\n"
		~ "\ts5 : std.numbers.u64 = std.integer.add(s4, u6)\n"
		~ "\ts6 : std.numbers.u64 = std.integer.add(s5, u7)\n"
		~ "\ts7 : std.numbers.u64 = std.integer.add(s6, u8)\n"
		~ "\ts8 : std.numbers.u64 = std.integer.add(s7, u9)\n"
		~ "\t_ : _ = std.return(s8)\n"
		~ "}\n"
		~ "runtime_half : (a_raw: std.numbers.u64, b_raw: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\ta16 : std.numbers.u16 = std.numbers.truncate(a_raw)\n"
		~ "\tb16 : std.numbers.u16 = std.numbers.truncate(b_raw)\n"
		~ "\ta : std.numbers.f16 = std.reinterpret_bits(a16)\n"
		~ "\tb : std.numbers.bf16 = std.reinterpret_bits(b16)\n"
		~ "\ta32 : std.numbers.f32 = std.numbers.float_convert(a)\n"
		~ "\tb32 : std.numbers.f32 = std.numbers.float_convert(b)\n"
		~ "\tsum : std.numbers.f32 = std.float.add(a32, b32)\n"
		~ "\tback : std.numbers.f16 = std.numbers.float_convert(sum)\n"
		~ "\tbits16 : std.numbers.u16 = std.reinterpret_bits(back)\n"
		~ "\tout : std.numbers.u64 = std.numbers.widen(bits16)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n"
		~ "v4i32 : type = std.types.vector(std.numbers.i32, n4)\n"
		~ "v3f32_ptr : type = compiler.pointer(v3f32)\n"
		~ "vec_helper : (x: v4f32, y: v4f32) -> v4f32 = {\n"
		~ "\tone_c : std.numbers.f32 = 1.0\n"
		~ "\tone_v : v4f32 = std.vector.splat(one_c)\n"
		~ "\tone_rt : v4f32 = std.comptime_to_runtime(one_v)\n"
		~ "\tr : v4f32 = std.vector.fused_multiply_add(one_rt, x, y)\n"
		~ "\t_ : _ = std.return(r)\n"
		~ "}\n"
		~ "runtime_simd : (seed_raw: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\ts32 : std.numbers.u32 = std.numbers.truncate(seed_raw)\n"
		~ "\tsf : std.numbers.f32 = std.numbers.float_convert(s32)\n"
		~ "\tva : v4f32 = std.vector.splat(sf)\n"
		~ "\tthree_c : std.numbers.f32 = 3.0\n"
		~ "\tthree_rt : std.numbers.f32 = std.comptime_to_runtime(three_c)\n"
		~ "\tvb : v4f32 = std.vector.splat(three_rt)\n"
		~ "\ti1_c : std.pointer_sized = 1\n"
		~ "\ti1 : std.pointer_sized = std.comptime_to_runtime(i1_c)\n"
		~ "\tvb1 : v4f32 = std.vector.insert_lane(vb, sf, i1)\n"
		~ "\tfma : v4f32 = vec_helper(va, vb1)\n"
		~ "\t// lane0 = 1 + 2*3 = 7.0, lane1 = 1 + 2*2 = 5.0\n"
		~ "\tp_h : v8f16 = std.vector.pack_lanes(fma, vb1)\n"
		~ "\tq_f : v4f32 = std.vector.promote_lanes(p_h)\n"
		~ "\tlt_mask : v4u32 = std.vector.is_less(vb1, q_f)\n"
		~ "\tbm : std.pointer_sized = std.vector.lane_bitmask(lt_mask)\n"
		~ "\t// All 4 lanes of vb1 ([3,2,3,3]) < q_f ([7,5,7,7]) => bm == 15\n"
		~ "\tslot : v3f32_ptr = std.stack.allocate(v3f32)\n"
		~ "\tv3 : v3f32 = std.vector.splat(sf)\n"
		~ "\t_ : v3f32 = std.pointers.store(slot, v3)\n"
		~ "\tv3_back : v3f32 = std.pointers.load(slot)\n"
		~ "\tzero_c : std.pointer_sized = 0\n"
		~ "\tzero_rt : std.pointer_sized = std.comptime_to_runtime(zero_c)\n"
		~ "\tl0 : std.numbers.f32 = std.vector.extract_lane(q_f, zero_rt)\n"
		~ "\tl1 : std.numbers.f32 = std.vector.extract_lane(v3_back, i1)\n"
		~ "\tsum_f : std.numbers.f32 = std.float.add(l0, l1)\n"
		~ "\tsum_u : std.numbers.u64 = std.numbers.float_convert(sum_f)\n"
		~ "\t// sum_u = 7 + 2 = 9; 9 * 100 + 15 = 915\n"
		~ "\thundred_c : std.numbers.u64 = 100\n"
		~ "\thundred : std.numbers.u64 = std.comptime_to_runtime(hundred_c)\n"
		~ "\tscaled : std.numbers.u64 = std.integer.multiply(sum_u, hundred)\n"
		~ "\tout : std.numbers.u64 = std.integer.add(scaled, bm)\n"
		~ "\t_ : _ = std.return(out)\n"
		~ "}\n";

	assert(doir.core.capi.doir_load_source(context, "simd_comptime.doir", source.ptr, source.length) == doir.core.capi.DoirStatus.DOIR_OK, "loads f16/bf16/vector DOIR program");
	doir.core.capi.DoirValue outVal;
	assert(doir.core.capi.doir_call(context, "check_all", null, 0, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "runs check_all");
	// Expected: f16(3.0)=0x4200 + bf16(3.0)=0x4040 + 96 + 128 + 128 + f32(7.0)=0x40E0_0000 + 0xF + f32(2.0)=0x4000_0000 + 3
	immutable ulong expected = 0x4200UL + 0x4040UL + 96UL + 128UL + 128UL + 0x40E0_0000UL + 15UL + 0x4000_0000UL + 3UL;
	assert(outVal.as.u64 == expected, "comptime f16, bf16, vec3 layout, and vector ops match exact expected sum");

	doir.core.capi.DoirValue[2] halfArgs;
	halfArgs[0].kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	halfArgs[0].as.u64 = 0x3E00UL; // f16(1.5)
	halfArgs[1].kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	halfArgs[1].as.u64 = 0x4000UL; // bf16(2.0)
	assert(doir.core.capi.doir_call(context, "runtime_half", halfArgs.ptr, 2, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "runs runtime_half in Mizu");
	assert(outVal.as.u64 == 0x4300UL, "Mizu runtime f16 + bf16 -> f16 matches 3.5 (0x4300)");

	doir.core.capi.DoirValue[1] simdArgs;
	simdArgs[0].kind = doir.core.capi.DoirValueKind.DOIR_VAL_U64;
	simdArgs[0].as.u64 = 2UL;
	assert(doir.core.capi.doir_call(context, "runtime_simd", simdArgs.ptr, 1, &outVal) == doir.core.capi.DoirStatus.DOIR_OK, "runs runtime_simd in Mizu");
	assert(outVal.as.u64 == 915UL, "Mizu runtime SIMD FMA, pack/promote, bitmask, vec3 stack load/store, and vector call match 915");
}
