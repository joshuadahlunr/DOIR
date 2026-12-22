/// The comptime bodies of the machine primitives (`C-Interpret`): arithmetic, comparisons, bitwise and logical operations, conversions and overflow tests, with the semantics of §13 at the target's widths (`H-Target`), whatever the host's.
/// Integers wrap at their width (`N-Wrap`), read as two's complement when `Signed`; a division or remainder by zero and a shift by at least the width are undefined (`N-Undefined`), which a comptime evaluation reports (`C-Interpret`).
/// Floats are IEEE 754 binary16 (`f16`), brain float16 (`bf16`), binary32 (`f32`), and binary64 (`f64`), rounding to nearest, ties to even (`N-Float`); conversions extend, truncate or round (`N-Convert`, `N-FloatConvert`), and an overflow test says whether the exact result leaves the type's range (`N-Overflow`).
/// Values cross as their bits in a `ulong`, low bits first.
///
/// Examples:
/// ---
/// immutable u8 = Number(8, false, false);
/// assert(evaluate(Operation.add, u8, 250, 10) == Answer(4));
/// assert(evaluate(Operation.divide, u8, 1, 0).status == Status.undefined);
/// ---
module doir.core.primitives;

static import mizu.instructions.bf16;
static import mizu.instructions.f16;

version(unittest) static import fp.algorithms;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// What a primitive's operands are: an integer of `width` bits, `signed` or not, or a float of `width` bits (`f16`, `bf16`, `f32`, `f64`, or x87 `f80`).
struct Number {
	ulong width; /// Storage width in bits (`1..64`, or `128` for `u128`/`i128`/`f80`).
	bool signed; /// Read as two's complement.
	bool float_; /// An IEEE 754 binary float (`f16`, `bf16`, `f32`, `f64`, or `f80`).
	bool bfloat = false; /// True for brain floating-point (`bf16`), false for standard IEEE binary formats.
	bool extendedFloat = false; /// True for 80-bit IEEE extended floating-point (`f80`, stored in 128 bits on x86-64).
}

/// The primitives.
enum Operation : ubyte {
	add, subtract, multiply, divide, remainder, negate, max, min, /// Arithmetic.
	isEqual, isNotEqual, isLess, isLessEqual, isGreater, isGreaterEqual, isNegative, isPositive, /// Comparisons, giving 0 or 1.
	bitwiseAnd, bitwiseOr, bitwiseXor, bitwiseNot, shiftLeft, shiftRight, /// Bits; a right shift of a signed integer is arithmetic.
	logicalAnd, logicalOr, logicalNot, /// On `u1`.
}

/// How a primitive went.
enum Status : ubyte {
	defined, /// `bits` is the answer.
	undefined, /// It is undefined there (`N-Undefined`), which a comptime evaluation reports.
	unsupported, /// The operands are of a width or kind the primitive has no body for, such as a 16-bit float.
}

/// A primitive's answer.
struct Answer {
	ulong bits; /// Its bits, if `status` is `defined`.
	Status status = Status.defined; /// Whether there is one.
}


// --- integers ----------------------------------------------------------------

/// The bits of a `width`-bit integer: all ones below `width`.
///
/// Params:
///   width = The `width` argument.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(maskOf(8) == 0xFF);
/// assert(maskOf(64) == ulong.max);
/// ---
ulong maskOf(ulong width) {
	assert(width >= 1, "an integer of no width or wider than 64 bits");
	assert(width <= 64, "an integer of no width or wider than 64 bits");

	return width == 64 ? ulong.max : (1UL << width) - 1;
}

// `bits` of a `width`-bit integer read as two's complement.
private long signedOf(ulong bits, ulong width) {
	immutable masked = bits & maskOf(width);
	immutable isNegative = width < 64 && ((masked >> (width - 1)) & 1) != 0;
	return isNegative ? cast(long) (masked | ~maskOf(width)) : cast(long) masked;
}

// Whether `t`'s operands order `a` before `b`.
private bool less(Number numberType, ulong leftBits, ulong rightBits) {
	return numberType.signed ? signedOf(leftBits, numberType.width) < signedOf(rightBits, numberType.width) : (leftBits & maskOf(numberType.width)) < (rightBits & maskOf(numberType.width));
}

private Answer integerArithmetic(Operation operation, Number numberType, ulong leftBits, ulong rightBits) {
	immutable mask = maskOf(numberType.width);
	leftBits &= mask;
	rightBits &= mask;
	final switch (operation) {
		case Operation.add: return Answer((leftBits + rightBits) & mask);
		case Operation.subtract: return Answer((leftBits - rightBits) & mask);
		case Operation.multiply: return Answer((leftBits * rightBits) & mask);
		case Operation.negate: return Answer((0 - leftBits) & mask);
		case Operation.divide, Operation.remainder:
			if (rightBits == 0) return Answer(0, Status.undefined);
			if (!numberType.signed) return Answer((operation == Operation.divide ? leftBits / rightBits : leftBits % rightBits) & mask);
			immutable leftSigned = signedOf(leftBits, numberType.width), rightSigned = signedOf(rightBits, numberType.width);
			// The one quotient that leaves the range wraps back to the dividend, its remainder 0 (N-Wrap).
			if (rightSigned == -1) return Answer(operation == Operation.divide ? (0 - leftBits) & mask : 0);
			return Answer(cast(ulong) (operation == Operation.divide ? leftSigned / rightSigned : leftSigned % rightSigned) & mask);
		case Operation.max: return Answer(less(numberType, leftBits, rightBits) ? rightBits : leftBits);
		case Operation.min: return Answer(less(numberType, leftBits, rightBits) ? leftBits : rightBits);
		case Operation.isEqual, Operation.isNotEqual, Operation.isLess, Operation.isLessEqual, Operation.isGreater, Operation.isGreaterEqual, Operation.isNegative, Operation.isPositive,
			Operation.bitwiseAnd, Operation.bitwiseOr, Operation.bitwiseXor, Operation.bitwiseNot, Operation.shiftLeft, Operation.shiftRight,
			Operation.logicalAnd, Operation.logicalOr, Operation.logicalNot: assert(false, "no arithmetic");
	}
}

private Answer integerOther(Operation operation, Number numberType, ulong leftBits, ulong rightBits) {
	immutable mask = maskOf(numberType.width);
	leftBits &= mask;
	rightBits &= mask;
	switch (operation) {
		case Operation.isEqual: return Answer(leftBits == rightBits);
		case Operation.isNotEqual: return Answer(leftBits != rightBits);
		case Operation.isLess: return Answer(less(numberType, leftBits, rightBits));
		case Operation.isLessEqual: return Answer(!less(numberType, rightBits, leftBits));
		case Operation.isGreater: return Answer(less(numberType, rightBits, leftBits));
		case Operation.isGreaterEqual: return Answer(!less(numberType, leftBits, rightBits));
		case Operation.isNegative: return Answer(numberType.signed && signedOf(leftBits, numberType.width) < 0);
		case Operation.isPositive: return Answer(numberType.signed ? signedOf(leftBits, numberType.width) > 0 : leftBits != 0);
		case Operation.bitwiseAnd: return Answer(leftBits & rightBits);
		case Operation.bitwiseOr: return Answer(leftBits | rightBits);
		case Operation.bitwiseXor: return Answer(leftBits ^ rightBits);
		case Operation.bitwiseNot: return Answer(~leftBits & mask);
		case Operation.shiftLeft, Operation.shiftRight:
			if (rightBits >= numberType.width) return Answer(0, Status.undefined);
			if (operation == Operation.shiftLeft) return Answer((leftBits << rightBits) & mask);
			return Answer(numberType.signed ? cast(ulong) (signedOf(leftBits, numberType.width) >> rightBits) & mask : leftBits >> rightBits);
		case Operation.logicalAnd: return Answer((leftBits & rightBits) & 1);
		case Operation.logicalOr: return Answer((leftBits | rightBits) & 1);
		case Operation.logicalNot: return Answer(~leftBits & 1);
		default: assert(false, "not a comparison, bit or logical operation");
	}
}


// --- floats ------------------------------------------------------------------

// The bits of float `v`, which D reads only through a pointer.
private ulong bitsOf(F)(F inputBits) @trusted {
	static if (is(F == float)) return *cast(uint*) &inputBits;
	else return *cast(ulong*) &inputBits;
}

private Answer floatOperation(F)(Operation operation, F leftSigned, F rightSigned) @trusted {
	immutable nan = leftSigned != leftSigned || rightSigned != rightSigned;
	switch (operation) {
		case Operation.add: return Answer(bitsOf(leftSigned + rightSigned));
		case Operation.subtract: return Answer(bitsOf(leftSigned - rightSigned));
		case Operation.multiply: return Answer(bitsOf(leftSigned * rightSigned));
		case Operation.divide: return Answer(bitsOf(leftSigned / rightSigned));
		case Operation.remainder: return Answer(bitsOf(leftSigned % rightSigned));
		case Operation.negate: return Answer(bitsOf(-leftSigned));
		case Operation.max: return Answer(bitsOf(nan ? F.nan : leftSigned > rightSigned ? leftSigned : rightSigned));
		case Operation.min: return Answer(bitsOf(nan ? F.nan : leftSigned < rightSigned ? leftSigned : rightSigned));
		case Operation.isEqual: return Answer(leftSigned == rightSigned);
		case Operation.isNotEqual: return Answer(leftSigned != rightSigned);
		case Operation.isLess: return Answer(leftSigned < rightSigned);
		case Operation.isLessEqual: return Answer(leftSigned <= rightSigned);
		case Operation.isGreater: return Answer(leftSigned > rightSigned);
		case Operation.isGreaterEqual: return Answer(leftSigned >= rightSigned);
		case Operation.isNegative: return Answer(leftSigned < 0);
		case Operation.isPositive: return Answer(leftSigned > 0);
		default: return Answer(0, Status.unsupported);
	}
}

private F floatOf(F)(ulong bits) @trusted {
	static if (is(F == float)) {
		uint narrow = cast(uint) bits;
		return *cast(float*) &narrow;
	} else return *cast(double*) &bits;
}

/// Reports whether `numberType` describes a supported float format (`f16`, `bf16`, `f32`, or `f64`).
///
/// Params:
///   numberType = Numeric type descriptor.
///
/// Returns: True when `numberType.float_` is a supported binary float format.
///
/// Examples:
/// ---
/// assert(isSupportedFloat(Number(16, false, true, false)));
/// assert(isSupportedFloat(Number(16, false, true, true)));
/// assert(!isSupportedFloat(Number(32, false, true, true)));
/// ---
bool isSupportedFloat(Number numberType) {
	if (!numberType.float_) return false;
	if (numberType.extendedFloat) return numberType.width == 128 && !numberType.bfloat;
	if (numberType.bfloat) return numberType.width == 16;
	return numberType.width == 16 || numberType.width == 32 || numberType.width == 64;
}

/// Decodes a supported float bit pattern (`f16`, `bf16`, `f32`, or `f64`) losslessly into a `double`.
///
/// Params:
///   numberType = Supported floating-point descriptor.
///   bits = Raw bit pattern of the float.
///
/// Returns: Exact `double` value corresponding to `bits`.
///
/// Examples:
/// ---
/// assert(decodeFloat64(Number(16, false, true, false), 0x3E00) == 1.5);
/// assert(decodeFloat64(Number(16, false, true, true), 0x3FC0) == 1.5);
/// ---
double decodeFloat64(Number numberType, ulong bits) {
	if (numberType.width == 16)
		return numberType.bfloat ? mizu.instructions.bf16.bf16ToF64(cast(ushort) bits) : mizu.instructions.f16.f16ToF64(cast(ushort) bits);
	if (numberType.width == 32) return cast(double) floatOf!float(bits);
	return floatOf!double(bits);
}

/// Encodes `value` into the raw bit pattern of supported float format `numberType` using round-to-nearest-ties-to-even.
///
/// Params:
///   numberType = Supported floating-point descriptor.
///   value = Double-precision floating-point value to encode.
///
/// Returns: Encoded IEEE 754 or `bf16` bit pattern in the low bits.
///
/// Examples:
/// ---
/// assert(encodeFloatBits(Number(16, false, true, false), 1.5) == 0x3E00);
/// assert(encodeFloatBits(Number(16, false, true, true), 1.5) == 0x3FC0);
/// ---
ulong encodeFloatBits(Number numberType, double value) {
	if (numberType.width == 16)
		return numberType.bfloat ? mizu.instructions.bf16.f64ToBF16(value) : mizu.instructions.f16.f64ToF16(value);
	if (numberType.width == 32) return bitsOf(cast(float) value);
	return bitsOf(value);
}

// Rounds an integer to double using round-to-odd when bits below the 53-bit significand are discarded, preventing double-rounding on narrow targets (`bf16`, `f16`, `f32`).
private double integerToDoubleSticky(bool signed, ulong width, ulong inputBits) {
	immutable ulong masked = inputBits & maskOf(width);
	if (!signed) {
		immutable double direct = cast(double) masked;
		if (width <= 53 || masked <= (1UL << 53) || cast(ulong) direct == masked) return direct;
		return floatOf!double(bitsOf(direct) | 1UL);
	}
	immutable long signedValue = signedOf(masked, width);
	immutable double direct = cast(double) signedValue;
	if (width <= 54) return direct;
	immutable ulong magnitude = signedValue < 0 ? (0UL - cast(ulong) signedValue) : cast(ulong) signedValue;
	if (magnitude <= (1UL << 53) || cast(ulong) (signedValue < 0 ? -direct : direct) == magnitude) return direct;
	return floatOf!double(bitsOf(direct) | 1UL);
}

// Evaluates 16-bit binary16 or bfloat16 operations in double precision (53 > 2*11 + 2), guaranteeing exact single rounding.
private Answer floatOperation16(Operation operation, Number numberType, ulong leftBits, ulong rightBits) {
	immutable double leftValue = decodeFloat64(numberType, leftBits);
	immutable double rightValue = decodeFloat64(numberType, rightBits);
	immutable bool nan = leftValue != leftValue || rightValue != rightValue;
	immutable ulong quietNaN = numberType.bfloat ? 0x7FC0UL : 0x7E00UL;
	switch (operation) {
		case Operation.add: return Answer(encodeFloatBits(numberType, leftValue + rightValue));
		case Operation.subtract: return Answer(encodeFloatBits(numberType, leftValue - rightValue));
		case Operation.multiply: return Answer(encodeFloatBits(numberType, leftValue * rightValue));
		case Operation.divide: return Answer(encodeFloatBits(numberType, leftValue / rightValue));
		case Operation.remainder: return Answer(encodeFloatBits(numberType, leftValue % rightValue));
		case Operation.negate: return Answer((leftBits ^ 0x8000UL) & 0xFFFFUL);
		case Operation.max: return Answer(nan ? quietNaN : encodeFloatBits(numberType, leftValue > rightValue ? leftValue : rightValue));
		case Operation.min: return Answer(nan ? quietNaN : encodeFloatBits(numberType, leftValue < rightValue ? leftValue : rightValue));
		case Operation.isEqual: return Answer(leftValue == rightValue);
		case Operation.isNotEqual: return Answer(leftValue != rightValue);
		case Operation.isLess: return Answer(leftValue < rightValue);
		case Operation.isLessEqual: return Answer(leftValue <= rightValue);
		case Operation.isGreater: return Answer(leftValue > rightValue);
		case Operation.isGreaterEqual: return Answer(leftValue >= rightValue);
		case Operation.isNegative: return Answer(leftValue < 0.0);
		case Operation.isPositive: return Answer(leftValue > 0.0);
		default: return Answer(0, Status.unsupported);
	}
}


/// `operation` on `a` and `b`, of type `t` (`C-Interpret`); a unary one ignores `b`.
/// Returns `Status.undefined` where the spec leaves it undefined (`N-Undefined`), and `Status.unsupported` for an unsupported float width or a bit or logical operation on a float.
///
/// Params:
///   operation = The primitive operation to evaluate.
///   numberType = The numeric type descriptor.
///   leftBits = The left operand bit pattern.
///   rightBits = The right operand bit pattern.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// immutable i8 = Number(8, true, false);
/// assert(evaluate(Operation.isLess, i8, 0xFF, 0) == Answer(1), "0xFF is -1 as an i8");
/// ---
Answer evaluate(Operation operation, Number numberType, ulong leftBits, ulong rightBits) {
	if (numberType.float_) {
		if (!isSupportedFloat(numberType) || numberType.extendedFloat) return Answer(0, Status.unsupported);
		if (numberType.width == 16) return floatOperation16(operation, numberType, leftBits, rightBits);
		if (numberType.width == 32) return floatOperation!float(operation, floatOf!float(leftBits), floatOf!float(rightBits));
		return floatOperation!double(operation, floatOf!double(leftBits), floatOf!double(rightBits));
	}
	if (numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	final switch (operation) {
		case Operation.add, Operation.subtract, Operation.multiply, Operation.divide, Operation.remainder, Operation.negate, Operation.max, Operation.min:
			return integerArithmetic(operation, numberType, leftBits, rightBits);
		case Operation.isEqual, Operation.isNotEqual, Operation.isLess, Operation.isLessEqual, Operation.isGreater, Operation.isGreaterEqual, Operation.isNegative, Operation.isPositive,
			Operation.bitwiseAnd, Operation.bitwiseOr, Operation.bitwiseXor, Operation.bitwiseNot, Operation.shiftLeft, Operation.shiftRight,
			Operation.logicalAnd, Operation.logicalOr, Operation.logicalNot:
			return integerOther(operation, numberType, leftBits, rightBits);
	}
}


// --- conversions -------------------------------------------------------------

/// `v` of type `from` as type `to`: an integer sign- or zero-extended, by `from`'s signedness, or truncated to `to`'s width (`N-Convert`); through a float, rounded to nearest or truncated toward zero (`N-FloatConvert`).
/// Returns `Status.undefined` for a float out of the integer's range or not a number, and `Status.unsupported` for an unsupported float format.
///
/// Params:
///   from = The starting offset or source type.
///   to = The ending offset or target type.
///   inputBits = The input operand bit pattern.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// assert(convert(Number(8, true, false), Number(32, false, false), 0xFF) == Answer(0xFFFF_FFFF), "-1 sign-extends");
/// assert(convert(Number(32, false, false), Number(8, false, false), 0x1234) == Answer(0x34));
/// ---
Answer convert(Number from, Number to, ulong inputBits) {
	if ((!from.float_ && (from.width == 0 || from.width > 64)) || (!to.float_ && (to.width == 0 || to.width > 64))) return Answer(0, Status.unsupported);
	if (!from.float_ && !to.float_) return Answer((from.signed ? cast(ulong) signedOf(inputBits, from.width) : inputBits & maskOf(from.width)) & maskOf(to.width));
	if ((from.float_ && (!isSupportedFloat(from) || from.extendedFloat)) || (to.float_ && (!isSupportedFloat(to) || to.extendedFloat))) return Answer(0, Status.unsupported);
	immutable double value = from.float_ ? decodeFloat64(from, inputBits) : 0.0;
	if (!to.float_) {
		if (value != value) return Answer(0, Status.undefined);
		// The range of the integer, as doubles: a value at or past either end does not fit.
		immutable double low = to.signed ? -cast(double) (1UL << (to.width - 1)) : -1, high = to.signed ? cast(double) (1UL << (to.width - 1)) : (to.width == 64 ? 18_446_744_073_709_551_616.0 : cast(double) (1UL << to.width));
		immutable bool aboveLow = to.signed ? (to.width < 55 ? value > low - 1 : value >= low) : value > low;
		if (!(aboveLow && value < high)) return Answer(0, Status.undefined);
		return Answer((to.signed ? cast(ulong) cast(long) value : cast(ulong) value) & maskOf(to.width));
	}
	if (!from.float_) {
		if (to.width == 16)
			return Answer(encodeFloatBits(to, integerToDoubleSticky(from.signed, from.width, inputBits)));
		if (to.width == 32) {
			float rounded = from.signed ? cast(float) signedOf(inputBits, from.width) : cast(float) (inputBits & maskOf(from.width));
			return Answer(bitsOf(rounded));
		}
		double rounded = from.signed ? cast(double) signedOf(inputBits, from.width) : cast(double) (inputBits & maskOf(from.width));
		return Answer(bitsOf(rounded));
	}
	if (from.width == to.width && from.bfloat == to.bfloat)
		return Answer(inputBits & maskOf(to.width));
	if (from.width == 32 && to.width == 16) {
		immutable float source32 = floatOf!float(inputBits);
		return Answer(to.bfloat ? mizu.instructions.bf16.f32ToBF16(source32) : mizu.instructions.f16.f32ToF16(source32));
	}
	return Answer(encodeFloatBits(to, value));
}


// --- overflow ----------------------------------------------------------------

/// Whether the exact result of `operation` on integers `a` and `b` of type `t` lies outside `t`'s range (`N-Overflow`); for `Operation.negate`, `b` is ignored.
/// A division or remainder by zero gives `Status.undefined`, and a float `Status.unsupported`.
///
/// Params:
///   operation = The primitive operation to evaluate.
///   numberType = The numeric type descriptor.
///   leftBits = The left operand bit pattern.
///   rightBits = The right operand bit pattern.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// immutable u8 = Number(8, false, false);
/// assert(wouldOverflow(Operation.add, u8, 200, 100) == Answer(1));
/// assert(wouldOverflow(Operation.add, u8, 100, 100) == Answer(0));
/// ---
Answer wouldOverflow(Operation operation, Number numberType, ulong leftBits, ulong rightBits) {
	if (numberType.float_ || numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	immutable mask = maskOf(numberType.width);
	leftBits &= mask;
	rightBits &= mask;
	// The exact result is computed in 128 bits, a high word and a low word.
	static struct Wide { long high; ulong low; }
	static Wide widen(long inputBits) { return Wide(inputBits < 0 ? -1 : 0, cast(ulong) inputBits); }
	immutable leftSigned = numberType.signed ? widen(signedOf(leftBits, numberType.width)) : Wide(0, leftBits), rightSigned = numberType.signed ? widen(signedOf(rightBits, numberType.width)) : Wide(0, rightBits);
	Wide exact;
	switch (operation) {
		case Operation.add:
			exact.low = leftSigned.low + rightSigned.low;
			exact.high = leftSigned.high + rightSigned.high + (exact.low < leftSigned.low);
			break;
		case Operation.subtract:
			exact.low = leftSigned.low - rightSigned.low;
			exact.high = leftSigned.high - rightSigned.high - (leftSigned.low < rightSigned.low);
			break;
		case Operation.negate:
			exact.low = 0 - leftSigned.low;
			exact.high = 0 - leftSigned.high - (leftSigned.low != 0);
			break;
		case Operation.multiply:
			// Operands of 64 bits split into halves, so each partial product fits in a word.
			immutable negative = (leftSigned.high < 0) != (rightSigned.high < 0);
			immutable unsignedBits = leftSigned.high < 0 ? 0 - leftSigned.low : leftSigned.low, inputBits = rightSigned.high < 0 ? 0 - rightSigned.low : rightSigned.low;
			immutable ulong l0 = (unsignedBits & 0xFFFF_FFFF) * (inputBits & 0xFFFF_FFFF), l1 = (unsignedBits >> 32) * (inputBits & 0xFFFF_FFFF), l2 = (unsignedBits & 0xFFFF_FFFF) * (inputBits >> 32), l3 = (unsignedBits >> 32) * (inputBits >> 32);
			immutable middle = (l0 >> 32) + (l1 & 0xFFFF_FFFF) + (l2 & 0xFFFF_FFFF);
			ulong low = (middle << 32) | (l0 & 0xFFFF_FFFF), high = l3 + (l1 >> 32) + (l2 >> 32) + (middle >> 32);
			if (negative && (low | high) != 0) {
				low = 0 - low;
				high = ~high + (low == 0);
			}
			exact = Wide(cast(long) high, low);
			break;
		case Operation.divide, Operation.remainder:
			if (rightBits == 0) return Answer(0, Status.undefined);
			return Answer(operation == Operation.divide && numberType.signed && signedOf(leftBits, numberType.width) == signedOf(1UL << (numberType.width - 1), numberType.width) && signedOf(rightBits, numberType.width) == -1);
		case Operation.shiftLeft:
			if (rightBits >= numberType.width) return Answer(0, Status.undefined);
			// Shifted left, the bits that leave the width, or a changed sign, are the overflow.
			immutable shifted = integerOther(Operation.shiftLeft, numberType, leftBits, rightBits).bits;
			immutable back = integerOther(Operation.shiftRight, numberType, shifted, rightBits).bits;
			return Answer(back != leftBits);
		default: return Answer(0, Status.unsupported);
	}
	// In range when the 128-bit result, read as `t` is read, equals its truncation to `t`'s width, extended back.
	immutable truncated = exact.low & mask;
	immutable back = numberType.signed ? widen(signedOf(truncated, numberType.width)) : Wide(0, truncated);
	return Answer(back.high != exact.high || back.low != exact.low);
}


// --- bit manipulation, widening multiply, carry/borrow, and float math -------

/// Extended bit-manipulation and widening integer operations (`std.integer.*`).
enum BitOp : ubyte {
	leadingZeros, /// Number of leading zero bits (`width` when zero).
	trailingZeros, /// Number of trailing zero bits (`width` when zero).
	countOnes, /// Population count of set bits.
	byteSwap, /// Byte-order reversal (`width` must be a multiple of 8).
	rotateLeft, /// Bitwise rotate left modulo `width`.
	rotateRight, /// Bitwise rotate right modulo `width`.
	multiplyHigh, /// Upper `width` bits of the `2*width`-bit product (respecting `signed`).
}

/// Evaluates an extended integer bit/multiply primitive on `width`-bit integer `numberType`.
///
/// Params:
///   operation = Which bit or widening-multiply operation to evaluate.
///   numberType = Integer type descriptor (`1..64` bits).
///   leftBits = First operand bits.
///   rightBits = Second operand bits (used by rotates and `multiplyHigh`).
///
/// Returns: Result `Answer` (`Status.unsupported` on float or out-of-range width).
/// Examples:
/// ---
/// immutable u32 = Number(32, false, false);
/// assert(evaluateBitOp(BitOp.leadingZeros, u32, 0x0010_0000) == Answer(11));
/// assert(evaluateBitOp(BitOp.countOnes, u32, 0xF00D) == Answer(7));
/// assert(evaluateBitOp(BitOp.byteSwap, u32, 0x1234_5678) == Answer(0x7856_3412));
/// ---
Answer evaluateBitOp(BitOp operation, Number numberType, ulong leftBits, ulong rightBits = 0) {
	if (numberType.float_ || numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	immutable mask = maskOf(numberType.width);
	immutable value = leftBits & mask;
	final switch (operation) {
		case BitOp.leadingZeros:
			if (value == 0) return Answer(numberType.width);
			ulong count = 0;
			for (ulong bit = numberType.width; bit > 0; --bit) {
				if (((value >> (bit - 1)) & 1) != 0) break;
				++count;
			}
			return Answer(count);
		case BitOp.trailingZeros:
			if (value == 0) return Answer(numberType.width);
			ulong count = 0;
			while (count < numberType.width && ((value >> count) & 1) == 0) ++count;
			return Answer(count);
		case BitOp.countOnes:
			ulong total = 0;
			ulong remaining = value;
			while (remaining != 0) {
				remaining &= remaining - 1;
				++total;
			}
			return Answer(total);
		case BitOp.byteSwap:
			if ((numberType.width % 8) != 0) return Answer(0, Status.unsupported);
			immutable bytes = numberType.width / 8;
			ulong swapped = 0;
			foreach (i; 0 .. bytes)
				swapped |= ((value >> (i * 8)) & 0xFF) << ((bytes - 1 - i) * 8);
			return Answer(swapped & mask);
		case BitOp.rotateLeft, BitOp.rotateRight:
			immutable shift = (rightBits & mask) % numberType.width;
			if (shift == 0) return Answer(value);
			immutable rotated = operation == BitOp.rotateLeft
				? ((value << shift) | (value >> (numberType.width - shift)))
				: ((value >> shift) | (value << (numberType.width - shift)));
			return Answer(rotated & mask);
		case BitOp.multiplyHigh:
			return evaluateMultiplyHigh(numberType, value, rightBits & mask);
	}
}

private Answer evaluateMultiplyHigh(Number numberType, ulong leftBits, ulong rightBits) {
	immutable mask = maskOf(numberType.width);
	if (numberType.width < 64) {
		if (!numberType.signed) return Answer(((leftBits * rightBits) >> numberType.width) & mask);
		immutable long product = signedOf(leftBits, numberType.width) * signedOf(rightBits, numberType.width);
		return Answer((cast(ulong) (product >> numberType.width)) & mask);
	}
	immutable ulong aLo = leftBits & 0xFFFF_FFFF, aHi = leftBits >> 32;
	immutable ulong bLo = rightBits & 0xFFFF_FFFF, bHi = rightBits >> 32;
	immutable ulong p0 = aLo * bLo, p1 = aHi * bLo, p2 = aLo * bHi, p3 = aHi * bHi;
	immutable ulong middle = (p0 >> 32) + (p1 & 0xFFFF_FFFF) + (p2 & 0xFFFF_FFFF);
	ulong high = p3 + (p1 >> 32) + (p2 >> 32) + (middle >> 32);
	if (numberType.signed) {
		if (cast(long) leftBits < 0) high -= rightBits;
		if (cast(long) rightBits < 0) high -= leftBits;
	}
	return Answer(high);
}

/// Incoming carry or borrow bit for `evaluateAddWithCarry` and `evaluateSubtractWithBorrow`.
enum CarryFlag : ubyte {
	clear = 0, /// No incoming carry or borrow.
	set = 1, /// Incoming carry or borrow of 1.
}

/// Result of a carry/borrow arithmetic step: low `width` bits plus outgoing flag.
struct CarryAnswer {
	Answer answer; /// Low `width` bits and definedness status.
	bool carry; /// Outgoing unsigned carry or borrow bit.
}

/// Evaluates `a + b + carryIn` at `numberType.width`, returning the low bits and outgoing unsigned carry (`std.integer.add_with_carry`).
///
/// Params:
///   numberType = Integer type descriptor (`1..64` bits).
///   leftBits = First addend bits.
///   rightBits = Second addend bits.
///   carryIn = Incoming carry bit.
///
/// Returns: Low `width` bits and outgoing carry in a `CarryAnswer`.
/// Examples:
/// ---
/// immutable sum = evaluateAddWithCarry(Number(8, false, false), 200, 100, CarryFlag.set);
/// assert(sum.answer == Answer(45));
/// assert(sum.carry);
/// ---
CarryAnswer evaluateAddWithCarry(Number numberType, ulong leftBits, ulong rightBits, CarryFlag carryIn) {
	if (numberType.float_ || numberType.width == 0 || numberType.width > 64)
		return CarryAnswer(Answer(0, Status.unsupported), false);
	immutable mask = maskOf(numberType.width);
	immutable aVal = leftBits & mask;
	immutable bVal = rightBits & mask;
	immutable ulong cVal = carryIn == CarryFlag.set ? 1UL : 0UL;
	if (numberType.width < 64) {
		immutable sum = aVal + bVal + cVal;
		return CarryAnswer(Answer(sum & mask), (sum >> numberType.width) != 0);
	}
	immutable sum1 = aVal + bVal;
	immutable sum2 = sum1 + cVal;
	return CarryAnswer(Answer(sum2), sum1 < aVal || sum2 < sum1);
}

/// Evaluates `a - b - borrowIn` at `numberType.width`, returning the low bits and outgoing unsigned borrow (`std.integer.subtract_with_borrow`).
///
/// Params:
///   numberType = Integer type descriptor (`1..64` bits).
///   leftBits = Minuend bits.
///   rightBits = Subtrahend bits.
///   borrowIn = Incoming borrow bit.
///
/// Returns: Low `width` bits and outgoing borrow in a `CarryAnswer`.
/// Examples:
/// ---
/// immutable diff = evaluateSubtractWithBorrow(Number(8, false, false), 10, 20, CarryFlag.clear);
/// assert(diff.answer == Answer(246));
/// assert(diff.carry);
/// ---
CarryAnswer evaluateSubtractWithBorrow(Number numberType, ulong leftBits, ulong rightBits, CarryFlag borrowIn) {
	if (numberType.float_ || numberType.width == 0 || numberType.width > 64)
		return CarryAnswer(Answer(0, Status.unsupported), false);
	immutable mask = maskOf(numberType.width);
	immutable aVal = leftBits & mask;
	immutable bVal = rightBits & mask;
	immutable ulong cVal = borrowIn == CarryFlag.set ? 1UL : 0UL;
	immutable diff1 = aVal - bVal;
	immutable diff2 = diff1 - cVal;
	return CarryAnswer(Answer(diff2 & mask), aVal < bVal || diff1 < cVal);
}

/// Extended IEEE 754 floating-point operations (`std.float.*`).
enum FloatExtraOp : ubyte {
	abs, /// Clears the sign bit.
	copysign, /// Combines magnitude of `a` with sign of `b`.
	floor, /// Rounds toward negative infinity.
	ceil, /// Rounds toward positive infinity.
	trunc, /// Rounds toward zero.
	round, /// Rounds to nearest integer, ties away from zero.
	fma, /// Single-rounding fused multiply-add `a * b + c`.
}

private ulong ieeeRoundBits(ulong bits, ulong width, ulong expBits, ulong mantBits, FloatExtraOp mode) {
	immutable ulong signMask = 1UL << (width - 1);
	immutable ulong signBit = bits & signMask;
	immutable ulong absBits = bits & ~signMask;
	immutable ulong expMask = (1UL << expBits) - 1;
	immutable long bias = cast(long) ((1UL << (expBits - 1)) - 1);
	immutable ulong rawExp = (absBits >> mantBits) & expMask;
	if (rawExp == expMask) return bits;
	immutable long unbiased = cast(long) rawExp - bias;
	if (unbiased >= cast(long) mantBits) return bits;
	immutable ulong oneBits = (cast(ulong) bias) << mantBits;
	if (unbiased < 0) {
		if (absBits == 0) return signBit;
		if (mode == FloatExtraOp.floor) return signBit != 0 ? (signBit | oneBits) : signBit;
		if (mode == FloatExtraOp.ceil) return signBit == 0 ? oneBits : signBit;
		if (mode == FloatExtraOp.round) return unbiased == -1 ? (signBit | oneBits) : signBit;
		return signBit;
	}
	immutable ulong fracBits = mantBits - cast(ulong) unbiased;
	immutable ulong fracMask = (1UL << fracBits) - 1;
	immutable ulong frac = bits & fracMask;
	immutable ulong truncated = bits & ~fracMask;
	if (mode == FloatExtraOp.trunc) return truncated;
	if (mode == FloatExtraOp.floor) return (signBit != 0 && frac != 0) ? (truncated + (1UL << fracBits)) : truncated;
	if (mode == FloatExtraOp.ceil) return (signBit == 0 && frac != 0) ? (truncated + (1UL << fracBits)) : truncated;
	immutable ulong halfBit = 1UL << (fracBits - 1);
	return (frac & halfBit) != 0 ? (truncated + (1UL << fracBits)) : truncated;
}

private double fmaDoubleExact(double aVal, double bVal, double cVal) {
	if (aVal != aVal || bVal != bVal || cVal != cVal) return aVal * bVal + cVal;
	immutable double prod = aVal * bVal;
	immutable bool infProd = prod == double.infinity || prod == -double.infinity;
	immutable bool infC = cVal == double.infinity || cVal == -double.infinity;
	if (infProd || infC || prod == 0.0 || cVal == 0.0) return prod + cVal;
	// Dekker exact 2-product (`a * b = pHi + pLo`) + Knuth TwoSum (`pHi + c = sHi + sLo`).
	enum double splitFactor = 134_217_729.0; // 2^27 + 1
	immutable double aTemp = splitFactor * aVal;
	immutable double aHi = aTemp - (aTemp - aVal);
	immutable double aLo = aVal - aHi;
	immutable double bTemp = splitFactor * bVal;
	immutable double bHi = bTemp - (bTemp - bVal);
	immutable double bLo = bVal - bHi;
	if (aHi != aHi || bHi != bHi) return prod + cVal;
	immutable double pLo = ((aHi * bHi - prod) + aHi * bLo + aLo * bHi) + aLo * bLo;
	immutable double sHi = prod + cVal;
	immutable double vTerm = sHi - prod;
	immutable double sLo = (prod - (sHi - vTerm)) + (cVal - vTerm);
	return sHi + (pLo + sLo);
}

/// Evaluates an extended IEEE 754 floating-point primitive on `f16`, `bf16`, `f32`, or `f64` (`std.float.*`).
///
/// Params:
///   operation = Which floating-point operation to evaluate.
///   numberType = Float type descriptor (`f16`, `bf16`, `f32`, `f64`).
///   aBits = First operand bits.
///   bBits = Second operand bits (`copysign`, `fma`).
///   cBits = Third operand bits (`fma`).
///
/// Returns: Result `Answer` (`Status.unsupported` on non-float or unsupported float format).
/// Examples:
/// ---
/// immutable f64 = Number(64, false, true);
/// immutable ulong negTwo = 0xC000_0000_0000_0000;
/// assert(evaluateFloatExtra(FloatExtraOp.abs, f64, negTwo) == Answer(0x4000_0000_0000_0000));
/// ---
Answer evaluateFloatExtra(FloatExtraOp operation, Number numberType, ulong aBits, ulong bBits = 0, ulong cBits = 0) {
	if (!numberType.float_ || !isSupportedFloat(numberType) || numberType.extendedFloat)
		return Answer(0, Status.unsupported);
	immutable mask = maskOf(numberType.width);
	immutable ulong signMask = 1UL << (numberType.width - 1);
	aBits &= mask;
	bBits &= mask;
	cBits &= mask;
	if (operation == FloatExtraOp.abs) return Answer(aBits & ~signMask);
	if (operation == FloatExtraOp.copysign) return Answer((aBits & ~signMask) | (bBits & signMask));
	if (operation == FloatExtraOp.fma) {
		immutable double aVal = decodeFloat64(numberType, aBits);
		immutable double bVal = decodeFloat64(numberType, bBits);
		immutable double cVal = decodeFloat64(numberType, cBits);
		immutable double result = fmaDoubleExact(aVal, bVal, cVal);
		return Answer(encodeFloatBits(numberType, result));
	}
	immutable ulong expBits = numberType.width == 64 ? 11 : (numberType.width == 32 ? 8 : (numberType.bfloat ? 8 : 5));
	immutable ulong mantBits = numberType.width - 1 - expBits;
	return Answer(ieeeRoundBits(aBits, numberType.width, expBits, mantBits, operation) & mask);
}


@system unittest { // seeded: integer primitives at every width against an exact model in wide arithmetic
	auto random = fp.algorithms.createRandom(0x0BE2);
	foreach (round; 0 .. 20_000) {
		immutable width = 1 + fp.algorithms.randomBelow(random, 64), signed = fp.algorithms.randomBelow(random, 2) == 1;
		immutable numberType = Number(width, signed, false), mask = maskOf(width);
		immutable leftBits = fp.algorithms.nextRandom(random) & mask, rightBits = fp.algorithms.nextRandom(random) & mask;
		// Narrow types are checked against arithmetic in a long, exact for them.
		if (width <= 31) {
			immutable long leftSigned = signed ? signedOf(leftBits, width) : cast(long) leftBits, rightSigned = signed ? signedOf(rightBits, width) : cast(long) rightBits;
			immutable long low = signed ? -(1L << (width - 1)) : 0, high = signed ? (1L << (width - 1)) - 1 : cast(long) mask;
			assert(evaluate(Operation.add, numberType, leftBits, rightBits).bits == (cast(ulong) (leftSigned + rightSigned) & mask), "evaluate(Operation.add, t, a, b).bits == (cast(ulong) (x + y)...");

			assert(evaluate(Operation.multiply, numberType, leftBits, rightBits).bits == (cast(ulong) (leftSigned * rightSigned) & mask), "evaluate(Operation.multiply, t, a, b).bits == (cast(ulong) (x...");

			assert(wouldOverflow(Operation.add, numberType, leftBits, rightBits).bits == (leftSigned + rightSigned < low || leftSigned + rightSigned > high), "wouldOverflow(Operation.add, t, a, b).bits == (x + y < low ||...");

			assert(wouldOverflow(Operation.subtract, numberType, leftBits, rightBits).bits == (leftSigned - rightSigned < low || leftSigned - rightSigned > high), "wouldOverflow(Operation.subtract, t, a, b).bits == (x - y < l...");

			assert(wouldOverflow(Operation.multiply, numberType, leftBits, rightBits).bits == (leftSigned * rightSigned < low || leftSigned * rightSigned > high), "wouldOverflow(Operation.multiply, t, a, b).bits == (x * y < l...");

			assert(evaluate(Operation.isLess, numberType, leftBits, rightBits).bits == (leftSigned < rightSigned), "evaluate(Operation.isLess, t, a, b).bits == (x < y)");

			if (rightSigned != 0) {
				assert(evaluate(Operation.divide, numberType, leftBits, rightBits).bits == (cast(ulong) (leftSigned / rightSigned) & mask) || (signed && rightSigned == -1), "evaluate(Operation.divide, t, a, b).bits == (cast(ulong) (x /...");

				assert(evaluate(Operation.remainder, numberType, leftBits, rightBits).bits == (cast(ulong) (leftSigned % rightSigned) & mask), "evaluate(Operation.remainder, t, a, b).bits == (cast(ulong) (...");

			}
		}
		assert(evaluate(Operation.subtract, numberType, evaluate(Operation.add, numberType, leftBits, rightBits).bits, rightBits).bits == leftBits, "add and subtract undo each other (N-Wrap)");
		assert(evaluate(Operation.divide, numberType, leftBits, 0).status == Status.undefined, "evaluate(Operation.divide, t, a, 0).status == Status.undefined");
		assert(evaluate(Operation.shiftLeft, numberType, leftBits, width).status == Status.undefined, "evaluate(Operation.shiftLeft, t, a, width).status == Status.u...");

		assert(convert(numberType, Number(64, signed, false), leftBits).bits == (signed ? cast(ulong) signedOf(leftBits, width) : leftBits), "convert(t, Number(64, signed, false), a).bits == (signed ? ca...");

	}
}

@system unittest { // floats: IEEE arithmetic, comparisons with NaN, and conversions that round or are undefined
	immutable f64 = Number(64, false, true), f32 = Number(32, false, true);
	immutable double one = 1, three = 3, nan = double.nan;
	immutable ulong oneBits = *(() @trusted => cast(ulong*) &one)(), threeBits = *(() @trusted => cast(ulong*) &three)(), nanBits = *(() @trusted => cast(ulong*) &nan)();
	immutable third = evaluate(Operation.divide, f64, oneBits, threeBits).bits;
	assert(third == 0x3FD5555555555555, "1 / 3 rounds to nearest");
	assert(evaluate(Operation.isEqual, f64, nanBits, nanBits) == Answer(0), "evaluate(Operation.isEqual, f64, nanBits, nanBits) == Answer(0)");
	assert(evaluate(Operation.isNotEqual, f64, nanBits, nanBits) == Answer(1), "evaluate(Operation.isNotEqual, f64, nanBits, nanBits) == Answ...");

	assert(evaluate(Operation.bitwiseAnd, f64, oneBits, oneBits).status == Status.unsupported, "evaluate(Operation.bitwiseAnd, f64, oneBits, oneBits).status ...");
	assert(evaluate(Operation.add, Number(8, false, true), 0, 0).status == Status.unsupported, "8-bit float is unsupported");
	assert(evaluate(Operation.add, Number(32, false, true, true), 0, 0).status == Status.unsupported, "32-bit bfloat is unsupported");

	// f16 (binary16) and bf16 (bfloat16) arithmetic, comparisons, and conversions.
	immutable f16 = Number(16, false, true, false), bf16 = Number(16, false, true, true);
	immutable ulong f16One = 0x3C00, f16Half = 0x3800, f16OneHalf = 0x3E00;
	immutable ulong bf16One = 0x3F80, bf16Half = 0x3F00, bf16OneHalf = 0x3FC0;
	assert(evaluate(Operation.add, f16, f16One, f16Half) == Answer(f16OneHalf), "f16 1.0 + 0.5 == 1.5");
	assert(evaluate(Operation.multiply, f16, f16OneHalf, 0x4000) == Answer(0x4200), "f16 1.5 * 2.0 == 3.0");
	assert(evaluate(Operation.negate, f16, f16OneHalf, 0) == Answer(0xBE00), "f16 -1.5 flips sign bit");
	assert(evaluate(Operation.isLess, f16, f16Half, f16One) == Answer(1), "f16 0.5 < 1.0");
	assert(evaluate(Operation.add, bf16, bf16One, bf16Half) == Answer(bf16OneHalf), "bf16 1.0 + 0.5 == 1.5");
	assert(evaluate(Operation.multiply, bf16, bf16OneHalf, 0x4000) == Answer(0x4040), "bf16 1.5 * 2.0 == 3.0");
	assert(evaluate(Operation.negate, bf16, bf16OneHalf, 0) == Answer(0xBFC0), "bf16 -1.5 flips sign bit");
	assert(convert(f16, bf16, f16OneHalf) == Answer(bf16OneHalf), "f16 1.5 converts to bf16 1.5");
	assert(convert(bf16, f16, bf16OneHalf) == Answer(f16OneHalf), "bf16 1.5 converts to f16 1.5");
	assert(convert(f16, Number(8, true, false), 0xC200) == Answer(0xFD), "f16 -3.0 converts to i8 -3");
	assert(convert(Number(8, true, false), bf16, 0xFD) == Answer(0xC040), "i8 -3 converts to bf16 -3.0");

	assert(convert(f64, Number(8, false, false), nanBits).status == Status.undefined, "convert(f64, Number(8, false, false), nanBits).status == Stat...");

	assert(convert(f64, Number(8, true, false), threeBits) == Answer(3), "-3 as an f32");
	assert(convert(Number(8, true, false), f32, 0xFD) == Answer(0xC0400000), "-3 as an f32");

	immutable double big = 300;
	assert(convert(f64, Number(8, false, false), *(() @trusted => cast(ulong*) &big)()).status == Status.undefined, "300 does not fit a u8");
	assert(evaluate(Operation.add, Number(0, false, false), 1, 2).status == Status.unsupported, "zero-width integer is unsupported");
	assert(evaluate(Operation.add, Number(65, false, false), 1, 2).status == Status.unsupported, "over-wide integer is unsupported");
	assert(convert(Number(0, false, false), Number(8, false, false), 1).status == Status.unsupported, "converting from zero-width integer is unsupported");
	assert(wouldOverflow(Operation.add, Number(65, false, false), 1, 2).status == Status.unsupported, "overflow check on over-wide integer is unsupported");

	// Extended bit-manipulation, widening multiply, carry/borrow, and IEEE 754 float math.
	immutable u64 = Number(64, false, false), i64 = Number(64, true, false), u16 = Number(16, false, false);
	assert(evaluateBitOp(BitOp.leadingZeros, u64, 0) == Answer(64), "clz(0) == width");
	assert(evaluateBitOp(BitOp.trailingZeros, u64, 0) == Answer(64), "ctz(0) == width");
	assert(evaluateBitOp(BitOp.leadingZeros, u64, 1UL << 63) == Answer(0), "clz(MSB) == 0");
	assert(evaluateBitOp(BitOp.trailingZeros, u64, 1UL << 12) == Answer(12), "ctz(1<<12) == 12");
	assert(evaluateBitOp(BitOp.countOnes, u64, 0xAAAA_5555_FFFF_0000UL) == Answer(32), "popcount");
	assert(evaluateBitOp(BitOp.byteSwap, u16, 0x1234) == Answer(0x3412), "bswap16");
	assert(evaluateBitOp(BitOp.byteSwap, u64, 0x0102_0304_0506_0708UL) == Answer(0x0807_0605_0403_0201UL), "bswap64");
	assert(evaluateBitOp(BitOp.rotateLeft, u16, 0x8001, 1) == Answer(0x0003), "rol16");
	assert(evaluateBitOp(BitOp.rotateRight, u16, 0x8001, 1) == Answer(0xC000), "ror16");
	assert(evaluateBitOp(BitOp.multiplyHigh, u64, ulong.max, ulong.max) == Answer(ulong.max - 1), "unsigned mulhi64");
	assert(evaluateBitOp(BitOp.multiplyHigh, i64, cast(ulong) -2L, 3) == Answer(ulong.max), "signed mulhi64");
	immutable adc = evaluateAddWithCarry(u64, ulong.max, 0, CarryFlag.set);
	assert(adc.answer == Answer(0), "adc64 wraps with carry-in");
	assert(adc.carry, "adc64 sets carry-out");
	immutable sbb = evaluateSubtractWithBorrow(u64, 0, 0, CarryFlag.set);
	assert(sbb.answer == Answer(ulong.max), "sbb64 wraps with borrow-in");
	assert(sbb.carry, "sbb64 sets borrow-out");

	immutable double neg25 = -2.5, pos25 = 2.5, neg3 = -3.0, neg2 = -2.0, pos3 = 3.0, pos2 = 2.0;
	immutable ulong n25b = *(() @trusted => cast(ulong*) &neg25)(), p25b = *(() @trusted => cast(ulong*) &pos25)();
	immutable ulong n3b = *(() @trusted => cast(ulong*) &neg3)(), n2b = *(() @trusted => cast(ulong*) &neg2)();
	immutable ulong p3b = *(() @trusted => cast(ulong*) &pos3)(), p2b = *(() @trusted => cast(ulong*) &pos2)();
	assert(evaluateFloatExtra(FloatExtraOp.abs, f64, n25b) == Answer(p25b), "fabs(-2.5) == 2.5");
	assert(evaluateFloatExtra(FloatExtraOp.copysign, f64, p25b, n25b) == Answer(n25b), "copysign(2.5, -2.5) == -2.5");
	assert(evaluateFloatExtra(FloatExtraOp.floor, f64, n25b) == Answer(n3b), "floor(-2.5) == -3.0");
	assert(evaluateFloatExtra(FloatExtraOp.ceil, f64, n25b) == Answer(n2b), "ceil(-2.5) == -2.0");
	assert(evaluateFloatExtra(FloatExtraOp.trunc, f64, n25b) == Answer(n2b), "trunc(-2.5) == -2.0");
	assert(evaluateFloatExtra(FloatExtraOp.round, f64, n25b) == Answer(n3b), "round(-2.5) == -3.0");
	assert(evaluateFloatExtra(FloatExtraOp.floor, f64, p25b) == Answer(p2b), "floor(2.5) == 2.0");
	assert(evaluateFloatExtra(FloatExtraOp.ceil, f64, p25b) == Answer(p3b), "ceil(2.5) == 3.0");
	assert(evaluateFloatExtra(FloatExtraOp.round, f64, p25b) == Answer(p3b), "round(2.5) == 3.0");
	immutable double bigA = 1.0 + 2.220446049250313e-16, cancelC = -(1.0 + 4.440892098500626e-16); // (1 + 2^-52)^2 - (1 + 2^-51) == 2^-104
	immutable ulong bigAb = *(() @trusted => cast(ulong*) &bigA)(), cancelCb = *(() @trusted => cast(ulong*) &cancelC)();
	immutable fmaAns = evaluateFloatExtra(FloatExtraOp.fma, f64, bigAb, bigAb, cancelCb);
	assert(fmaAns.status == Status.defined, "fma succeeds");
	assert(floatOf!double(fmaAns.bits) == 4.9303806576313238e-32, "fma preserves exact low product bits");
}
