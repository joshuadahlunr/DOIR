/// The comptime bodies of the machine primitives (`C-Interpret`): arithmetic, comparisons, bitwise and logical operations, conversions and overflow tests, with the semantics of §13 at the target's widths (`H-Target`), whatever the host's.
/// Integers wrap at their width (`N-Wrap`), read as two's complement when `Signed`; a division or remainder by zero and a shift by at least the width are undefined (`N-Undefined`), which a comptime evaluation reports (`C-Interpret`).
/// Floats are IEEE 754 binary32 and binary64, rounding to nearest, ties to even (`N-Float`); conversions extend, truncate or round (`N-Convert`, `N-FloatConvert`), and an overflow test says whether the exact result leaves the type's range (`N-Overflow`).
/// Values cross as their bits in a `ulong`, low bits first.
///
/// Examples:
/// ---
/// immutable u8 = Number(8, false, false);
/// assert(evaluate(Operation.add, u8, 250, 10) == Answer(4));
/// assert(evaluate(Operation.divide, u8, 1, 0).status == Status.undefined);
/// ---
module doir.core.primitives;

version(unittest) static import fp.algorithms;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// What a primitive's operands are: an integer of `width` bits, `signed` or not, or a float of `width` bits.
struct Number {
	ulong width; /// Bits, 1 to 64.
	bool signed; /// Read as two's complement.
	bool float_; /// An IEEE 754 binary float, of 32 or 64 bits.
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


/// `operation` on `a` and `b`, of type `t` (`C-Interpret`); a unary one ignores `b`.
/// Returns `Status.undefined` where the spec leaves it undefined (`N-Undefined`), and `Status.unsupported` for a float of a width other than 32 or 64 bits, or a bit or logical operation on a float.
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
		if (numberType.width == 32) return floatOperation!float(operation, floatOf!float(leftBits), floatOf!float(rightBits));
		if (numberType.width == 64) return floatOperation!double(operation, floatOf!double(leftBits), floatOf!double(rightBits));
		return Answer(0, Status.unsupported);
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
/// Returns `Status.undefined` for a float out of the integer's range or not a number, and `Status.unsupported` for a float of a width other than 32 or 64 bits.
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
	if ((from.float_ && from.width != 32 && from.width != 64) || (to.float_ && to.width != 32 && to.width != 64)) return Answer(0, Status.unsupported);
	immutable double value = from.float_ ? (from.width == 32 ? floatOf!float(inputBits) : floatOf!double(inputBits)) : 0;
	if (!to.float_) {
		if (value != value) return Answer(0, Status.undefined);
		// The range of the integer, as doubles: a value at or past either end does not fit.
		immutable double low = to.signed ? -cast(double) (1UL << (to.width - 1)) : -1, high = to.signed ? cast(double) (1UL << (to.width - 1)) : (to.width == 64 ? 18_446_744_073_709_551_616.0 : cast(double) (1UL << to.width));
		immutable bool aboveLow = to.signed ? (to.width < 55 ? value > low - 1 : value >= low) : value > low;
		if (!(aboveLow && value < high)) return Answer(0, Status.undefined);
		return Answer((to.signed ? cast(ulong) cast(long) value : cast(ulong) value) & maskOf(to.width));
	}
	if (!from.float_) {
		if (to.width == 32) {
			float rounded = from.signed ? cast(float) signedOf(inputBits, from.width) : cast(float) (inputBits & maskOf(from.width));
			return Answer(*(() @trusted => cast(uint*) &rounded)());
		}
		double rounded = from.signed ? cast(double) signedOf(inputBits, from.width) : cast(double) (inputBits & maskOf(from.width));
		return Answer(*(() @trusted => cast(ulong*) &rounded)());
	}
	if (to.width == 32) {
		float narrowed = cast(float) value;
		return Answer(*(() @trusted => cast(uint*) &narrowed)());
	}
	double widened = value;
	return Answer(*(() @trusted => cast(ulong*) &widened)());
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
	assert(evaluate(Operation.add, Number(16, false, true), 0, 0).status == Status.unsupported, "evaluate(Operation.add, Number(16, false, true), 0, 0).status...");

	assert(convert(f64, Number(8, false, false), nanBits).status == Status.undefined, "convert(f64, Number(8, false, false), nanBits).status == Stat...");

	assert(convert(f64, Number(8, true, false), threeBits) == Answer(3), "-3 as an f32");
	assert(convert(Number(8, true, false), f32, 0xFD) == Answer(0xC0400000), "-3 as an f32");

	immutable double big = 300;
	assert(convert(f64, Number(8, false, false), *(() @trusted => cast(ulong*) &big)()).status == Status.undefined, "300 does not fit a u8");
	assert(evaluate(Operation.add, Number(0, false, false), 1, 2).status == Status.unsupported, "zero-width integer is unsupported");
	assert(evaluate(Operation.add, Number(65, false, false), 1, 2).status == Status.unsupported, "over-wide integer is unsupported");
	assert(convert(Number(0, false, false), Number(8, false, false), 1).status == Status.unsupported, "converting from zero-width integer is unsupported");
	assert(wouldOverflow(Operation.add, Number(65, false, false), 1, 2).status == Status.unsupported, "overflow check on over-wide integer is unsupported");
}
