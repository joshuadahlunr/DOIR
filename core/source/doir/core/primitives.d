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
/// Examples:
/// ---
/// assert(maskOf(8) == 0xFF && maskOf(64) == ulong.max);
/// ---
ulong maskOf(ulong width) {
	assert(width >= 1 && width <= 64, "doir.core.primitives: an integer of no width or wider than 64 bits");
	return width == 64 ? ulong.max : (1UL << width) - 1;
}

// `bits` of a `width`-bit integer read as two's complement.
private long signedOf(ulong bits, ulong width) {
	immutable masked = bits & maskOf(width);
	return width < 64 && (masked >> (width - 1)) & 1 ? cast(long) (masked | ~maskOf(width)) : cast(long) masked;
}

// Whether `t`'s operands order `a` before `b`.
private bool less(Number t, ulong a, ulong b) {
	return t.signed ? signedOf(a, t.width) < signedOf(b, t.width) : (a & maskOf(t.width)) < (b & maskOf(t.width));
}

private Answer integerArithmetic(Operation operation, Number t, ulong a, ulong b) {
	immutable mask = maskOf(t.width);
	a &= mask;
	b &= mask;
	final switch (operation) {
		case Operation.add: return Answer((a + b) & mask);
		case Operation.subtract: return Answer((a - b) & mask);
		case Operation.multiply: return Answer((a * b) & mask);
		case Operation.negate: return Answer((0 - a) & mask);
		case Operation.divide, Operation.remainder:
			if (b == 0) return Answer(0, Status.undefined);
			if (!t.signed) return Answer((operation == Operation.divide ? a / b : a % b) & mask);
			immutable x = signedOf(a, t.width), y = signedOf(b, t.width);
			// The one quotient that leaves the range wraps back to the dividend, its remainder 0 (N-Wrap).
			if (y == -1) return Answer(operation == Operation.divide ? (0 - a) & mask : 0);
			return Answer(cast(ulong) (operation == Operation.divide ? x / y : x % y) & mask);
		case Operation.max: return Answer(less(t, a, b) ? b : a);
		case Operation.min: return Answer(less(t, a, b) ? a : b);
		case Operation.isEqual, Operation.isNotEqual, Operation.isLess, Operation.isLessEqual, Operation.isGreater, Operation.isGreaterEqual, Operation.isNegative, Operation.isPositive,
			Operation.bitwiseAnd, Operation.bitwiseOr, Operation.bitwiseXor, Operation.bitwiseNot, Operation.shiftLeft, Operation.shiftRight,
			Operation.logicalAnd, Operation.logicalOr, Operation.logicalNot: assert(false, "doir.core.primitives: no arithmetic");
	}
}

private Answer integerOther(Operation operation, Number t, ulong a, ulong b) {
	immutable mask = maskOf(t.width);
	a &= mask;
	b &= mask;
	switch (operation) {
		case Operation.isEqual: return Answer(a == b);
		case Operation.isNotEqual: return Answer(a != b);
		case Operation.isLess: return Answer(less(t, a, b));
		case Operation.isLessEqual: return Answer(!less(t, b, a));
		case Operation.isGreater: return Answer(less(t, b, a));
		case Operation.isGreaterEqual: return Answer(!less(t, a, b));
		case Operation.isNegative: return Answer(t.signed && signedOf(a, t.width) < 0);
		case Operation.isPositive: return Answer(t.signed ? signedOf(a, t.width) > 0 : a != 0);
		case Operation.bitwiseAnd: return Answer(a & b);
		case Operation.bitwiseOr: return Answer(a | b);
		case Operation.bitwiseXor: return Answer(a ^ b);
		case Operation.bitwiseNot: return Answer(~a & mask);
		case Operation.shiftLeft, Operation.shiftRight:
			if (b >= t.width) return Answer(0, Status.undefined);
			if (operation == Operation.shiftLeft) return Answer((a << b) & mask);
			return Answer(t.signed ? cast(ulong) (signedOf(a, t.width) >> b) & mask : a >> b);
		case Operation.logicalAnd: return Answer((a & b) & 1);
		case Operation.logicalOr: return Answer((a | b) & 1);
		case Operation.logicalNot: return Answer(~a & 1);
		default: assert(false, "doir.core.primitives: not a comparison, bit or logical operation");
	}
}


// --- floats ------------------------------------------------------------------

// The bits of float `v`, which D reads only through a pointer.
private ulong bitsOf(F)(F v) @trusted {
	static if (is(F == float)) return *cast(uint*) &v;
	else return *cast(ulong*) &v;
}

private Answer floatOperation(F)(Operation operation, F x, F y) @trusted {
	immutable nan = x != x || y != y;
	switch (operation) {
		case Operation.add: return Answer(bitsOf(x + y));
		case Operation.subtract: return Answer(bitsOf(x - y));
		case Operation.multiply: return Answer(bitsOf(x * y));
		case Operation.divide: return Answer(bitsOf(x / y));
		case Operation.remainder: return Answer(bitsOf(x % y));
		case Operation.negate: return Answer(bitsOf(-x));
		case Operation.max: return Answer(bitsOf(nan ? F.nan : x > y ? x : y));
		case Operation.min: return Answer(bitsOf(nan ? F.nan : x < y ? x : y));
		case Operation.isEqual: return Answer(x == y);
		case Operation.isNotEqual: return Answer(x != y);
		case Operation.isLess: return Answer(x < y);
		case Operation.isLessEqual: return Answer(x <= y);
		case Operation.isGreater: return Answer(x > y);
		case Operation.isGreaterEqual: return Answer(x >= y);
		case Operation.isNegative: return Answer(x < 0);
		case Operation.isPositive: return Answer(x > 0);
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
/// Examples:
/// ---
/// immutable i8 = Number(8, true, false);
/// assert(evaluate(Operation.isLess, i8, 0xFF, 0) == Answer(1), "0xFF is -1 as an i8");
/// ---
Answer evaluate(Operation operation, Number t, ulong a, ulong b) {
	if (t.float_) {
		if (t.width == 32) return floatOperation!float(operation, floatOf!float(a), floatOf!float(b));
		if (t.width == 64) return floatOperation!double(operation, floatOf!double(a), floatOf!double(b));
		return Answer(0, Status.unsupported);
	}
	final switch (operation) {
		case Operation.add, Operation.subtract, Operation.multiply, Operation.divide, Operation.remainder, Operation.negate, Operation.max, Operation.min:
			return integerArithmetic(operation, t, a, b);
		case Operation.isEqual, Operation.isNotEqual, Operation.isLess, Operation.isLessEqual, Operation.isGreater, Operation.isGreaterEqual, Operation.isNegative, Operation.isPositive,
			Operation.bitwiseAnd, Operation.bitwiseOr, Operation.bitwiseXor, Operation.bitwiseNot, Operation.shiftLeft, Operation.shiftRight,
			Operation.logicalAnd, Operation.logicalOr, Operation.logicalNot:
			return integerOther(operation, t, a, b);
	}
}


// --- conversions -------------------------------------------------------------

/// `v` of type `from` as type `to`: an integer sign- or zero-extended, by `from`'s signedness, or truncated to `to`'s width (`N-Convert`); through a float, rounded to nearest or truncated toward zero (`N-FloatConvert`).
/// Returns `Status.undefined` for a float out of the integer's range or not a number, and `Status.unsupported` for a float of a width other than 32 or 64 bits.
///
/// Examples:
/// ---
/// assert(convert(Number(8, true, false), Number(32, false, false), 0xFF) == Answer(0xFFFF_FFFF), "-1 sign-extends");
/// assert(convert(Number(32, false, false), Number(8, false, false), 0x1234) == Answer(0x34));
/// ---
Answer convert(Number from, Number to, ulong v) {
	if (!from.float_ && !to.float_) return Answer((from.signed ? cast(ulong) signedOf(v, from.width) : v & maskOf(from.width)) & maskOf(to.width));
	if ((from.float_ && from.width != 32 && from.width != 64) || (to.float_ && to.width != 32 && to.width != 64)) return Answer(0, Status.unsupported);
	immutable double value = from.float_ ? (from.width == 32 ? floatOf!float(v) : floatOf!double(v)) : 0;
	if (!to.float_) {
		if (value != value) return Answer(0, Status.undefined);
		// The range of the integer, as doubles: a value at or past either end does not fit.
		immutable double low = to.signed ? -cast(double) (1UL << (to.width - 1)) : -1, high = to.signed ? cast(double) (1UL << (to.width - 1)) : (to.width == 64 ? 18446744073709551616.0 : cast(double) (1UL << to.width));
		immutable bool aboveLow = to.signed ? (to.width < 55 ? value > low - 1 : value >= low) : value > low;
		if (!(aboveLow && value < high)) return Answer(0, Status.undefined);
		return Answer((to.signed ? cast(ulong) cast(long) value : cast(ulong) value) & maskOf(to.width));
	}
	if (!from.float_) {
		if (to.width == 32) {
			float rounded = from.signed ? cast(float) signedOf(v, from.width) : cast(float) (v & maskOf(from.width));
			return Answer(*(() @trusted => cast(uint*) &rounded)());
		}
		double rounded = from.signed ? cast(double) signedOf(v, from.width) : cast(double) (v & maskOf(from.width));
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
/// Examples:
/// ---
/// immutable u8 = Number(8, false, false);
/// assert(wouldOverflow(Operation.add, u8, 200, 100) == Answer(1) && wouldOverflow(Operation.add, u8, 100, 100) == Answer(0));
/// ---
Answer wouldOverflow(Operation operation, Number t, ulong a, ulong b) {
	if (t.float_) return Answer(0, Status.unsupported);
	immutable mask = maskOf(t.width);
	a &= mask;
	b &= mask;
	// The exact result is computed in 128 bits, a high word and a low word.
	static struct Wide { long high; ulong low; }
	static Wide widen(long v) { return Wide(v < 0 ? -1 : 0, cast(ulong) v); }
	immutable x = t.signed ? widen(signedOf(a, t.width)) : Wide(0, a), y = t.signed ? widen(signedOf(b, t.width)) : Wide(0, b);
	Wide exact;
	switch (operation) {
		case Operation.add:
			exact.low = x.low + y.low;
			exact.high = x.high + y.high + (exact.low < x.low);
			break;
		case Operation.subtract:
			exact.low = x.low - y.low;
			exact.high = x.high - y.high - (x.low < y.low);
			break;
		case Operation.negate:
			exact.low = 0 - x.low;
			exact.high = 0 - x.high - (x.low != 0);
			break;
		case Operation.multiply:
			// Operands of 64 bits split into halves, so each partial product fits in a word.
			immutable negative = (x.high < 0) != (y.high < 0);
			immutable u = x.high < 0 ? 0 - x.low : x.low, v = y.high < 0 ? 0 - y.low : y.low;
			immutable ulong l0 = (u & 0xFFFF_FFFF) * (v & 0xFFFF_FFFF), l1 = (u >> 32) * (v & 0xFFFF_FFFF), l2 = (u & 0xFFFF_FFFF) * (v >> 32), l3 = (u >> 32) * (v >> 32);
			immutable middle = (l0 >> 32) + (l1 & 0xFFFF_FFFF) + (l2 & 0xFFFF_FFFF);
			ulong low = (middle << 32) | (l0 & 0xFFFF_FFFF), high = l3 + (l1 >> 32) + (l2 >> 32) + (middle >> 32);
			if (negative && (low | high) != 0) {
				low = 0 - low;
				high = ~high + (low == 0);
			}
			exact = Wide(cast(long) high, low);
			break;
		case Operation.divide, Operation.remainder:
			if (b == 0) return Answer(0, Status.undefined);
			return Answer(operation == Operation.divide && t.signed && signedOf(a, t.width) == signedOf(1UL << (t.width - 1), t.width) && signedOf(b, t.width) == -1);
		case Operation.shiftLeft:
			if (b >= t.width) return Answer(0, Status.undefined);
			// Shifted left, the bits that leave the width, or a changed sign, are the overflow.
			immutable shifted = integerOther(Operation.shiftLeft, t, a, b).bits;
			immutable back = integerOther(Operation.shiftRight, t, shifted, b).bits;
			return Answer(back != a);
		default: return Answer(0, Status.unsupported);
	}
	// In range when the 128-bit result, read as `t` is read, equals its truncation to `t`'s width, extended back.
	immutable truncated = exact.low & mask;
	immutable back = t.signed ? widen(signedOf(truncated, t.width)) : Wide(0, truncated);
	return Answer(back.high != exact.high || back.low != exact.low);
}


unittest { // seeded: integer primitives at every width against an exact model in wide arithmetic
	auto random = fp.algorithms.createRandom(0x0BE2);
	foreach (round; 0 .. 20000) {
		immutable width = 1 + fp.algorithms.randomBelow(random, 64), signed = fp.algorithms.randomBelow(random, 2) == 1;
		immutable t = Number(width, signed, false), mask = maskOf(width);
		immutable a = fp.algorithms.nextRandom(random) & mask, b = fp.algorithms.nextRandom(random) & mask;
		// Narrow types are checked against arithmetic in a long, exact for them.
		if (width <= 31) {
			immutable long x = signed ? signedOf(a, width) : cast(long) a, y = signed ? signedOf(b, width) : cast(long) b;
			immutable long low = signed ? -(1L << (width - 1)) : 0, high = signed ? (1L << (width - 1)) - 1 : cast(long) mask;
			assert(evaluate(Operation.add, t, a, b).bits == (cast(ulong) (x + y) & mask));
			assert(evaluate(Operation.multiply, t, a, b).bits == (cast(ulong) (x * y) & mask));
			assert(wouldOverflow(Operation.add, t, a, b).bits == (x + y < low || x + y > high));
			assert(wouldOverflow(Operation.subtract, t, a, b).bits == (x - y < low || x - y > high));
			assert(wouldOverflow(Operation.multiply, t, a, b).bits == (x * y < low || x * y > high));
			assert(evaluate(Operation.isLess, t, a, b).bits == (x < y));
			if (y != 0) {
				assert(evaluate(Operation.divide, t, a, b).bits == (cast(ulong) (x / y) & mask) || (signed && y == -1));
				assert(evaluate(Operation.remainder, t, a, b).bits == (cast(ulong) (x % y) & mask));
			}
		}
		assert(evaluate(Operation.subtract, t, evaluate(Operation.add, t, a, b).bits, b).bits == a, "add and subtract undo each other (N-Wrap)");
		assert(evaluate(Operation.divide, t, a, 0).status == Status.undefined && evaluate(Operation.shiftLeft, t, a, width).status == Status.undefined);
		assert(convert(t, Number(64, signed, false), a).bits == (signed ? cast(ulong) signedOf(a, width) : a));
	}
}

unittest { // floats: IEEE arithmetic, comparisons with NaN, and conversions that round or are undefined
	immutable f64 = Number(64, false, true), f32 = Number(32, false, true);
	immutable double one = 1, three = 3, nan = double.nan;
	immutable ulong oneBits = *(() @trusted => cast(ulong*) &one)(), threeBits = *(() @trusted => cast(ulong*) &three)(), nanBits = *(() @trusted => cast(ulong*) &nan)();
	immutable third = evaluate(Operation.divide, f64, oneBits, threeBits).bits;
	assert(third == 0x3FD5555555555555, "1 / 3 rounds to nearest");
	assert(evaluate(Operation.isEqual, f64, nanBits, nanBits) == Answer(0) && evaluate(Operation.isNotEqual, f64, nanBits, nanBits) == Answer(1));
	assert(evaluate(Operation.bitwiseAnd, f64, oneBits, oneBits).status == Status.unsupported && evaluate(Operation.add, Number(16, false, true), 0, 0).status == Status.unsupported);
	assert(convert(f64, Number(8, false, false), nanBits).status == Status.undefined);
	assert(convert(f64, Number(8, true, false), threeBits) == Answer(3) && convert(Number(8, true, false), f32, 0xFD) == Answer(0xC0400000), "-3 as an f32");
	immutable double big = 300;
	assert(convert(f64, Number(8, false, false), *(() @trusted => cast(ulong*) &big)()).status == Status.undefined, "300 does not fit a u8");
}
