/// Native numeric primitives for `doir-core` (`C-Interpret`, `N-Wrap`, `N-Float`, `N-Overflow`): unifies `doir.core.primitives` with `squareRoot`, `isInfinite`, `isNotANumber`, `wouldOverflowTruncate`, `minValue`, `maxValue`, `notANumber`, `infinity`, `bitsExcludingSign`, availability queries, and C-ABI runtime helpers shared by folding, `x64`, and `mizu`.
///
/// Examples:
/// ---
/// immutable f64 = Number(64, false, true);
/// immutable four = 0x4010_0000_0000_0000UL;
/// assert(squareRoot(f64, four) == Answer(0x4000_0000_0000_0000UL));
/// assert(isNotANumber(f64, notANumber(f64).bits) == Answer(1));
/// assert(isInfinite(f64, infinity(f64).bits) == Answer(1));
/// ---
module doir.core.std.numbers;

static import core.math;
public import doir.core.primitives : Answer, convert, decodeFloat64, encodeFloatBits, evaluate, isSupportedFloat, maskOf, Number, Operation, Status, wouldOverflow;

version(unittest) static import fp.algorithms;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Whether an integer type is signed or unsigned (avoids bare `bool` flags in public APIs).
enum Signedness : ubyte {
	unsigned, /// Unsigned two's-complement integer `[0, 2^w - 1]`.
	signed, /// Signed two's-complement integer `[-2^(w-1), 2^(w-1) - 1]`.
}


// --- availability ------------------------------------------------------------

/// Reports whether the native host supports an integer type of `width` bits with `signedness` (`T-Optional`).
///
/// Params:
///   width = Requested integer bit width.
///   signedness = Signed or unsigned interpretation.
///
/// Returns: True if `width` is in `1 .. 64` or `128`.
///
/// Examples:
/// ---
/// assert(integerAvailable(8, Signedness.unsigned));
/// assert(integerAvailable(64, Signedness.signed));
/// assert(integerAvailable(128, Signedness.signed));
/// assert(!integerAvailable(0, Signedness.unsigned));
/// assert(!integerAvailable(256, Signedness.signed));
/// ---
bool integerAvailable(ulong width, Signedness signedness) {
	cast(void) signedness;
	return (width >= 1 && width <= 64) || width == 128;
}

/// Reports whether the native host supports an IEEE 754 binary or extended float of `width` bits (`T-Optional`).
///
/// Params:
///   width = Requested float bit width.
///
/// Returns: True for 16-bit, 32-bit, 64-bit IEEE binary floats and 80-bit IEEE extended float (`f80`).
///
/// Examples:
/// ---
/// assert(floatAvailable(16));
/// assert(floatAvailable(32));
/// assert(floatAvailable(64));
/// assert(floatAvailable(80));
/// assert(!floatAvailable(8));
/// ---
bool floatAvailable(ulong width) {
	return width == 16 || width == 32 || width == 64 || width == 80;
}

/// Reports whether the native host supports a brain float (`bf16`) of `width` bits (`T-Optional`).
///
/// Params:
///   width = Requested brain float bit width.
///
/// Returns: True for 16-bit `bf16`.
///
/// Examples:
/// ---
/// assert(bfloatAvailable(16));
/// assert(!bfloatAvailable(32));
/// ---
bool bfloatAvailable(ulong width) {
	return width == 16;
}


// --- floating-point predicates and square root -------------------------------

/// Computes the IEEE 754 square root of `inputBits` at `numberType`'s precision (`f16`, `bf16`, `f32`, or `f64`).
///
/// Params:
///   numberType = Floating-point number descriptor.
///   inputBits = Operand IEEE 754 or `bf16` bit pattern.
///
/// Returns: `Answer` with the square root bits, or `Status.unsupported` for non-floats or unsupported widths.
///
/// Examples:
/// ---
/// immutable f32 = Number(32, false, true);
/// assert(squareRoot(f32, 0x4110_0000UL) == Answer(0x4040_0000UL));
/// assert(squareRoot(Number(32, false, false), 9).status == Status.unsupported);
/// ---
Answer squareRoot(Number numberType, ulong inputBits) @trusted {
	if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
	if (numberType.width == 16) {
		immutable double root = core.math.sqrt(decodeFloat64(numberType, inputBits));
		return Answer(encodeFloatBits(numberType, root));
	}
	if (numberType.width == 32) {
		immutable float value = floatOf32(inputBits);
		immutable float root = core.math.sqrt(value);
		return Answer(bitsOf32(root));
	}
	immutable double value = floatOf64(inputBits);
	immutable double root = core.math.sqrt(value);
	return Answer(bitsOf64(root));
}

/// Reports whether `inputBits` represents positive or negative infinity for float `numberType` (`f16`, `bf16`, `f32`, or `f64`).
///
/// Params:
///   numberType = Floating-point number descriptor.
///   inputBits = Operand bit pattern.
///
/// Returns: `Answer(1)` if infinite, `Answer(0)` otherwise, or `Status.unsupported` for non-floats or unsupported widths.
///
/// Examples:
/// ---
/// immutable f32 = Number(32, false, true);
/// assert(isInfinite(f32, 0x7F80_0000UL) == Answer(1));
/// assert(isInfinite(f32, 0xFF80_0000UL) == Answer(1));
/// assert(isInfinite(f32, 0x7FC0_0000UL) == Answer(0));
/// ---
Answer isInfinite(Number numberType, ulong inputBits) {
	if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
	if (numberType.width == 16) {
		immutable uint infinityBits = numberType.bfloat ? 0x7F80u : 0x7C00u;
		return Answer(((cast(uint) inputBits) & 0x7FFFu) == infinityBits);
	}
	if (numberType.width == 32) return Answer(((cast(uint) inputBits) & 0x7FFF_FFFFu) == 0x7F80_0000u);
	return Answer((inputBits & 0x7FFF_FFFF_FFFF_FFFFUL) == 0x7FF0_0000_0000_0000UL);
}

/// Reports whether `inputBits` represents any NaN (quiet or signaling) for float `numberType` (`f16`, `bf16`, `f32`, or `f64`).
///
/// Params:
///   numberType = Floating-point number descriptor.
///   inputBits = Operand bit pattern.
///
/// Returns: `Answer(1)` if NaN, `Answer(0)` otherwise, or `Status.unsupported` for non-floats or unsupported widths.
///
/// Examples:
/// ---
/// immutable f64 = Number(64, false, true);
/// assert(isNotANumber(f64, 0x7FF8_0000_0000_0000UL) == Answer(1));
/// assert(isNotANumber(f64, 0x7FF0_0000_0000_0000UL) == Answer(0));
/// ---
Answer isNotANumber(Number numberType, ulong inputBits) {
	if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
	if (numberType.width == 16) {
		immutable uint infinityBits = numberType.bfloat ? 0x7F80u : 0x7C00u;
		return Answer(((cast(uint) inputBits) & 0x7FFFu) > infinityBits);
	}
	if (numberType.width == 32) return Answer(((cast(uint) inputBits) & 0x7FFF_FFFFu) > 0x7F80_0000u);
	return Answer((inputBits & 0x7FFF_FFFF_FFFF_FFFFUL) > 0x7FF0_0000_0000_0000UL);
}


// --- truncation overflow and numeric limits ----------------------------------

/// Reports whether converting integer `inputBits` from `from` to `to` loses information (`would_overflow.truncate`, `N-Overflow`).
///
/// Params:
///   from = Source integer type descriptor.
///   to = Destination integer type descriptor.
///   inputBits = Source bit pattern.
///
/// Returns: `Answer(1)` if the exact integer value lies outside `to`'s representable range, `Answer(0)` if it fits, or `Status.unsupported` for floats or unsupported widths.
///
/// Examples:
/// ---
/// immutable i16 = Number(16, true, false);
/// immutable u8 = Number(8, false, false);
/// assert(wouldOverflowTruncate(i16, u8, 255) == Answer(0));
/// assert(wouldOverflowTruncate(i16, u8, 256) == Answer(1));
/// assert(wouldOverflowTruncate(i16, u8, 0xFFFF) == Answer(1));
/// ---
Answer wouldOverflowTruncate(Number from, Number to, ulong inputBits) {
	if (from.float_ || to.float_) return Answer(0, Status.unsupported);
	if (from.width == 0 || from.width > 64 || to.width == 0 || to.width > 64) return Answer(0, Status.unsupported);
	immutable masked = inputBits & maskOf(from.width);
	if (!from.signed) {
		if (!to.signed) return Answer(masked > maskOf(to.width));
		immutable ulong maxTarget = to.width == 1 ? 0UL : (1UL << (to.width - 1)) - 1;
		return Answer(masked > maxTarget);
	}
	immutable long value = signedValue(masked, from.width);
	if (!to.signed) return Answer(value < 0 || cast(ulong) value > maskOf(to.width));
	immutable long minTarget = to.width == 64 ? long.min : -(1L << (to.width - 1));
	immutable long maxTarget = to.width == 64 ? long.max : (1L << (to.width - 1)) - 1;
	return Answer(value < minTarget || value > maxTarget);
}

/// Returns the minimum finite value representable in `numberType` (`meta.numbers.min_value`).
///
/// Params:
///   numberType = Integer or IEEE float descriptor.
///
/// Returns: Bit pattern of the minimum finite value, or `Status.unsupported`.
///
/// Examples:
/// ---
/// assert(minValue(Number(8, false, false)) == Answer(0));
/// assert(minValue(Number(8, true, false)) == Answer(0x80));
/// ---
Answer minValue(Number numberType) {
	if (numberType.float_) {
		if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
		if (numberType.width == 16) return Answer(numberType.bfloat ? 0xFF7FUL : 0xFBFFUL);
		if (numberType.width == 32) return Answer(0xFF7F_FFFFUL);
		return Answer(0xFFEF_FFFF_FFFF_FFFFUL);
	}
	if (numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	if (!numberType.signed) return Answer(0);
	return Answer((1UL << (numberType.width - 1)) & maskOf(numberType.width));
}

/// Returns the maximum finite value representable in `numberType` (`meta.numbers.max_value`).
///
/// Params:
///   numberType = Integer or IEEE float descriptor.
///
/// Returns: Bit pattern of the maximum finite value, or `Status.unsupported`.
///
/// Examples:
/// ---
/// assert(maxValue(Number(8, false, false)) == Answer(0xFF));
/// assert(maxValue(Number(8, true, false)) == Answer(0x7F));
/// ---
Answer maxValue(Number numberType) {
	if (numberType.float_) {
		if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
		if (numberType.width == 16) return Answer(numberType.bfloat ? 0x7F7FUL : 0x7BFFUL);
		if (numberType.width == 32) return Answer(0x7F7F_FFFFUL);
		return Answer(0x7FEF_FFFF_FFFF_FFFFUL);
	}
	if (numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	if (!numberType.signed) return Answer(maskOf(numberType.width));
	return Answer(numberType.width == 1 ? 0UL : (1UL << (numberType.width - 1)) - 1);
}

/// Returns the canonical quiet NaN bit pattern for float `numberType` (`meta.numbers.not_a_number`).
///
/// Params:
///   numberType = Floating-point number descriptor.
///
/// Returns: Canonical quiet NaN bits, or `Status.unsupported` for non-floats or unsupported widths.
///
/// Examples:
/// ---
/// assert(notANumber(Number(32, false, true)) == Answer(0x7FC0_0000UL));
/// assert(notANumber(Number(64, false, true)) == Answer(0x7FF8_0000_0000_0000UL));
/// ---
Answer notANumber(Number numberType) {
	if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
	if (numberType.width == 16) return Answer(numberType.bfloat ? 0x7FC0UL : 0x7E00UL);
	if (numberType.width == 32) return Answer(0x7FC0_0000UL);
	return Answer(0x7FF8_0000_0000_0000UL);
}

/// Returns the positive infinity bit pattern for float `numberType` (`meta.numbers.infinity`).
///
/// Params:
///   numberType = Floating-point number descriptor.
///
/// Returns: Positive infinity bits, or `Status.unsupported` for non-floats or unsupported widths.
///
/// Examples:
/// ---
/// assert(infinity(Number(32, false, true)) == Answer(0x7F80_0000UL));
/// assert(infinity(Number(64, false, true)) == Answer(0x7FF0_0000_0000_0000UL));
/// ---
Answer infinity(Number numberType) {
	if (!isSupportedFloat(numberType)) return Answer(0, Status.unsupported);
	if (numberType.width == 16) return Answer(numberType.bfloat ? 0x7F80UL : 0x7C00UL);
	if (numberType.width == 32) return Answer(0x7F80_0000UL);
	return Answer(0x7FF0_0000_0000_0000UL);
}

/// Returns how many value bits `numberType` has excluding any sign bit (`meta.numbers.bits_excluding_sign`).
///
/// Params:
///   numberType = Integer or IEEE float descriptor.
///
/// Returns: `width` for unsigned integers, `width - 1` for signed integers and floats, or `Status.unsupported`.
///
/// Examples:
/// ---
/// assert(bitsExcludingSign(Number(32, false, false)) == Answer(32));
/// assert(bitsExcludingSign(Number(32, true, false)) == Answer(31));
/// assert(bitsExcludingSign(Number(64, false, true)) == Answer(63));
/// ---
Answer bitsExcludingSign(Number numberType) {
	if (numberType.float_) {
		if (isSupportedFloat(numberType)) return Answer(numberType.width - 1);
		return Answer(0, Status.unsupported);
	}
	if (numberType.width == 0 || numberType.width > 64) return Answer(0, Status.unsupported);
	return Answer(numberType.signed ? numberType.width - 1 : numberType.width);
}


// --- C-ABI runtime helpers for JIT and Mizu ----------------------------------

/// Computes IEEE binary32 remainder (`fmodf` semantics) on raw 32-bit float bit patterns.
///
/// Params:
///   leftBits = Dividend binary32 bit pattern.
///   rightBits = Divisor binary32 bit pattern.
///
/// Returns: Remainder binary32 bit pattern.
///
/// Examples:
/// ---
/// assert(doirCoreFloatRem32(0x40A0_0000u, 0x4000_0000u) == 0x3F80_0000u);
/// ---
extern(C) uint doirCoreFloatRem32(uint leftBits, uint rightBits) @trusted {
	immutable float result = floatOf32(leftBits) % floatOf32(rightBits);
	return bitsOf32(result);
}

/// Computes IEEE binary64 remainder (`fmod` semantics) on raw 64-bit float bit patterns.
///
/// Params:
///   leftBits = Dividend binary64 bit pattern.
///   rightBits = Divisor binary64 bit pattern.
///
/// Returns: Remainder binary64 bit pattern.
///
/// Examples:
/// ---
/// assert(doirCoreFloatRem64(0x4014_0000_0000_0000UL, 0x4000_0000_0000_0000UL) == 0x3FF0_0000_0000_0000UL);
/// ---
extern(C) ulong doirCoreFloatRem64(ulong leftBits, ulong rightBits) @trusted {
	immutable double result = floatOf64(leftBits) % floatOf64(rightBits);
	return bitsOf64(result);
}

/// Computes IEEE binary32 square root on a raw 32-bit float bit pattern.
///
/// Params:
///   inputBits = Operand binary32 bit pattern.
///
/// Returns: Square root binary32 bit pattern.
///
/// Examples:
/// ---
/// assert(doirCoreSqrt32(0x4080_0000u) == 0x4000_0000u);
/// ---
extern(C) uint doirCoreSqrt32(uint inputBits) @trusted {
	immutable float result = core.math.sqrt(floatOf32(inputBits));
	return bitsOf32(result);
}

/// Computes IEEE binary64 square root on a raw 64-bit float bit pattern.
///
/// Params:
///   inputBits = Operand binary64 bit pattern.
///
/// Returns: Square root binary64 bit pattern.
///
/// Examples:
/// ---
/// assert(doirCoreSqrt64(0x4010_0000_0000_0000UL) == 0x4000_0000_0000_0000UL);
/// ---
extern(C) ulong doirCoreSqrt64(ulong inputBits) @trusted {
	immutable double result = core.math.sqrt(floatOf64(inputBits));
	return bitsOf64(result);
}

/// C-ABI entry point for `wouldOverflow`: returns `0` or `1`, or `2` when undefined (`N-Undefined`).
///
/// Params:
///   operationCode = `Operation` enum ordinal.
///   width = Integer bit width (`1 .. 64`).
///   signedFlag = Non-zero for signed integers.
///   leftBits = Left operand bit pattern.
///   rightBits = Right operand bit pattern.
///
/// Returns: `0` (no overflow), `1` (overflow), or `2` (undefined or unsupported).
///
/// Examples:
/// ---
/// assert(doirCoreWouldOverflow(Operation.add, 8, 0, 200, 100) == 1);
/// assert(doirCoreWouldOverflow(Operation.divide, 8, 0, 10, 0) == 2);
/// ---
extern(C) ubyte doirCoreWouldOverflow(ubyte operationCode, ulong width, ubyte signedFlag, ulong leftBits, ulong rightBits) {
	if (operationCode > Operation.max) return 2;
	immutable answer = wouldOverflow(cast(Operation) operationCode, Number(width, signedFlag != 0, false), leftBits, rightBits);
	if (answer.status != Status.defined) return 2;
	return cast(ubyte) (answer.bits & 1);
}

/// C-ABI entry point for `wouldOverflowTruncate`: returns `0` or `1`, or `2` when unsupported.
///
/// Params:
///   fromWidth = Source integer bit width.
///   fromSigned = Non-zero if source integer is signed.
///   toWidth = Destination integer bit width.
///   toSigned = Non-zero if destination integer is signed.
///   inputBits = Source bit pattern.
///
/// Returns: `0` (fits), `1` (overflows), or `2` (unsupported).
///
/// Examples:
/// ---
/// assert(doirCoreWouldOverflowTruncate(16, 0, 8, 0, 300) == 1);
/// assert(doirCoreWouldOverflowTruncate(16, 0, 8, 0, 200) == 0);
/// ---
extern(C) ubyte doirCoreWouldOverflowTruncate(ulong fromWidth, ubyte fromSigned, ulong toWidth, ubyte toSigned, ulong inputBits) {
	immutable answer = wouldOverflowTruncate(Number(fromWidth, fromSigned != 0, false), Number(toWidth, toSigned != 0, false), inputBits);
	if (answer.status != Status.defined) return 2;
	return cast(ubyte) (answer.bits & 1);
}

/// C-ABI entry point for `convert`, writing converted bits to `*output` and returning `Status` ordinal.
///
/// Params:
///   fromWidth = Source bit width.
///   fromFlags = Bit 0 signed, bit 1 float.
///   toWidth = Destination bit width.
///   toFlags = Bit 0 signed, bit 1 float.
///   inputBits = Source bit pattern.
///   output = Receives converted bit pattern when status is `Status.defined`.
///
/// Returns: `Status` ordinal (`0` defined, `1` undefined, `2` unsupported).
///
/// Examples:
/// ---
/// ulong outBits;
/// assert(doirCoreConvert(8, 1, 32, 0, 0xFF, &outBits) == Status.defined);
/// assert(outBits == 0xFFFF_FFFFUL);
/// ---
extern(C) ubyte doirCoreConvert(ulong fromWidth, ubyte fromFlags, ulong toWidth, ubyte toFlags, ulong inputBits, ulong* output) @trusted {
	if (output is null) return Status.unsupported;
	immutable from = Number(fromWidth, (fromFlags & 1) != 0, (fromFlags & 2) != 0, (fromFlags & 4) != 0);
	immutable to = Number(toWidth, (toFlags & 1) != 0, (toFlags & 2) != 0, (toFlags & 4) != 0);
	immutable answer = convert(from, to, inputBits);
	*output = answer.bits;
	return cast(ubyte) answer.status;
}


// --- helpers -----------------------------------------------------------------

private long signedValue(ulong masked, ulong width) {
	immutable isNegative = width < 64 && ((masked >> (width - 1)) & 1) != 0;
	return isNegative ? cast(long) (masked | ~maskOf(width)) : cast(long) masked;
}

// wrapper: reinterprets float bits safely through a pointer
private uint bitsOf32(float value) @trusted {
	return *cast(const(uint)*) &value;
}

// wrapper: reinterprets double bits safely through a pointer
private ulong bitsOf64(double value) @trusted {
	return *cast(const(ulong)*) &value;
}

private float floatOf32(ulong bits) @trusted {
	uint narrow = cast(uint) bits;
	return *cast(const(float)*) &narrow;
}

// wrapper: reinterprets 64-bit pattern as double through a pointer
private double floatOf64(ulong bits) @trusted {
	return *cast(const(double)*) &bits;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	immutable f16 = Number(16, false, true, false);
	immutable bf16 = Number(16, false, true, true);
	immutable f32 = Number(32, false, true);
	immutable f64 = Number(64, false, true);

	assert(integerAvailable(1, Signedness.unsigned), "1-bit unsigned integer is available");
	assert(integerAvailable(64, Signedness.signed), "64-bit signed integer is available");
	assert(!integerAvailable(0, Signedness.unsigned), "0-bit integer is unavailable");
	assert(!integerAvailable(65, Signedness.signed), "65-bit integer is unavailable");
	assert(floatAvailable(16), "16-bit binary16 float is available");
	assert(floatAvailable(32), "32-bit float is available");
	assert(floatAvailable(64), "64-bit float is available");
	assert(!floatAvailable(8), "8-bit float is unavailable");
	assert(bfloatAvailable(16), "16-bit bfloat is available");
	assert(!bfloatAvailable(32), "32-bit bfloat is unavailable");

	// Square root, NaN, infinity, and remainder checks on f16, bf16, f32, and f64.
	assert(squareRoot(f16, 0x4880UL) == Answer(0x4200UL), "f16 sqrt(9.0) == 3.0");
	assert(squareRoot(bf16, 0x4110UL) == Answer(0x4040UL), "bf16 sqrt(9.0) == 3.0");
	assert(squareRoot(f32, 0x4110_0000UL) == Answer(0x4040_0000UL), "sqrt(9.0f) == 3.0f");
	assert(squareRoot(f64, 0x4022_0000_0000_0000UL) == Answer(0x4008_0000_0000_0000UL), "sqrt(9.0) == 3.0");
	assert(isNotANumber(f32, squareRoot(f32, 0xBF80_0000UL).bits) == Answer(1), "sqrt(-1.0f) is NaN");
	assert(isNotANumber(f64, squareRoot(f64, 0xBFF0_0000_0000_0000UL).bits) == Answer(1), "sqrt(-1.0) is NaN");
	assert(squareRoot(f32, 0x7F80_0000UL) == Answer(0x7F80_0000UL), "sqrt(+inf f32) == +inf");
	assert(squareRoot(f64, 0x8000_0000_0000_0000UL) == Answer(0x8000_0000_0000_0000UL), "sqrt(-0.0) == -0.0");
	assert(squareRoot(Number(32, false, false), 4).status == Status.unsupported, "integer squareRoot is unsupported");
	assert(squareRoot(Number(8, false, true), 0).status == Status.unsupported, "8-bit float squareRoot is unsupported");

	assert(isInfinite(f16, infinity(f16).bits) == Answer(1), "+inf f16 is infinite");
	assert(isInfinite(bf16, infinity(bf16).bits) == Answer(1), "+inf bf16 is infinite");
	assert(isNotANumber(f16, notANumber(f16).bits) == Answer(1), "canonical f16 NaN is NaN");
	assert(isNotANumber(bf16, notANumber(bf16).bits) == Answer(1), "canonical bf16 NaN is NaN");
	assert(minValue(f16) == Answer(0xFBFFUL), "f16 min_value is -65504");
	assert(maxValue(f16) == Answer(0x7BFFUL), "f16 max_value is 65504");
	assert(minValue(bf16) == Answer(0xFF7FUL), "bf16 min_value is -max");
	assert(maxValue(bf16) == Answer(0x7F7FUL), "bf16 max_value is max");
	assert(bitsExcludingSign(f16) == Answer(15), "f16 has 15 bits excluding sign");
	assert(bitsExcludingSign(bf16) == Answer(15), "bf16 has 15 bits excluding sign");

	assert(isInfinite(f32, infinity(f32).bits) == Answer(1), "+inf f32 is infinite");
	assert(isInfinite(f32, infinity(f32).bits | 0x8000_0000UL) == Answer(1), "-inf f32 is infinite");
	assert(isInfinite(f32, notANumber(f32).bits) == Answer(0), "NaN f32 is not infinite");
	assert(isInfinite(f64, infinity(f64).bits) == Answer(1), "+inf f64 is infinite");
	assert(isInfinite(f64, notANumber(f64).bits) == Answer(0), "NaN f64 is not infinite");
	assert(isNotANumber(f32, notANumber(f32).bits) == Answer(1), "canonical f32 NaN is NaN");
	assert(isNotANumber(f32, 0x7F80_0001UL) == Answer(1), "signaling f32 NaN is NaN");
	assert(isNotANumber(f64, notANumber(f64).bits) == Answer(1), "canonical f64 NaN is NaN");
	assert(isNotANumber(f64, 0xFFF0_0000_0000_0001UL) == Answer(1), "negative signaling f64 NaN is NaN");
	assert(isNotANumber(Number(64, false, false), 0).status == Status.unsupported, "integer isNotANumber is unsupported");

	// Limits and bits_excluding_sign.
	assert(minValue(Number(1, true, false)) == Answer(1), "i1 min_value is -1 (bit 1)");
	assert(maxValue(Number(1, true, false)) == Answer(0), "i1 max_value is 0");
	assert(minValue(Number(64, true, false)) == Answer(0x8000_0000_0000_0000UL), "i64 min_value matches long.min");
	assert(maxValue(Number(64, true, false)) == Answer(0x7FFF_FFFF_FFFF_FFFFUL), "i64 max_value matches long.max");
	assert(minValue(f32) == Answer(0xFF7F_FFFFUL), "f32 min_value is -float.max");
	assert(maxValue(f32) == Answer(0x7F7F_FFFFUL), "f32 max_value is float.max");
	assert(minValue(f64) == Answer(0xFFEF_FFFF_FFFF_FFFFUL), "f64 min_value is -double.max");
	assert(maxValue(f64) == Answer(0x7FEF_FFFF_FFFF_FFFFUL), "f64 max_value is double.max");
	assert(bitsExcludingSign(Number(1, false, false)) == Answer(1), "u1 has 1 value bit");
	assert(bitsExcludingSign(Number(1, true, false)) == Answer(0), "i1 has 0 bits excluding sign");
	assert(bitsExcludingSign(f32) == Answer(31), "f32 has 31 bits excluding sign");
	assert(bitsExcludingSign(f64) == Answer(63), "f64 has 63 bits excluding sign");

	// Seeded truncation overflow checks against exact wide-integer range checks.
	auto random = fp.algorithms.createRandom(0x510F);
	foreach (round; 0 .. 4_000) {
		immutable fromWidth = 1 + fp.algorithms.randomBelow(random, 31);
		immutable toWidth = 1 + fp.algorithms.randomBelow(random, 31);
		immutable fromSigned = fp.algorithms.randomBelow(random, 2) == 1;
		immutable toSigned = fp.algorithms.randomBelow(random, 2) == 1;
		immutable from = Number(fromWidth, fromSigned, false);
		immutable to = Number(toWidth, toSigned, false);
		immutable bits = fp.algorithms.nextRandom(random) & maskOf(fromWidth);
		immutable long exact = fromSigned ? signedValue(bits, fromWidth) : cast(long) bits;
		immutable long low = toSigned ? -(1L << (toWidth - 1)) : 0;
		immutable long high = toSigned ? (1L << (toWidth - 1)) - 1 : cast(long) maskOf(toWidth);
		immutable expected = exact < low || exact > high;
		assert(wouldOverflowTruncate(from, to, bits) == Answer(expected), "wouldOverflowTruncate matches exact integer range");
	}

	// C-ABI entry points match direct calls.
	assert(doirCoreFloatRem32(0x40A0_0000u, 0x4000_0000u) == 0x3F80_0000u, "f32 remainder 5.0 % 2.0 == 1.0");
	assert(doirCoreFloatRem64(0x4014_0000_0000_0000UL, 0x4000_0000_0000_0000UL) == 0x3FF0_0000_0000_0000UL, "f64 remainder 5.0 % 2.0 == 1.0");
	assert(doirCoreSqrt32(0x4180_0000u) == 0x4080_0000u, "f32 sqrt(16.0) == 4.0");
	assert(doirCoreSqrt64(0x4030_0000_0000_0000UL) == 0x4010_0000_0000_0000UL, "f64 sqrt(16.0) == 4.0");
	assert(doirCoreWouldOverflow(Operation.multiply, 8, 0, 20, 20) == 1, "u8 20*20 overflows");
	assert(doirCoreWouldOverflowTruncate(16, 1, 8, 1, 0xFF80) == 0, "i16(-128) fits in i8");
	assert(doirCoreWouldOverflowTruncate(16, 1, 8, 1, 0xFF7F) == 1, "i16(-129) overflows i8");
	ulong converted = 0;
	assert(doirCoreConvert(8, 1, 16, 1, 0xFE, &converted) == Status.defined, "i8 -> i16 conversion succeeds");
	assert(converted == 0xFFFE, "i8(-2) sign-extends to i16(-2)");
}
