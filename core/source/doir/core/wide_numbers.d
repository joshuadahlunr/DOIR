/// Exact, target-independent 128-bit integer (`u128`/`i128`) and IEEE-754 80-bit extended floating-point (`f80`) arithmetic (`T-Optional`, `N-Wrap`, `N-Float`, `H-Det`).
/// Shared by comptime folding, host hooks, and the baked-in Mizu JIT so every host produces bit-identical results without relying on native 80-bit or 128-bit hardware.
///
/// Examples:
/// ---
/// immutable left = U128(ulong.max, 0);
/// immutable right = U128(1, 0);
/// immutable sum = addU128(left, right);
/// assert(sum == U128(0, 1));
/// immutable half = f64ToF80(0x3FE0_0000_0000_0000UL);
/// assert(f80ToF64(f80Add(half, half)) == 0x3FF0_0000_0000_0000UL);
/// ---
module doir.core.wide_numbers;

static import doir.core.primitives;
static import doir.core.strings;
static import fp.string.numbers;
static import mizu.instructions.bf16;
static import mizu.instructions.f16;

@nogc nothrow:

/// Integer signedness selector for wide 128-bit operations.
enum Signedness : ubyte {
	unsigned, /// Interpret 128-bit values as unsigned (`u128`).
	signed, /// Interpret 128-bit values as two's-complement signed (`i128`).
}

private static immutable ubyte[16] zeroBytes = 0;


/// Reads a 16-byte little-endian wide payload from interned `strings` at `stringIdBits`.
///
/// Params:
///   strings = Interned string table.
///   stringIdBits = Encoded `StringId.value` stored in `Comptime.bits`.
///   outBytes = Receives the 16 raw little-endian bytes.
///
/// Returns: True when `stringIdBits` names a 16-byte interned payload.
///
/// Examples:
/// ---
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// ulong idBits;
/// idBits = 0;
/// immutable raw = u128ToBytes(U128(99, 7));
/// assert(internWideBytes(strings, raw, idBits));
/// ubyte[16] decoded;
/// assert(readWideBytes(strings, idBits, decoded));
/// assert(u128FromBytes(decoded) == U128(99, 7));
/// ---
bool readWideBytes(ref const doir.core.strings.Strings strings, ulong stringIdBits, ref ubyte[16] outBytes) {
	const raw = cast(const(ubyte)[]) doir.core.strings.text(strings, doir.core.strings.StringId(cast(uint) stringIdBits));
	if (raw.length != 16) return false;
	foreach (i; 0 .. 16) outBytes[i] = raw[i];
	return true;
}

/// Interns a 16-byte little-endian wide payload into `strings`, returning its `StringId.value` in `outStringIdBits`.
///
/// Params:
///   strings = Interned string table.
///   bytes = 16-byte little-endian payload to intern.
///   outStringIdBits = Receives the interned `StringId.value`.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// ulong idBits;
/// idBits = 0;
/// assert(internWideBytes(strings, u128ToBytes(U128(1, 2)), idBits));
/// ---
bool internWideBytes(ref doir.core.strings.Strings strings, const(ubyte)[16] bytes, ref ulong outStringIdBits) {
	immutable id = doir.core.strings.intern(strings, cast(const(char)[]) bytes[]);
	if (id == doir.core.strings.refused) return false;
	outStringIdBits = id.value;
	return true;
}

// --- 128-bit integers --------------------------------------------------------

/// Unsigned or two's-complement 128-bit integer stored as two 64-bit limbs.
struct U128 {
	ulong low = 0; /// Low 64 bits (bits 0..63).
	ulong high = 0; /// High 64 bits (bits 64..127).
}

/// Answer for a wide 128-bit or 80-bit operation.
struct WideAnswer {
	ubyte[16] bytes = 0; /// Little-endian 16-byte result payload when returning a wide value.
	ulong scalar = 0; /// Scalar result (`u1` comparison/overflow or `<= 64`-bit conversion).
	doir.core.primitives.Status status = doir.core.primitives.Status.defined; /// Outcome status.
}

// wrapper: constructs a scalar `WideAnswer` with zeroed wide payload
private WideAnswer scalarAnswer(ulong value, doir.core.primitives.Status status = doir.core.primitives.Status.defined) {
	return WideAnswer(zeroBytes, value, status);
}

/// Decodes a little-endian 16-byte buffer into a `U128`.
///
/// Params:
///   raw = Input 16-byte little-endian representation.
///
/// Returns: Decoded `U128` value.
///
/// Examples:
/// ---
/// ubyte[16] data = 0;
/// data[0] = 0x2A;
/// data[8] = 0x01;
/// assert(u128FromBytes(data) == U128(0x2A, 1));
/// ---
U128 u128FromBytes(const(ubyte)[16] raw) {
	ulong low = 0, high = 0;
	foreach (i; 0 .. 8) {
		low |= cast(ulong) raw[i] << (i * 8);
		high |= cast(ulong) raw[i + 8] << (i * 8);
	}
	return U128(low, high);
}

/// Encodes `value` into a little-endian 16-byte buffer.
///
/// Params:
///   value = Input 128-bit integer.
///
/// Returns: Little-endian 16-byte array.
///
/// Examples:
/// ---
/// immutable raw = u128ToBytes(U128(0x12, 0x34));
/// assert(raw[0] == 0x12);
/// assert(raw[8] == 0x34);
/// ---
ubyte[16] u128ToBytes(U128 value) {
	ubyte[16] raw = 0;
	foreach (i; 0 .. 8) {
		raw[i] = cast(ubyte) ((value.low >> (i * 8)) & 0xFF);
		raw[i + 8] = cast(ubyte) ((value.high >> (i * 8)) & 0xFF);
	}
	return raw;
}

/// Returns `left + right` modulo `2^128`.
///
/// Params:
///   left = Left 128-bit addend.
///   right = Right 128-bit addend.
///
/// Returns: Wrapped 128-bit sum.
///
/// Examples:
/// ---
/// assert(addU128(U128(ulong.max, 0), U128(5, 0)) == U128(4, 1));
/// ---
U128 addU128(U128 left, U128 right) {
	immutable low = left.low + right.low;
	immutable carry = low < left.low ? 1UL : 0UL;
	return U128(low, left.high + right.high + carry);
}

/// Returns `left - right` modulo `2^128`.
///
/// Params:
///   left = 128-bit minuend.
///   right = 128-bit subtrahend.
///
/// Returns: Wrapped 128-bit difference.
///
/// Examples:
/// ---
/// assert(subU128(U128(0, 1), U128(1, 0)) == U128(ulong.max, 0));
/// ---
U128 subU128(U128 left, U128 right) {
	immutable borrow = left.low < right.low ? 1UL : 0UL;
	return U128(left.low - right.low, left.high - right.high - borrow);
}

/// Returns two's-complement negation `-value` modulo `2^128`.
///
/// Params:
///   value = Input 128-bit integer.
///
/// Returns: Wrapped 128-bit negation.
///
/// Examples:
/// ---
/// assert(negU128(U128(1, 0)) == U128(ulong.max, ulong.max));
/// ---
U128 negU128(U128 value) {
	immutable low = 0UL - value.low;
	immutable borrow = value.low != 0 ? 1UL : 0UL;
	return U128(low, 0UL - value.high - borrow);
}

/// Multiplies two 64-bit unsigned integers producing the exact 128-bit product.
///
/// Params:
///   left = First 64-bit factor.
///   right = Second 64-bit factor.
///
/// Returns: Exact 128-bit unsigned product.
///
/// Examples:
/// ---
/// assert(mul64x64(ulong.max, 2) == U128(ulong.max - 1, 1));
/// ---
U128 mul64x64(ulong left, ulong right) {
	immutable ulong leftLo = left & 0xFFFF_FFFFUL;
	immutable ulong leftHi = left >> 32;
	immutable ulong rightLo = right & 0xFFFF_FFFFUL;
	immutable ulong rightHi = right >> 32;
	immutable ulong p0 = leftLo * rightLo;
	immutable ulong p1 = leftHi * rightLo;
	immutable ulong p2 = leftLo * rightHi;
	immutable ulong p3 = leftHi * rightHi;
	immutable ulong middle = (p0 >> 32) + (p1 & 0xFFFF_FFFFUL) + (p2 & 0xFFFF_FFFFUL);
	immutable ulong low = (middle << 32) | (p0 & 0xFFFF_FFFFUL);
	immutable ulong high = p3 + (p1 >> 32) + (p2 >> 32) + (middle >> 32);
	return U128(low, high);
}

/// Returns `left * right` modulo `2^128`.
///
/// Params:
///   left = Left 128-bit factor.
///   right = Right 128-bit factor.
///
/// Returns: Low 128 bits of the exact product.
///
/// Examples:
/// ---
/// assert(mulU128(U128(1, 1), U128(3, 0)) == U128(3, 3));
/// ---
U128 mulU128(U128 left, U128 right) {
	immutable base = mul64x64(left.low, right.low);
	immutable cross = left.low * right.high + left.high * right.low;
	return U128(base.low, base.high + cross);
}

// Multiplies two unsigned 128-bit integers producing exact 256-bit result `(lowOut, highOut)`.
private void mulU128Full(U128 left, U128 right, ref U128 lowOut, ref U128 highOut) {
	immutable p00 = mul64x64(left.low, right.low);
	immutable p01 = mul64x64(left.low, right.high);
	immutable p10 = mul64x64(left.high, right.low);
	immutable p11 = mul64x64(left.high, right.high);
	ulong carryMid = 0;
	immutable ulong midLow = p00.high + p01.low;
	if (midLow < p00.high) ++carryMid;
	immutable ulong midLow2 = midLow + p10.low;
	if (midLow2 < midLow) ++carryMid;
	lowOut = U128(p00.low, midLow2);
	U128 upper = addU128(U128(p01.high, 0), U128(p10.high, 0));
	upper = addU128(upper, U128(carryMid, 0));
	highOut = addU128(p11, upper);
}

/// Shifts `value` left by `shift` bits (`0 <= shift < 128`).
///
/// Params:
///   value = Input 128-bit integer.
///   shift = Bit count in `0 .. 127`.
///
/// Returns: Shifted 128-bit value.
///
/// Examples:
/// ---
/// assert(shlU128(U128(1, 0), 64) == U128(0, 1));
/// ---
U128 shlU128(U128 value, uint shift) {
	if (shift == 0) return value;
	if (shift >= 128) return U128(0, 0);
	if (shift >= 64) return U128(0, value.low << (shift - 64));
	return U128(value.low << shift, (value.high << shift) | (value.low >> (64 - shift)));
}

/// Logical right shift of `value` by `shift` bits (`0 <= shift < 128`).
///
/// Params:
///   value = Input 128-bit integer.
///   shift = Bit count in `0 .. 127`.
///
/// Returns: Logically right-shifted 128-bit value.
///
/// Examples:
/// ---
/// assert(shrLogicalU128(U128(0, 1), 64) == U128(1, 0));
/// ---
U128 shrLogicalU128(U128 value, uint shift) {
	if (shift == 0) return value;
	if (shift >= 128) return U128(0, 0);
	if (shift >= 64) return U128(value.high >> (shift - 64), 0);
	return U128((value.low >> shift) | (value.high << (64 - shift)), value.high >> shift);
}

/// Arithmetic right shift of two's-complement `value` by `shift` bits (`0 <= shift < 128`).
///
/// Params:
///   value = Input signed 128-bit integer.
///   shift = Bit count in `0 .. 127`.
///
/// Returns: Arithmetically right-shifted 128-bit value.
///
/// Examples:
/// ---
/// assert(shrArithmeticU128(U128(0, 1UL << 63), 64) == U128(1UL << 63, ulong.max));
/// assert(shrArithmeticU128(U128(0, 1UL << 63), 127) == U128(ulong.max, ulong.max));
/// ---
U128 shrArithmeticU128(U128 value, uint shift) {
	if (shift == 0) return value;
	immutable ulong signFill = (value.high & (1UL << 63)) != 0 ? ulong.max : 0UL;
	if (shift >= 128) return U128(signFill, signFill);
	if (shift >= 64) {
		immutable uint sub = shift - 64;
		immutable ulong shifted = sub == 0 ? value.high : cast(ulong) (cast(long) value.high >> sub);
		return U128(shifted, signFill);
	}
	immutable ulong low = (value.low >> shift) | (value.high << (64 - shift));
	immutable ulong high = cast(ulong) (cast(long) value.high >> shift);
	return U128(low, high);
}

/// Compares unsigned `left` and `right`, returning `-1`, `0`, or `1`.
///
/// Params:
///   left = Left unsigned 128-bit operand.
///   right = Right unsigned 128-bit operand.
///
/// Returns: `-1` if `left < right`, `0` if equal, `1` if `left > right`.
///
/// Examples:
/// ---
/// assert(cmpUnsigned128(U128(0, 1), U128(ulong.max, 0)) == 1);
/// ---
int cmpUnsigned128(U128 left, U128 right) {
	if (left.high != right.high) return left.high < right.high ? -1 : 1;
	if (left.low != right.low) return left.low < right.low ? -1 : 1;
	return 0;
}

/// Compares signed two's-complement `left` and `right`, returning `-1`, `0`, or `1`.
///
/// Params:
///   left = Left signed 128-bit operand.
///   right = Right signed 128-bit operand.
///
/// Returns: `-1` if `left < right`, `0` if equal, `1` if `left > right`.
///
/// Examples:
/// ---
/// assert(cmpSigned128(U128(ulong.max, ulong.max), U128(0, 0)) == -1);
/// ---
int cmpSigned128(U128 left, U128 right) {
	immutable long leftHi = cast(long) left.high;
	immutable long rightHi = cast(long) right.high;
	if (leftHi != rightHi) return leftHi < rightHi ? -1 : 1;
	if (left.low != right.low) return left.low < right.low ? -1 : 1;
	return 0;
}

// Counts leading zeros in a 64-bit value.
private uint clz64(ulong value) {
	if (value == 0) return 64;
	uint count = 0;
	if ((value & 0xFFFF_FFFF_0000_0000UL) == 0) { count += 32; value <<= 32; }
	if ((value & 0xFFFF_0000_0000_0000UL) == 0) { count += 16; value <<= 16; }
	if ((value & 0xFF00_0000_0000_0000UL) == 0) { count += 8; value <<= 8; }
	if ((value & 0xF000_0000_0000_0000UL) == 0) { count += 4; value <<= 4; }
	if ((value & 0xC000_0000_0000_0000UL) == 0) { count += 2; value <<= 2; }
	if ((value & 0x8000_0000_0000_0000UL) == 0) { count += 1; }
	return count;
}

private uint clz128(U128 value) {
	return value.high != 0 ? clz64(value.high) : 64 + clz64(value.low);
}

/// Computes unsigned 128-bit quotient and remainder of `dividend / divisor`.
///
/// Params:
///   dividend = 128-bit unsigned dividend.
///   divisor = Non-zero 128-bit unsigned divisor.
///   quotient = Receives the quotient.
///   remainder = Receives the remainder.
///
/// Returns: False when `divisor` is zero, true otherwise.
///
/// Examples:
/// ---
/// U128 quot, rem;
/// assert(divRemUnsigned128(U128(0, 1), U128(10, 0), quot, rem));
/// assert(addU128(mulU128(quot, U128(10, 0)), rem) == U128(0, 1));
/// ---
bool divRemUnsigned128(U128 dividend, U128 divisor, ref U128 quotient, ref U128 remainder) {
	if (divisor.low == 0 && divisor.high == 0) return false;
	if (cmpUnsigned128(dividend, divisor) < 0) {
		quotient = U128(0, 0);
		remainder = dividend;
		return true;
	}
	if (divisor.high == 0 && dividend.high == 0) {
		quotient = U128(dividend.low / divisor.low, 0);
		remainder = U128(dividend.low % divisor.low, 0);
		return true;
	}
	immutable uint shift = clz128(divisor) - clz128(dividend);
	U128 shiftedDiv = shlU128(divisor, shift);
	U128 bit = shlU128(U128(1, 0), shift);
	U128 quot = U128(0, 0);
	U128 rem = dividend;
	foreach (step; 0 .. shift + 1) {
		if (cmpUnsigned128(rem, shiftedDiv) >= 0) {
			rem = subU128(rem, shiftedDiv);
			quot = U128(quot.low | bit.low, quot.high | bit.high);
		}
		shiftedDiv = shrLogicalU128(shiftedDiv, 1);
		bit = shrLogicalU128(bit, 1);
	}
	quotient = quot;
	remainder = rem;
	return true;
}

/// Evaluates an integer primitive operation on 128-bit operands (`u128`/`i128`).
///
/// Params:
///   operation = Primitive operation to perform.
///   signedness = Signedness (`Signedness.signed` for `i128`, `Signedness.unsigned` for `u128`).
///   left = Left 128-bit operand.
///   right = Right 128-bit operand (ignored for unary operations).
///
/// Returns: `WideAnswer` holding the 16-byte result or `u1` scalar comparison.
///
/// Examples:
/// ---
/// immutable ans = evaluateInt128(doir.core.primitives.Operation.add, Signedness.unsigned, U128(ulong.max, 0), U128(1, 0));
/// assert(u128FromBytes(ans.bytes) == U128(0, 1));
/// ---
WideAnswer evaluateInt128(doir.core.primitives.Operation operation, Signedness signedness, U128 left, U128 right) {
	alias Op = doir.core.primitives.Operation;
	alias St = doir.core.primitives.Status;
	immutable bool signed = signedness == Signedness.signed;
	if (operation >= Op.isEqual && operation <= Op.isPositive)
		return evaluateInt128Compare(operation, signed, left, right);
	switch (operation) {
		case Op.add: return WideAnswer(u128ToBytes(addU128(left, right)), 0, St.defined);
		case Op.subtract: return WideAnswer(u128ToBytes(subU128(left, right)), 0, St.defined);
		case Op.multiply: return WideAnswer(u128ToBytes(mulU128(left, right)), 0, St.defined);
		case Op.negate: return WideAnswer(u128ToBytes(negU128(left)), 0, St.defined);
		case Op.divide, Op.remainder: return evaluateInt128DivRem(operation, signed, left, right);
		case Op.max: {
			immutable cmp = signed ? cmpSigned128(left, right) : cmpUnsigned128(left, right);
			return WideAnswer(u128ToBytes(cmp < 0 ? right : left), 0, St.defined);
		}
		case Op.min: {
			immutable cmp = signed ? cmpSigned128(left, right) : cmpUnsigned128(left, right);
			return WideAnswer(u128ToBytes(cmp < 0 ? left : right), 0, St.defined);
		}
		case Op.bitwiseAnd: return WideAnswer(u128ToBytes(U128(left.low & right.low, left.high & right.high)), 0, St.defined);
		case Op.bitwiseOr: return WideAnswer(u128ToBytes(U128(left.low | right.low, left.high | right.high)), 0, St.defined);
		case Op.bitwiseXor: return WideAnswer(u128ToBytes(U128(left.low ^ right.low, left.high ^ right.high)), 0, St.defined);
		case Op.bitwiseNot: return WideAnswer(u128ToBytes(U128(~left.low, ~left.high)), 0, St.defined);
		case Op.shiftLeft, Op.shiftRight: {
			if (right.high != 0 || right.low >= 128) return scalarAnswer(0, St.undefined);
			immutable uint amount = cast(uint) right.low;
			immutable U128 shifted = operation == Op.shiftLeft
				? shlU128(left, amount)
				: (signed ? shrArithmeticU128(left, amount) : shrLogicalU128(left, amount));
			return WideAnswer(u128ToBytes(shifted), 0, St.defined);
		}
		default: return scalarAnswer(0, St.unsupported);
	}
}

private WideAnswer evaluateInt128Compare(doir.core.primitives.Operation operation, bool signed, U128 left, U128 right) {
	alias Op = doir.core.primitives.Operation;
	immutable cmp = signed ? cmpSigned128(left, right) : cmpUnsigned128(left, right);
	switch (operation) {
		case Op.isEqual: return scalarAnswer(cmp == 0 ? 1UL : 0UL);
		case Op.isNotEqual: return scalarAnswer(cmp != 0 ? 1UL : 0UL);
		case Op.isLess: return scalarAnswer(cmp < 0 ? 1UL : 0UL);
		case Op.isLessEqual: return scalarAnswer(cmp <= 0 ? 1UL : 0UL);
		case Op.isGreater: return scalarAnswer(cmp > 0 ? 1UL : 0UL);
		case Op.isGreaterEqual: return scalarAnswer(cmp >= 0 ? 1UL : 0UL);
		case Op.isNegative: {
			immutable bool neg = signed && (left.high & (1UL << 63)) != 0;
			return scalarAnswer(neg ? 1UL : 0UL);
		}
		case Op.isPositive: {
			immutable bool positive = signed ? (cmpSigned128(left, U128(0, 0)) > 0) : (left.low != 0 || left.high != 0);
			return scalarAnswer(positive ? 1UL : 0UL);
		}
		default: return scalarAnswer(0, doir.core.primitives.Status.unsupported);
	}
}

private WideAnswer evaluateInt128DivRem(doir.core.primitives.Operation operation, bool signed, U128 left, U128 right) {
	alias St = doir.core.primitives.Status;
	if (right.low == 0 && right.high == 0) return scalarAnswer(0, St.undefined);
	if (!signed) {
		U128 quot, rem;
		cast(void) divRemUnsigned128(left, right, quot, rem);
		return WideAnswer(u128ToBytes(operation == doir.core.primitives.Operation.divide ? quot : rem), 0, St.defined);
	}
	if (right.low == ulong.max && right.high == ulong.max)
		return WideAnswer(u128ToBytes(operation == doir.core.primitives.Operation.divide ? negU128(left) : U128(0, 0)), 0, St.defined);
	immutable bool leftNeg = (left.high & (1UL << 63)) != 0;
	immutable bool rightNeg = (right.high & (1UL << 63)) != 0;
	immutable U128 absLeft = leftNeg ? negU128(left) : left;
	immutable U128 absRight = rightNeg ? negU128(right) : right;
	U128 quot, rem;
	cast(void) divRemUnsigned128(absLeft, absRight, quot, rem);
	immutable U128 signedQ = (leftNeg != rightNeg) ? negU128(quot) : quot;
	immutable U128 signedR = leftNeg ? negU128(rem) : rem;
	return WideAnswer(u128ToBytes(operation == doir.core.primitives.Operation.divide ? signedQ : signedR), 0, St.defined);
}

/// Checks whether a 128-bit integer arithmetic or shift operation overflows (`N-Overflow`).
///
/// Params:
///   operation = Arithmetic or shift operation.
///   signedness = Signedness (`Signedness.signed` for `i128`, `Signedness.unsigned` for `u128`).
///   left = Left 128-bit operand.
///   right = Right 128-bit operand.
///
/// Returns: `Answer(1)` on overflow, `Answer(0)` otherwise, or `Status.undefined`.
///
/// Examples:
/// ---
/// assert(wouldOverflowInt128(doir.core.primitives.Operation.add, Signedness.unsigned, U128(ulong.max, ulong.max), U128(1, 0)).bits == 1);
/// ---
doir.core.primitives.Answer wouldOverflowInt128(doir.core.primitives.Operation operation, Signedness signedness, U128 left, U128 right) {
	alias Op = doir.core.primitives.Operation;
	alias Ans = doir.core.primitives.Answer;
	alias St = doir.core.primitives.Status;
	immutable bool signed = signedness == Signedness.signed;
	switch (operation) {
		case Op.add: {
			immutable sum = addU128(left, right);
			if (!signed) return Ans(cmpUnsigned128(sum, left) < 0 ? 1UL : 0UL);
			immutable bool sameSign = ((left.high ^ right.high) & (1UL << 63)) == 0;
			immutable bool flipped = ((sum.high ^ left.high) & (1UL << 63)) != 0;
			return Ans((sameSign && flipped) ? 1UL : 0UL);
		}
		case Op.subtract: {
			if (!signed) return Ans(cmpUnsigned128(left, right) < 0 ? 1UL : 0UL);
			immutable diff = subU128(left, right);
			immutable bool diffSign = ((left.high ^ right.high) & (1UL << 63)) != 0;
			immutable bool flipped = ((diff.high ^ left.high) & (1UL << 63)) != 0;
			return Ans((diffSign && flipped) ? 1UL : 0UL);
		}
		case Op.negate: {
			if (!signed) return Ans((left.low != 0 || left.high != 0) ? 1UL : 0UL);
			return Ans((left.low == 0 && left.high == (1UL << 63)) ? 1UL : 0UL);
		}
		case Op.multiply: return Ans(mul128Overflows(signed, left, right) ? 1UL : 0UL);
		case Op.divide, Op.remainder: {
			if (right.low == 0 && right.high == 0) return Ans(0, St.undefined);
			immutable bool isMinNeg1 = signed && left.low == 0 && left.high == (1UL << 63) && right.low == ulong.max && right.high == ulong.max;
			return Ans((operation == Op.divide && isMinNeg1) ? 1UL : 0UL);
		}
		case Op.shiftLeft: {
			if (right.high != 0 || right.low >= 128) return Ans(0, St.undefined);
			immutable uint amount = cast(uint) right.low;
			immutable U128 shifted = shlU128(left, amount);
			immutable U128 back = signed ? shrArithmeticU128(shifted, amount) : shrLogicalU128(shifted, amount);
			return Ans((back != left) ? 1UL : 0UL);
		}
		default: return Ans(0, St.unsupported);
	}
}

private bool mul128Overflows(bool signed, U128 left, U128 right) {
	if (!signed) {
		U128 lowOut, highOut;
		mulU128Full(left, right, lowOut, highOut);
		return highOut.low != 0 || highOut.high != 0;
	}
	immutable bool leftNeg = (left.high & (1UL << 63)) != 0;
	immutable bool rightNeg = (right.high & (1UL << 63)) != 0;
	immutable U128 absLeft = leftNeg ? negU128(left) : left;
	immutable U128 absRight = rightNeg ? negU128(right) : right;
	U128 lowOut, highOut;
	mulU128Full(absLeft, absRight, lowOut, highOut);
	if (highOut.low != 0 || highOut.high != 0) return true;
	immutable bool neg = leftNeg != rightNeg;
	if (neg) return cmpUnsigned128(lowOut, U128(0, 1UL << 63)) > 0;
	return (lowOut.high & (1UL << 63)) != 0;
}

/// Checks whether truncating a 128-bit integer to `toWidth` (`1..128`) overflows (`N-Overflow`).
///
/// Params:
///   value = Source 128-bit integer.
///   fromSigned = Source signedness.
///   toWidth = Destination bit width (`1..128`).
///   toSigned = Destination signedness.
///
/// Returns: True when `value` lies outside the destination type's range.
///
/// Examples:
/// ---
/// assert(!wouldOverflowTruncate128(U128(255, 0), Signedness.unsigned, 8, Signedness.unsigned));
/// assert(wouldOverflowTruncate128(U128(256, 0), Signedness.unsigned, 8, Signedness.unsigned));
/// ---
bool wouldOverflowTruncate128(U128 value, Signedness fromSigned, ulong toWidth, Signedness toSigned) {
	if (toWidth == 0 || toWidth > 128) return true;
	if (toWidth == 128) {
		if (fromSigned == toSigned) return false;
		return (value.high & (1UL << 63)) != 0;
	}
	immutable ulong mask = doir.core.primitives.maskOf(toWidth);
	immutable ulong truncated = value.low & mask;
	immutable U128 back = widenScalarTo128(truncated, toWidth, toSigned);
	if (back != value) return true;
	if (fromSigned != toSigned && ((value.high & (1UL << 63)) != 0 || (back.high & (1UL << 63)) != 0))
		return true;
	return false;
}

/// Widens a `<= 64`-bit scalar integer to 128 bits using `fromSigned` extension.
///
/// Params:
///   bits = Source bit pattern.
///   fromWidth = Source bit width (`1..64`).
///   fromSigned = Source signedness (`Signedness.signed` sign-extends; `Signedness.unsigned` zero-extends).
///
/// Returns: Extended 128-bit integer.
///
/// Examples:
/// ---
/// assert(widenScalarTo128(0xFF, 8, Signedness.signed) == U128(ulong.max, ulong.max));
/// ---
U128 widenScalarTo128(ulong bits, ulong fromWidth, Signedness fromSigned) {
	immutable ulong mask = doir.core.primitives.maskOf(fromWidth);
	immutable ulong masked = bits & mask;
	if (fromSigned != Signedness.signed) return U128(masked, 0);
	immutable bool negative = ((masked >> (fromWidth - 1)) & 1) != 0;
	if (!negative) return U128(masked, 0);
	immutable ulong extLow = fromWidth == 64 ? masked : (masked | ~mask);
	return U128(extLow, ulong.max);
}

/// Parses an integer literal up to 128 bits (`0x`, `0b`, `0o`, or decimal, ignoring `_` digit separators), allowing optional leading `-`.
///
/// Params:
///   text = Integer literal spelling.
///   outValue = Receives the 128-bit magnitude.
///   negative = Set true when a leading `-` was present and magnitude is non-zero.
///   overflow = Set true when the value exceeds 128 bits (or `2^127` magnitude for negative literals).
///
/// Examples:
/// ---
/// U128 parsed;
/// bool neg, ovf;
/// parseInteger128("0x10000000000000000", parsed, neg, ovf);
/// assert(!neg);
/// assert(!ovf);
/// assert(parsed == U128(0, 1));
/// ---
void parseInteger128(const(char)[] text, ref U128 outValue, ref bool negative, ref bool overflow) {
	immutable bool hasMinus = text.length > 0 && text[0] == '-';
	size_t index = hasMinus ? 1 : 0;
	uint base = 10;
	if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'x') { base = 16; index += 2; }
	else if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'b') { base = 2; index += 2; }
	else if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'o') { base = 8; index += 2; }
	U128 acc = U128(0, 0);
	overflow = false;
	immutable U128 base128 = U128(base, 0);
	for (; index < text.length; ++index) {
		if (text[index] == '_') continue;
		immutable uint digit = fp.string.numbers.hexDigitValue(text[index]);
		U128 lowOut, highOut;
		mulU128Full(acc, base128, lowOut, highOut);
		if (highOut.low != 0 || highOut.high != 0) overflow = true;
		immutable U128 next = addU128(lowOut, U128(digit, 0));
		if (cmpUnsigned128(next, lowOut) < 0) overflow = true;
		acc = next;
	}
	negative = hasMinus && (acc.low != 0 || acc.high != 0);
	if (negative && cmpUnsigned128(acc, U128(0, 1UL << 63)) > 0) overflow = true;
	outValue = acc;
}


// --- 80-bit IEEE-754 extended float (`f80`) ----------------------------------

/// IEEE-754 80-bit double-extended floating-point value (x87 `long double` format).
struct F80 {
	ulong sig = 0; /// 64-bit significand with explicit integer bit at bit 63.
	ushort se = 0; /// Bit 15: sign; bits 0..14: 15-bit biased exponent (bias 16383).
}

/// Canonical quiet NaN in x87 80-bit extended format.
enum F80 canonicalF80NaN = F80(0xC000_0000_0000_0000UL, 0x7FFF);

/// Positive infinity in x87 80-bit extended format.
enum F80 positiveF80Inf = F80(0x8000_0000_0000_0000UL, 0x7FFF);

/// Decodes a 16-byte little-endian storage slot into an `F80` (ignoring upper 6 padding bytes).
///
/// Params:
///   raw = 16-byte little-endian buffer.
///
/// Returns: Decoded `F80` value.
///
/// Examples:
/// ---
/// immutable raw = f80ToBytes(positiveF80Inf);
/// assert(f80FromBytes(raw) == positiveF80Inf);
/// ---
F80 f80FromBytes(const(ubyte)[16] raw) {
	ulong sig = 0;
	foreach (i; 0 .. 8) sig |= cast(ulong) raw[i] << (i * 8);
	immutable ushort se = cast(ushort) (raw[8] | (cast(ushort) raw[9] << 8));
	return F80(sig, se);
}

/// Encodes an `F80` into its 16-byte little-endian storage slot (6 zero padding bytes).
///
/// Params:
///   value = Input `F80` value.
///
/// Returns: 16-byte little-endian buffer.
///
/// Examples:
/// ---
/// immutable raw = f80ToBytes(F80(0, 0x8000));
/// assert(raw[9] == 0x80);
/// assert(raw[15] == 0);
/// ---
ubyte[16] f80ToBytes(F80 value) {
	ubyte[16] raw = 0;
	foreach (i; 0 .. 8) raw[i] = cast(ubyte) ((value.sig >> (i * 8)) & 0xFF);
	raw[8] = cast(ubyte) (value.se & 0xFF);
	raw[9] = cast(ubyte) ((value.se >> 8) & 0xFF);
	return raw;
}

/// Returns whether `value` is NaN (including x87 pseudo-NaN / unnormal with max exponent).
///
/// Params:
///   value = Input `F80` value.
///
/// Returns: True when `value` is NaN.
///
/// Examples:
/// ---
/// assert(f80IsNaN(canonicalF80NaN));
/// assert(!f80IsNaN(positiveF80Inf));
/// ---
bool f80IsNaN(F80 value) {
	immutable uint exp = value.se & 0x7FFF;
	if (exp != 0x7FFF) return false;
	return (value.sig & 0x7FFF_FFFF_FFFF_FFFFUL) != 0 || (value.sig & 0x8000_0000_0000_0000UL) == 0;
}

/// Returns whether `value` is positive or negative infinity.
///
/// Params:
///   value = Input `F80` value.
///
/// Returns: True when `value` is `±Inf`.
///
/// Examples:
/// ---
/// assert(f80IsInf(positiveF80Inf));
/// assert(!f80IsInf(canonicalF80NaN));
/// ---
bool f80IsInf(F80 value) {
	return (value.se & 0x7FFF) == 0x7FFF && value.sig == 0x8000_0000_0000_0000UL;
}

/// Returns whether `value` is `+0.0` or `-0.0`.
///
/// Params:
///   value = Input `F80` value.
///
/// Returns: True when `value` is signed zero.
///
/// Examples:
/// ---
/// assert(f80IsZero(F80(0, 0)));
/// assert(f80IsZero(F80(0, 0x8000)));
/// ---
bool f80IsZero(F80 value) {
	return (value.se & 0x7FFF) == 0 && value.sig == 0;
}

private bool f80Sign(F80 value) {
	return (value.se & 0x8000) != 0;
}

private F80 f80MakeInf(bool sign) {
	return F80(0x8000_0000_0000_0000UL, cast(ushort) ((sign ? 0x8000 : 0) | 0x7FFF));
}

private F80 f80MakeZero(bool sign) {
	return F80(0, sign ? 0x8000 : 0);
}

private struct UnpackedF80 {
	bool sign;
	int exp; /// Unbiased exponent (`value = (-1)^sign * (sig / 2^63) * 2^exp`).
	ulong sig; /// Normalized 64-bit significand (bit 63 = 1).
}

private UnpackedF80 unpackF80(F80 value) {
	immutable bool sign = f80Sign(value);
	immutable int rawExp = value.se & 0x7FFF;
	ulong sig = value.sig;
	int exp = rawExp == 0 ? -16_382 : rawExp - 16_383;
	immutable uint lead = clz64(sig);
	sig <<= lead;
	exp -= cast(int) lead;
	return UnpackedF80(sign, exp, sig);
}

// Shifts `(sigHi, sigLo)` right by `shift` bits preserving sticky bit in `sigLo` bit 0.
private void shiftRightJam128(ulong sigHi, ulong sigLo, uint shift, ref ulong outHi, ref ulong outLo) {
	if (shift == 0) {
		outHi = sigHi;
		outLo = sigLo;
		return;
	}
	if (shift < 64) {
		immutable ulong lost = sigLo << (64 - shift);
		outHi = sigHi >> shift;
		outLo = (sigHi << (64 - shift)) | (sigLo >> shift) | (lost != 0 ? 1UL : 0UL);
		return;
	}
	if (shift < 128) {
		immutable uint sub = shift - 64;
		immutable ulong lost = sigLo | (sub == 0 ? 0UL : (sigHi << (64 - sub)));
		outHi = 0;
		outLo = (sigHi >> sub) | (lost != 0 ? 1UL : 0UL);
		return;
	}
	outHi = 0;
	outLo = (sigHi | sigLo) != 0 ? 1UL : 0UL;
}

// Rounds and packs normalized `(sign, exp, sigHi, sigLo)` using round-to-nearest-ties-to-even.
private F80 roundPackF80(bool sign, int exp, ulong sigHi, ulong sigLo) {
	if (sigHi == 0 && sigLo == 0) return f80MakeZero(sign);
	while ((sigHi & (1UL << 63)) == 0) {
		sigHi = (sigHi << 1) | (sigLo >> 63);
		sigLo <<= 1;
		--exp;
	}
	if (exp < -16_382) {
		immutable uint shift = cast(uint) (-16_382 - exp);
		ulong subHi;
		ulong subLo;
		subHi = 0;
		subLo = 0;
		shiftRightJam128(sigHi, sigLo, shift, subHi, subLo);
		immutable bool roundUp = subLo > (1UL << 63) || (subLo == (1UL << 63) && (subHi & 1UL) != 0);
		if (roundUp) {
			++subHi;
			if ((subHi & (1UL << 63)) != 0)
				return F80(subHi, cast(ushort) ((sign ? 0x8000 : 0) | 1));
		}
		return F80(subHi, sign ? 0x8000 : 0);
	}
	immutable bool roundUp = sigLo > (1UL << 63) || (sigLo == (1UL << 63) && (sigHi & 1UL) != 0);
	if (roundUp) {
		++sigHi;
		if (sigHi == 0) {
			sigHi = 1UL << 63;
			++exp;
		}
	}
	if (exp > 16_383) return f80MakeInf(sign);
	return F80(sigHi, cast(ushort) ((sign ? 0x8000 : 0) | (exp + 16_383)));
}

/// Negates an `F80` by flipping its sign bit.
///
/// Params:
///   value = Input `F80`.
///
/// Returns: Negated `F80`.
///
/// Examples:
/// ---
/// assert(f80Neg(F80(0, 0)) == F80(0, 0x8000));
/// ---
F80 f80Neg(F80 value) {
	return F80(value.sig, cast(ushort) (value.se ^ 0x8000));
}

// Adds two finite non-zero `F80` operands with identical sign.
private F80 f80AddSameSign(UnpackedF80 left, UnpackedF80 right) {
	if (left.exp < right.exp) {
		immutable saved = left;
		left = right;
		right = saved;
	}
	immutable uint diff = cast(uint) (left.exp - right.exp);
	ulong alignedHi;
	ulong alignedLo;
	alignedHi = 0;
	alignedLo = 0;
	shiftRightJam128(right.sig, 0, diff, alignedHi, alignedLo);
	immutable ulong sumHi = left.sig + alignedHi;
	if (sumHi < left.sig) {
		ulong normHi;
		ulong normLo;
		normHi = 0;
		normLo = 0;
		shiftRightJam128(sumHi, alignedLo, 1, normHi, normLo);
		normHi |= 1UL << 63;
		return roundPackF80(left.sign, left.exp + 1, normHi, normLo);
	}
	return roundPackF80(left.sign, left.exp, sumHi, alignedLo);
}

// Subtracts two finite non-zero `F80` operands with opposite signs.
private F80 f80AddOppositeSign(UnpackedF80 left, UnpackedF80 right) {
	immutable bool swap = left.exp < right.exp || (left.exp == right.exp && left.sig < right.sig);
	if (swap) {
		immutable saved = left;
		left = right;
		right = saved;
	}
	if (left.exp == right.exp && left.sig == right.sig) return f80MakeZero(false);
	immutable uint diff = cast(uint) (left.exp - right.exp);
	ulong alignedHi;
	ulong alignedLo;
	alignedHi = 0;
	alignedLo = 0;
	shiftRightJam128(right.sig, 0, diff, alignedHi, alignedLo);
	immutable ulong borrow = alignedLo != 0 ? 1UL : 0UL;
	immutable ulong diffLo = 0UL - alignedLo;
	immutable ulong diffHi = left.sig - alignedHi - borrow;
	return roundPackF80(left.sign, left.exp, diffHi, diffLo);
}

/// Computes IEEE-754 `left + right` in 80-bit extended precision.
///
/// Params:
///   left = Left `F80` addend.
///   right = Right `F80` addend.
///
/// Returns: Rounded `F80` sum.
///
/// Examples:
/// ---
/// immutable one = f64ToF80(0x3FF0_0000_0000_0000UL);
/// assert(f80ToF64(f80Add(one, one)) == 0x4000_0000_0000_0000UL);
/// ---
F80 f80Add(F80 left, F80 right) {
	if (f80IsNaN(left) || f80IsNaN(right)) return canonicalF80NaN;
	if (f80IsInf(left)) {
		if (f80IsInf(right) && f80Sign(left) != f80Sign(right)) return canonicalF80NaN;
		return left;
	}
	if (f80IsInf(right)) return right;
	if (f80IsZero(left)) {
		if (f80IsZero(right)) return f80MakeZero(f80Sign(left) && f80Sign(right));
		return right;
	}
	if (f80IsZero(right)) return left;
	immutable uLeft = unpackF80(left);
	immutable uRight = unpackF80(right);
	return uLeft.sign == uRight.sign ? f80AddSameSign(uLeft, uRight) : f80AddOppositeSign(uLeft, uRight);
}

// wrapper: public subtraction entry point complementing `f80Add`
/// Computes IEEE-754 `left - right` in 80-bit extended precision.
///
/// Params:
///   left = Left `F80` minuend.
///   right = Right `F80` subtrahend.
///
/// Returns: Rounded `F80` difference.
///
/// Examples:
/// ---
/// immutable two = f64ToF80(0x4000_0000_0000_0000UL);
/// assert(f80IsZero(f80Sub(two, two)));
/// ---
F80 f80Sub(F80 left, F80 right) {
	return f80Add(left, f80Neg(right));
}

/// Computes IEEE-754 `left * right` in 80-bit extended precision.
///
/// Params:
///   left = Left `F80` factor.
///   right = Right `F80` factor.
///
/// Returns: Rounded `F80` product.
///
/// Examples:
/// ---
/// immutable three = f64ToF80(0x4008_0000_0000_0000UL);
/// assert(f80ToF64(f80Mul(three, three)) == 0x4022_0000_0000_0000UL);
/// ---
F80 f80Mul(F80 left, F80 right) {
	if (f80IsNaN(left) || f80IsNaN(right)) return canonicalF80NaN;
	immutable bool sign = f80Sign(left) != f80Sign(right);
	if (f80IsInf(left) || f80IsInf(right)) {
		if (f80IsZero(left) || f80IsZero(right)) return canonicalF80NaN;
		return f80MakeInf(sign);
	}
	if (f80IsZero(left) || f80IsZero(right)) return f80MakeZero(sign);
	immutable uLeft = unpackF80(left);
	immutable uRight = unpackF80(right);
	immutable prod = mul64x64(uLeft.sig, uRight.sig);
	immutable int exp = uLeft.exp + uRight.exp;
	if ((prod.high & (1UL << 63)) != 0)
		return roundPackF80(sign, exp + 1, prod.high, prod.low);
	immutable ulong sigHi = (prod.high << 1) | (prod.low >> 63);
	immutable ulong sigLo = prod.low << 1;
	return roundPackF80(sign, exp, sigHi, sigLo);
}

/// Computes IEEE-754 `left / right` in 80-bit extended precision.
///
/// Params:
///   left = `F80` dividend.
///   right = `F80` divisor.
///
/// Returns: Rounded `F80` quotient.
///
/// Examples:
/// ---
/// immutable one = f64ToF80(0x3FF0_0000_0000_0000UL);
/// immutable two = f64ToF80(0x4000_0000_0000_0000UL);
/// assert(f80ToF64(f80Div(one, two)) == 0x3FE0_0000_0000_0000UL);
/// ---
F80 f80Div(F80 left, F80 right) {
	if (f80IsNaN(left) || f80IsNaN(right)) return canonicalF80NaN;
	immutable bool sign = f80Sign(left) != f80Sign(right);
	if (f80IsInf(left)) return f80IsInf(right) ? canonicalF80NaN : f80MakeInf(sign);
	if (f80IsInf(right)) return f80MakeZero(sign);
	if (f80IsZero(right)) return f80IsZero(left) ? canonicalF80NaN : f80MakeInf(sign);
	if (f80IsZero(left)) return f80MakeZero(sign);
	immutable uLeft = unpackF80(left);
	immutable uRight = unpackF80(right);
	int exp = uLeft.exp - uRight.exp;
	ulong rem = uLeft.sig;
	bool remHigh = false;
	if (rem < uRight.sig) {
		remHigh = (rem & (1UL << 63)) != 0;
		rem <<= 1;
		--exp;
	}
	ulong quot = 0;
	foreach (bit; 0 .. 64) {
		quot <<= 1;
		if (remHigh || rem >= uRight.sig) {
			immutable ulong next = rem - uRight.sig;
			remHigh = remHigh && next > rem;
			rem = next;
			quot |= 1UL;
		}
		if (bit < 63) {
			remHigh = (rem & (1UL << 63)) != 0;
			rem <<= 1;
		}
	}
	remHigh = (rem & (1UL << 63)) != 0;
	rem <<= 1;
	bool guardBit = false;
	if (remHigh || rem >= uRight.sig) {
		immutable ulong next = rem - uRight.sig;
		remHigh = remHigh && next > rem;
		rem = next;
		guardBit = true;
	}
	immutable ulong sigLo = (guardBit ? (1UL << 63) : 0UL) | ((remHigh || rem != 0) ? 1UL : 0UL);
	return roundPackF80(sign, exp, quot, sigLo);
}

/// Computes exact floating-point truncated remainder (`fmodl`) in 80-bit extended precision.
///
/// Params:
///   left = `F80` dividend.
///   right = `F80` divisor.
///
/// Returns: Exact `F80` remainder with the sign of `left`.
///
/// Examples:
/// ---
/// immutable five = f64ToF80(0x4014_0000_0000_0000UL);
/// immutable two = f64ToF80(0x4000_0000_0000_0000UL);
/// assert(f80ToF64(f80Rem(five, two)) == 0x3FF0_0000_0000_0000UL);
/// ---
F80 f80Rem(F80 left, F80 right) {
	if (f80IsNaN(left) || f80IsNaN(right) || f80IsInf(left) || f80IsZero(right))
		return canonicalF80NaN;
	if (f80IsZero(left) || f80IsInf(right)) return left;
	immutable uLeft = unpackF80(left);
	immutable uRight = unpackF80(right);
	if (uLeft.exp < uRight.exp || (uLeft.exp == uRight.exp && uLeft.sig < uRight.sig))
		return left;
	ulong rem = uLeft.sig;
	bool carry = false;
	int steps = uLeft.exp - uRight.exp;
	while (true) {
		if (carry || rem >= uRight.sig) {
			immutable ulong next = rem - uRight.sig;
			carry = carry && next > rem;
			rem = next;
		}
		if (steps == 0) break;
		--steps;
		carry = (rem & (1UL << 63)) != 0;
		rem <<= 1;
	}
	if (rem == 0) return f80MakeZero(uLeft.sign);
	return roundPackF80(uLeft.sign, uRight.exp, rem, 0);
}

/// Computes IEEE-754 square root in 80-bit extended precision.
///
/// Params:
///   value = Input `F80` radicand.
///
/// Returns: Rounded `F80` square root.
///
/// Examples:
/// ---
/// immutable nine = f64ToF80(0x4022_0000_0000_0000UL);
/// assert(f80ToF64(f80Sqrt(nine)) == 0x4008_0000_0000_0000UL);
/// ---
F80 f80Sqrt(F80 value) {
	if (f80IsNaN(value)) return canonicalF80NaN;
	if (f80IsZero(value)) return value;
	if (f80Sign(value)) return canonicalF80NaN;
	if (f80IsInf(value)) return positiveF80Inf;
	immutable unpacked = unpackF80(value);
	immutable bool oddExp = (unpacked.exp & 1) != 0;
	immutable int outExp = oddExp ? (unpacked.exp - 1) / 2 : unpacked.exp / 2;
	// 65-bit digit-by-digit sqrt over `sig * 2^65` (even) or `sig * 2^66` (odd) yields 64 sig bits + guard + sticky.
	immutable ulong radHi = oddExp ? (unpacked.sig >> 62) : (unpacked.sig >> 63);
	ulong radMid = oddExp ? (unpacked.sig << 2) : (unpacked.sig << 1);
	U128 rem = U128(0, 0);
	U128 root = U128(0, 0);
	foreach (step; 0 .. 65) {
		ulong nextPair = 0;
		if (step == 0) {
			nextPair = radHi;
		} else if (step <= 32) {
			nextPair = (radMid >> 62) & 3UL;
			radMid <<= 2;
		}
		rem = addU128(shlU128(rem, 2), U128(nextPair, 0));
		immutable U128 trial = addU128(shlU128(root, 2), U128(1, 0));
		root = shlU128(root, 1);
		if (cmpUnsigned128(rem, trial) >= 0) {
			rem = subU128(rem, trial);
			root.low |= 1UL;
		}
	}
	immutable ulong sigHi = (root.high << 63) | (root.low >> 1);
	immutable ulong sigLo = ((root.low & 1UL) << 63) | ((rem.low != 0 || rem.high != 0) ? 1UL : 0UL);
	return roundPackF80(false, outExp, sigHi, sigLo);
}

// Orders two non-NaN `F80` values, returning `-1`, `0`, or `1` (with `-0.0 == +0.0`).
private int f80CompareOrdered(F80 left, F80 right) {
	if (f80IsZero(left) && f80IsZero(right)) return 0;
	immutable bool leftSign = f80Sign(left);
	immutable bool rightSign = f80Sign(right);
	if (leftSign != rightSign) return leftSign ? -1 : 1;
	if (f80IsInf(left)) return f80IsInf(right) ? 0 : (leftSign ? -1 : 1);
	if (f80IsInf(right)) return leftSign ? 1 : -1;
	if (f80IsZero(left)) return leftSign ? 1 : -1;
	if (f80IsZero(right)) return leftSign ? -1 : 1;
	immutable uLeft = unpackF80(left);
	immutable uRight = unpackF80(right);
	int mag = 0;
	if (uLeft.exp != uRight.exp) mag = uLeft.exp < uRight.exp ? -1 : 1;
	else if (uLeft.sig != uRight.sig) mag = uLeft.sig < uRight.sig ? -1 : 1;
	return leftSign ? -mag : mag;
}

/// Evaluates an `F80` primitive arithmetic or comparison operation.
///
/// Params:
///   operation = Primitive float operation.
///   left = Left `F80` operand.
///   right = Right `F80` operand (ignored for unary operations).
///
/// Returns: `WideAnswer` holding the 16-byte `F80` or `u1` comparison result.
///
/// Examples:
/// ---
/// immutable first = f64ToF80(0x3FF0_0000_0000_0000UL);
/// immutable second = f64ToF80(0x4000_0000_0000_0000UL);
/// assert(evaluateF80(doir.core.primitives.Operation.isLess, first, second).scalar == 1);
/// ---
WideAnswer evaluateF80(doir.core.primitives.Operation operation, F80 left, F80 right) {
	alias Op = doir.core.primitives.Operation;
	alias St = doir.core.primitives.Status;
	if (operation >= Op.isEqual && operation <= Op.isPositive)
		return evaluateF80Compare(operation, left, right);
	switch (operation) {
		case Op.add: return WideAnswer(f80ToBytes(f80Add(left, right)), 0, St.defined);
		case Op.subtract: return WideAnswer(f80ToBytes(f80Sub(left, right)), 0, St.defined);
		case Op.multiply: return WideAnswer(f80ToBytes(f80Mul(left, right)), 0, St.defined);
		case Op.divide: return WideAnswer(f80ToBytes(f80Div(left, right)), 0, St.defined);
		case Op.remainder: return WideAnswer(f80ToBytes(f80Rem(left, right)), 0, St.defined);
		case Op.negate: return WideAnswer(f80ToBytes(f80Neg(left)), 0, St.defined);
		case Op.max: {
			if (f80IsNaN(left) || f80IsNaN(right)) return WideAnswer(f80ToBytes(canonicalF80NaN), 0, St.defined);
			return WideAnswer(f80ToBytes(f80CompareOrdered(left, right) > 0 ? left : right), 0, St.defined);
		}
		case Op.min: {
			if (f80IsNaN(left) || f80IsNaN(right)) return WideAnswer(f80ToBytes(canonicalF80NaN), 0, St.defined);
			return WideAnswer(f80ToBytes(f80CompareOrdered(left, right) < 0 ? left : right), 0, St.defined);
		}
		default: return scalarAnswer(0, St.unsupported);
	}
}

private WideAnswer evaluateF80Compare(doir.core.primitives.Operation operation, F80 left, F80 right) {
	alias Op = doir.core.primitives.Operation;
	immutable bool isUnary = operation == Op.isNegative || operation == Op.isPositive;
	if (f80IsNaN(left) || (!isUnary && f80IsNaN(right)))
		return scalarAnswer(operation == Op.isNotEqual ? 1UL : 0UL);
	immutable int cmp = isUnary ? f80CompareOrdered(left, f80MakeZero(false)) : f80CompareOrdered(left, right);
	switch (operation) {
		case Op.isEqual: return scalarAnswer(cmp == 0 ? 1UL : 0UL);
		case Op.isNotEqual: return scalarAnswer(cmp != 0 ? 1UL : 0UL);
		case Op.isLess: return scalarAnswer(cmp < 0 ? 1UL : 0UL);
		case Op.isLessEqual: return scalarAnswer(cmp <= 0 ? 1UL : 0UL);
		case Op.isGreater: return scalarAnswer(cmp > 0 ? 1UL : 0UL);
		case Op.isGreaterEqual: return scalarAnswer(cmp >= 0 ? 1UL : 0UL);
		case Op.isNegative: return scalarAnswer(cmp < 0 ? 1UL : 0UL);
		case Op.isPositive: return scalarAnswer(cmp > 0 ? 1UL : 0UL);
		default: return scalarAnswer(0, doir.core.primitives.Status.unsupported);
	}
}


// --- conversions (`f80` and `u128`/`i128`) -----------------------------------

/// Losslessly widens IEEE-754 binary64 bits into `F80`.
///
/// Params:
///   bits = Raw 64-bit IEEE binary64 representation.
///
/// Returns: Equivalent `F80` value.
///
/// Examples:
/// ---
/// assert(f80ToF64(f64ToF80(0x4009_21FB_5444_2D18UL)) == 0x4009_21FB_5444_2D18UL);
/// ---
F80 f64ToF80(ulong bits) {
	immutable bool sign = (bits >> 63) != 0;
	immutable uint rawExp = cast(uint) ((bits >> 52) & 0x7FF);
	immutable ulong frac = bits & 0x000F_FFFF_FFFF_FFFFUL;
	if (rawExp == 0x7FF) {
		if (frac == 0) return f80MakeInf(sign);
		return F80(0xC000_0000_0000_0000UL | (frac << 11), cast(ushort) ((sign ? 0x8000 : 0) | 0x7FFF));
	}
	if (rawExp == 0) {
		if (frac == 0) return f80MakeZero(sign);
		immutable uint lead = clz64(frac);
		immutable ulong norm = frac << lead;
		immutable int exp = -1022 - cast(int) (lead - 11);
		return F80(norm, cast(ushort) ((sign ? 0x8000 : 0) | (exp + 16_383)));
	}
	immutable ulong sig = (1UL << 63) | (frac << 11);
	immutable int exp = cast(int) rawExp - 1023;
	return F80(sig, cast(ushort) ((sign ? 0x8000 : 0) | (exp + 16_383)));
}

/// Losslessly widens IEEE-754 binary32 bits into `F80`.
///
/// Params:
///   bits = Raw 32-bit IEEE binary32 representation.
///
/// Returns: Equivalent `F80` value.
///
/// Examples:
/// ---
/// assert(f80ToF32(f32ToF80(0x3FC0_0000u)) == 0x3FC0_0000u);
/// ---
F80 f32ToF80(uint bits) {
	immutable bool sign = (bits >> 31) != 0;
	immutable uint rawExp = (bits >> 23) & 0xFF;
	immutable ulong frac = bits & 0x007F_FFFFUL;
	if (rawExp == 0xFF) {
		if (frac == 0) return f80MakeInf(sign);
		return F80(0xC000_0000_0000_0000UL | (frac << 40), cast(ushort) ((sign ? 0x8000 : 0) | 0x7FFF));
	}
	if (rawExp == 0) {
		if (frac == 0) return f80MakeZero(sign);
		immutable uint lead = clz64(frac);
		immutable ulong norm = frac << lead;
		immutable int exp = -126 - cast(int) (lead - 40);
		return F80(norm, cast(ushort) ((sign ? 0x8000 : 0) | (exp + 16_383)));
	}
	immutable ulong sig = (1UL << 63) | (frac << 40);
	immutable int exp = cast(int) rawExp - 127;
	return F80(sig, cast(ushort) ((sign ? 0x8000 : 0) | (exp + 16_383)));
}

/// Rounds an `F80` to IEEE-754 binary64 using round-to-nearest-ties-to-even.
///
/// Params:
///   value = Input `F80`.
///
/// Returns: Raw 64-bit IEEE binary64 bit pattern.
///
/// Examples:
/// ---
/// assert(f80ToF64(positiveF80Inf) == 0x7FF0_0000_0000_0000UL);
/// ---
ulong f80ToF64(F80 value) {
	immutable ulong signBit = f80Sign(value) ? (1UL << 63) : 0UL;
	if (f80IsNaN(value)) return signBit | 0x7FF8_0000_0000_0000UL | ((value.sig >> 11) & 0x0007_FFFF_FFFF_FFFFUL);
	if (f80IsInf(value)) return signBit | 0x7FF0_0000_0000_0000UL;
	if (f80IsZero(value)) return signBit;
	immutable unpacked = unpackF80(value);
	if (unpacked.exp > 1023) return signBit | 0x7FF0_0000_0000_0000UL;
	if (unpacked.exp < -1075) return signBit;
	if (unpacked.exp < -1022) {
		immutable uint shift = cast(uint) (11 + (-1022 - unpacked.exp));
		ulong mant;
		ulong rem;
		mant = 0;
		rem = 0;
		shiftRightJam128(unpacked.sig, 0, shift, mant, rem);
		if (rem > (1UL << 63) || (rem == (1UL << 63) && (mant & 1UL) != 0)) ++mant;
		return signBit | mant;
	}
	ulong mant = unpacked.sig >> 11;
	immutable ulong rem = unpacked.sig & 0x7FFUL;
	if (rem > 0x400UL || (rem == 0x400UL && (mant & 1UL) != 0)) {
		++mant;
		if (mant == (1UL << 53)) {
			mant >>= 1;
			if (unpacked.exp + 1 > 1023) return signBit | 0x7FF0_0000_0000_0000UL;
			return signBit | (cast(ulong) (unpacked.exp + 1 + 1023) << 52) | (mant & 0x000F_FFFF_FFFF_FFFFUL);
		}
	}
	return signBit | (cast(ulong) (unpacked.exp + 1023) << 52) | (mant & 0x000F_FFFF_FFFF_FFFFUL);
}

/// Rounds an `F80` to IEEE-754 binary32 using round-to-nearest-ties-to-even (single rounding).
///
/// Params:
///   value = Input `F80`.
///
/// Returns: Raw 32-bit IEEE binary32 bit pattern.
///
/// Examples:
/// ---
/// assert(f80ToF32(f32ToF80(0xC040_0000u)) == 0xC040_0000u);
/// ---
uint f80ToF32(F80 value) {
	immutable uint signBit = f80Sign(value) ? 0x8000_0000u : 0u;
	if (f80IsNaN(value)) return signBit | 0x7FC0_0000u | cast(uint) ((value.sig >> 40) & 0x003F_FFFFu);
	if (f80IsInf(value)) return signBit | 0x7F80_0000u;
	if (f80IsZero(value)) return signBit;
	immutable unpacked = unpackF80(value);
	if (unpacked.exp > 127) return signBit | 0x7F80_0000u;
	if (unpacked.exp < -150) return signBit;
	if (unpacked.exp < -126) {
		immutable uint shift = cast(uint) (40 + (-126 - unpacked.exp));
		ulong mant;
		ulong rem;
		mant = 0;
		rem = 0;
		shiftRightJam128(unpacked.sig, 0, shift, mant, rem);
		if (rem > (1UL << 63) || (rem == (1UL << 63) && (mant & 1UL) != 0)) ++mant;
		return signBit | cast(uint) mant;
	}
	ulong mant = unpacked.sig >> 40;
	immutable ulong rem = unpacked.sig & 0x00FF_FFFF_FFFFUL;
	if (rem > 0x0080_0000_0000UL || (rem == 0x0080_0000_0000UL && (mant & 1UL) != 0)) {
		++mant;
		if (mant == (1UL << 24)) {
			mant >>= 1;
			if (unpacked.exp + 1 > 127) return signBit | 0x7F80_0000u;
			return signBit | (cast(uint) (unpacked.exp + 1 + 127) << 23) | cast(uint) (mant & 0x007F_FFFFu);
		}
	}
	return signBit | (cast(uint) (unpacked.exp + 127) << 23) | cast(uint) (mant & 0x007F_FFFFu);
}

// Rounds an `F80` using round-to-odd into a 64-bit `double` so narrowing to `f16`/`bf16` avoids double-rounding.
private double f80ToDoubleSticky(F80 value) @trusted {
	if (f80IsNaN(value)) {
		ulong bits = 0x7FF8_0000_0000_0000UL;
		return *cast(double*) &bits;
	}
	if (f80IsInf(value) || f80IsZero(value)) {
		ulong bits = f80ToF64(value);
		return *cast(double*) &bits;
	}
	immutable unpacked = unpackF80(value);
	ulong bits = f80ToF64(value);
	if (unpacked.exp >= -1022 && unpacked.exp <= 1023 && (unpacked.sig & 0x7FFUL) != 0)
		bits = (bits & ~1UL) | 1UL;
	return *cast(double*) &bits;
}

/// Converts a 128-bit integer (`u128`/`i128`) to `F80` with single round-to-nearest-ties-to-even.
///
/// Params:
///   value = Source 128-bit integer.
///   signedness = Source signedness.
///
/// Returns: Rounded `F80` value.
///
/// Examples:
/// ---
/// assert(f80ToF64(int128ToF80(U128(42, 0), Signedness.unsigned)) == 0x4045_0000_0000_0000UL);
/// ---
F80 int128ToF80(U128 value, Signedness signedness) {
	if (value.low == 0 && value.high == 0) return f80MakeZero(false);
	immutable bool neg = signedness == Signedness.signed && (value.high & (1UL << 63)) != 0;
	immutable U128 mag = neg ? negU128(value) : value;
	immutable uint lead = clz128(mag);
	immutable U128 shifted = shlU128(mag, lead);
	immutable int exp = 127 - cast(int) lead;
	return roundPackF80(neg, exp, shifted.high, shifted.low);
}

/// Converts an `F80` to a 128-bit integer (`u128`/`i128`) truncating toward zero (`N-FloatConvert`).
///
/// Params:
///   value = Source `F80`.
///   signedness = Destination signedness.
///   outValue = Receives the converted 128-bit integer on success.
///
/// Returns: `Status.defined` on success or `Status.undefined` on NaN, Inf, or out-of-range values.
///
/// Examples:
/// ---
/// U128 outVal;
/// assert(f80ToInt128(f64ToF80(0xC045_4000_0000_0000UL), Signedness.signed, outVal) == doir.core.primitives.Status.defined);
/// assert(outVal == negU128(U128(42, 0)));
/// ---
doir.core.primitives.Status f80ToInt128(F80 value, Signedness signedness, ref U128 outValue) {
	alias St = doir.core.primitives.Status;
	if (f80IsNaN(value) || f80IsInf(value)) return St.undefined;
	if (f80IsZero(value)) {
		outValue = U128(0, 0);
		return St.defined;
	}
	immutable unpacked = unpackF80(value);
	if (unpacked.exp < 0) {
		outValue = U128(0, 0);
		return St.defined;
	}
	if (signedness != Signedness.signed) {
		if (unpacked.sign || unpacked.exp >= 128) return St.undefined;
		outValue = unpacked.exp <= 63
			? U128(unpacked.sig >> (63 - unpacked.exp), 0)
			: shlU128(U128(unpacked.sig, 0), cast(uint) (unpacked.exp - 63));
		return St.defined;
	}
	if (unpacked.sign && unpacked.exp == 127 && unpacked.sig == (1UL << 63)) {
		outValue = U128(0, 1UL << 63);
		return St.defined;
	}
	if (unpacked.exp >= 127) return St.undefined;
	immutable U128 mag = unpacked.exp <= 63
		? U128(unpacked.sig >> (63 - unpacked.exp), 0)
		: shlU128(U128(unpacked.sig, 0), cast(uint) (unpacked.exp - 63));
	outValue = unpacked.sign ? negU128(mag) : mag;
	return St.defined;
}

/// Converts between any pair of numeric types where at least one side is wide (`u128`, `i128`, or `f80`).
///
/// Params:
///   from = Source `Number` descriptor.
///   to = Destination `Number` descriptor.
///   rawBytes = Source 16-byte buffer (when `from.width > 64`).
///   scalarBits = Source 64-bit scalar value (when `from.width <= 64`).
///
/// Returns: `WideAnswer` holding the converted 16-byte or scalar result.
///
/// Examples:
/// ---
/// immutable u128 = doir.core.primitives.Number(128, false, false);
/// immutable f80 = doir.core.primitives.Number(128, false, true, false, true);
/// immutable ans = convertWide(u128, f80, u128ToBytes(U128(7, 0)), 0);
/// assert(f80ToF64(f80FromBytes(ans.bytes)) == 0x401C_0000_0000_0000UL);
/// ---
WideAnswer convertWide(doir.core.primitives.Number from, doir.core.primitives.Number to, const(ubyte)[16] rawBytes, ulong scalarBits) {
	alias St = doir.core.primitives.Status;
	immutable fromSign = from.signed ? Signedness.signed : Signedness.unsigned;
	immutable toSign = to.signed ? Signedness.signed : Signedness.unsigned;
	if (!from.float_ && !to.float_) {
		if (from.width == 128 && to.width == 128) return WideAnswer(rawBytes, 0, St.defined);
		if (from.width == 128 && to.width >= 1 && to.width <= 64) {
			immutable U128 wideVal = u128FromBytes(rawBytes);
			return scalarAnswer(wideVal.low & doir.core.primitives.maskOf(to.width));
		}
		if (from.width >= 1 && from.width <= 64 && to.width == 128)
			return WideAnswer(u128ToBytes(widenScalarTo128(scalarBits, from.width, fromSign)), 0, St.defined);
		return scalarAnswer(0, St.unsupported);
	}
	if (from.extendedFloat || to.extendedFloat)
		return convertThroughF80(from, to, rawBytes, scalarBits);
	if (from.width == 128 && !from.float_ && to.float_) {
		immutable F80 as80 = int128ToF80(u128FromBytes(rawBytes), fromSign);
		return encodeF80ToScalarFloat(as80, to);
	}
	if (from.float_ && to.width == 128 && !to.float_) {
		immutable F80 as80 = decodeScalarFloatToF80(from, scalarBits);
		U128 converted;
		immutable status = f80ToInt128(as80, toSign, converted);
		return status == St.defined ? WideAnswer(u128ToBytes(converted), 0, St.defined) : scalarAnswer(0, status);
	}
	return scalarAnswer(0, St.unsupported);
}

private F80 decodeScalarFloatToF80(doir.core.primitives.Number from, ulong bits) @trusted {
	if (from.width == 16) {
		double wide = from.bfloat ? mizu.instructions.bf16.bf16ToF64(cast(ushort) bits) : mizu.instructions.f16.f16ToF64(cast(ushort) bits);
		return f64ToF80(*cast(ulong*) &wide);
	}
	if (from.width == 32) return f32ToF80(cast(uint) bits);
	return f64ToF80(bits);
}

private WideAnswer encodeF80ToScalarFloat(F80 value, doir.core.primitives.Number to) {
	alias St = doir.core.primitives.Status;
	if (!doir.core.primitives.isSupportedFloat(to) || to.extendedFloat)
		return scalarAnswer(0, St.unsupported);
	if (to.width == 64) return scalarAnswer(f80ToF64(value));
	if (to.width == 32) return scalarAnswer(f80ToF32(value));
	immutable double sticky = f80ToDoubleSticky(value);
	immutable ulong encoded = to.bfloat ? mizu.instructions.bf16.f64ToBF16(sticky) : mizu.instructions.f16.f64ToF16(sticky);
	return scalarAnswer(encoded);
}

private WideAnswer convertThroughF80(doir.core.primitives.Number from, doir.core.primitives.Number to, const(ubyte)[16] rawBytes, ulong scalarBits) {
	alias St = doir.core.primitives.Status;
	immutable fromSign = from.signed ? Signedness.signed : Signedness.unsigned;
	immutable toSign = to.signed ? Signedness.signed : Signedness.unsigned;
	if (from.extendedFloat && to.extendedFloat) return WideAnswer(rawBytes, 0, St.defined);
	if (to.extendedFloat) {
		F80 out80;
		if (from.float_) {
			if (!doir.core.primitives.isSupportedFloat(from)) return scalarAnswer(0, St.unsupported);
			out80 = decodeScalarFloatToF80(from, scalarBits);
		} else if (from.width == 128) {
			out80 = int128ToF80(u128FromBytes(rawBytes), fromSign);
		} else if (from.width >= 1 && from.width <= 64) {
			out80 = int128ToF80(widenScalarTo128(scalarBits, from.width, fromSign), fromSign);
		} else {
			return scalarAnswer(0, St.unsupported);
		}
		return WideAnswer(f80ToBytes(out80), 0, St.defined);
	}
	immutable F80 src80 = f80FromBytes(rawBytes);
	if (to.float_) return encodeF80ToScalarFloat(src80, to);
	U128 as128;
	immutable status = f80ToInt128(src80, toSign, as128);
	if (status != St.defined) return scalarAnswer(0, status);
	if (to.width == 128) return WideAnswer(u128ToBytes(as128), 0, St.defined);
	if (to.width == 0 || to.width > 64) return scalarAnswer(0, St.unsupported);
	if (wouldOverflowTruncate128(as128, toSign, to.width, toSign))
		return scalarAnswer(0, St.undefined);
	return scalarAnswer(as128.low & doir.core.primitives.maskOf(to.width));
}


// --- exact `f80` literal parser (hexadecimal and decimal) --------------------

/// Parses a DOIR float literal (hexadecimal or decimal) directly to exact IEEE-754 80-bit extended precision (`V-Literal`).
///
/// Params:
///   text = Float literal text (optional leading `-`, hex `0x...p...` or decimal `...e...`).
///
/// Returns: Exact nearest-even `F80` value.
///
/// Examples:
/// ---
/// immutable parsed = parseF80("0x1.8p+1");
/// assert(f80ToF64(parsed) == 0x4008_0000_0000_0000UL);
/// immutable tenth = parseF80("0.1");
/// assert(tenth == F80(0xCCCC_CCCC_CCCC_CCCDUL, 0x3FFB));
/// ---
F80 parseF80(const(char)[] text) {
	if (text.length == 0) return f80MakeZero(false);
	bool sign = false;
	size_t index = 0;
	if (text[0] == '-') { sign = true; index = 1; }
	else if (text[0] == '+') { index = 1; }
	if (index + 2 <= text.length && text[index] == '0' && (text[index + 1] == 'x' || text[index + 1] == 'X'))
		return parseHexF80(text[index + 2 .. $], sign);
	return parseDecimalF80(text[index .. $], sign);
}

private F80 parseHexF80(const(char)[] bodyText, bool sign) {
	ulong sigHi = 0, sigLo = 0;
	uint bitsCollected = 0;
	int exp = 0;
	bool seenDot = false;
	bool seenNonZero = false;
	size_t i = 0;
	for (; i < bodyText.length; ++i) {
		immutable char character = bodyText[i];
		if (character == 'p' || character == 'P') { ++i; break; }
		if (character == '.') { seenDot = true; continue; }
		immutable uint nib = fp.string.numbers.hexDigitValue(character);
		if (!seenNonZero) {
			if (nib == 0) {
				if (seenDot) exp -= 4;
				continue;
			}
			seenNonZero = true;
			immutable uint lead = clz64(cast(ulong) nib) - 60;
			immutable uint kept = 4 - lead;
			sigHi = cast(ulong) nib << (64 - kept);
			bitsCollected = kept;
			exp += seenDot ? -cast(int) (lead + 1) : cast(int) (kept - 1);
			continue;
		}
		if (!seenDot) exp += 4;
		if (bitsCollected < 64) {
			immutable uint room = 64 - bitsCollected;
			if (room >= 4) {
				sigHi |= cast(ulong) nib << (room - 4);
			} else {
				sigHi |= cast(ulong) nib >> (4 - room);
				sigLo |= cast(ulong) nib << (60 + room);
			}
			bitsCollected += 4;
		} else if (bitsCollected < 128) {
			immutable uint room = 128 - bitsCollected;
			if (room >= 4) sigLo |= cast(ulong) nib << (room - 4);
			else sigLo |= (cast(ulong) nib >> (4 - room)) | ((nib & ((1u << (4 - room)) - 1u)) != 0 ? 1UL : 0UL);
			bitsCollected += 4;
		} else if (nib != 0) {
			sigLo |= 1UL;
		}
	}
	if (!seenNonZero) return f80MakeZero(sign);
	exp = clampAddExp(exp, parseSignedExponent(bodyText[i .. $]));
	return roundPackF80(sign, exp, sigHi, sigLo);
}

private int parseSignedExponent(const(char)[] expText) {
	if (expText.length == 0) return 0;
	bool neg = false;
	size_t i = 0;
	if (expText[0] == '-') { neg = true; i = 1; }
	else if (expText[0] == '+') { i = 1; }
	int parsed = 0;
	for (; i < expText.length; ++i) {
		immutable char character = expText[i];
		if (character < '0' || character > '9') break;
		if (parsed < 1_000_000) parsed = parsed * 10 + (character - '0');
	}
	return neg ? -parsed : parsed;
}

private int clampAddExp(int base, int delta) {
	immutable long total = cast(long) base + cast(long) delta;
	if (total > 100_000) return 100_000;
	if (total < -100_000) return -100_000;
	return cast(int) total;
}

// Fixed-capacity unsigned big integer in base `2^32` for exact decimal-to-binary `f80` conversion (`5^4960` needs ~360 limbs).
private struct BigUint {
	uint[512] limbs = 0;
	size_t length = 0;
}

private void bigMulAdd(ref BigUint target, uint mul, uint add) {
	ulong carry = add;
	foreach (i; 0 .. target.length) {
		immutable ulong prod = cast(ulong) target.limbs[i] * mul + carry;
		target.limbs[i] = cast(uint) prod;
		carry = prod >> 32;
	}
	if (carry != 0 && target.length < target.limbs.length)
		target.limbs[target.length++] = cast(uint) carry;
}

private void bigMulPow5(ref BigUint target, uint power) {
	static immutable uint[14] pow5 = [
		1, 5, 25, 125, 625, 3125, 15_625, 78_125, 390_625,
		1_953_125, 9_765_625, 48_828_125, 244_140_625, 1_220_703_125,
	];
	while (power >= 13) {
		bigMulAdd(target, pow5[13], 0);
		power -= 13;
	}
	if (power > 0) bigMulAdd(target, pow5[power], 0);
}

private void bigShiftLeft(ref BigUint target, uint bits) {
	if (target.length == 0 || bits == 0) return;
	immutable size_t wordShift = bits / 32;
	immutable uint bitShift = bits % 32;
	immutable size_t oldLen = target.length;
	size_t newLen = oldLen + wordShift;
	if (newLen > target.limbs.length) newLen = target.limbs.length;
	uint carry = 0;
	if (bitShift != 0 && oldLen > 0) carry = target.limbs[oldLen - 1] >> (32 - bitShift);
	if (carry != 0 && newLen < target.limbs.length) {
		target.limbs[newLen] = carry;
		target.length = newLen + 1;
	} else {
		target.length = newLen;
	}
	foreach_reverse (i; 0 .. oldLen) {
		immutable size_t targetIndex = i + wordShift;
		if (targetIndex >= target.limbs.length) continue;
		immutable uint upperBits = target.limbs[i] << bitShift;
		immutable uint lowerBits = (bitShift != 0 && i > 0) ? (target.limbs[i - 1] >> (32 - bitShift)) : 0;
		target.limbs[targetIndex] = upperBits | lowerBits;
	}
	foreach (i; 0 .. wordShift)
		if (i < target.limbs.length) target.limbs[i] = 0;
}

private uint bigBitLength(ref const BigUint value) {
	if (value.length == 0) return 0;
	immutable size_t count = value.length;
	immutable size_t last = count - 1;
	immutable uint top = value.limbs[last];
	return cast(uint) (last * 32) + (64 - clz64(top));
}

private int bigCompare(ref const BigUint left, ref const BigUint right) {
	if (left.length != right.length) return left.length < right.length ? -1 : 1;
	foreach_reverse (i; 0 .. left.length)
		if (left.limbs[i] != right.limbs[i]) return left.limbs[i] < right.limbs[i] ? -1 : 1;
	return 0;
}

private void bigSubInPlace(ref BigUint left, ref const BigUint right) {
	ulong borrow = 0;
	foreach (i; 0 .. left.length) {
		immutable ulong sub = (i < right.length ? right.limbs[i] : 0UL) + borrow;
		if (left.limbs[i] >= sub) {
			left.limbs[i] = cast(uint) (left.limbs[i] - sub);
			borrow = 0;
		} else {
			left.limbs[i] = cast(uint) ((1UL << 32) + left.limbs[i] - sub);
			borrow = 1;
		}
	}
	while (left.length > 0) {
		immutable size_t count = left.length;
		immutable size_t topIndex = count - 1;
		if (left.limbs[topIndex] != 0) break;
		left.length = topIndex;
	}
}

private F80 parseDecimalF80(const(char)[] bodyText, bool sign) {
	BigUint mantissa;
	uint digitsKept = 0;
	bool truncated = false;
	bool seenDot = false;
	int exp10 = 0;
	size_t i = 0;
	for (; i < bodyText.length; ++i) {
		immutable char character = bodyText[i];
		if (character == 'e' || character == 'E') { ++i; break; }
		if (character == '.') { seenDot = true; continue; }
		immutable uint digit = cast(uint) (character - '0');
		if (mantissa.length == 0 && digit == 0) {
			if (seenDot) --exp10;
			continue;
		}
		if (digitsKept < 800) {
			bigMulAdd(mantissa, 10, digit);
			++digitsKept;
			if (seenDot) --exp10;
		} else {
			if (!seenDot) ++exp10;
			if (digit != 0) truncated = true;
		}
	}
	if (mantissa.length == 0) return f80MakeZero(sign);
	exp10 = clampAddExp(exp10, parseSignedExponent(bodyText[i .. $]));
	immutable int approxExp2 = exp10 * 3 + cast(int) digitsKept * 3;
	if (exp10 > 4950 || approxExp2 > 20_000) return f80MakeInf(sign);
	if (exp10 < -5050) return f80MakeZero(sign);
	if (exp10 >= 0) return scaleDecimalPosExp(mantissa, exp10, sign, truncated);
	return scaleDecimalNegExp(mantissa, -exp10, sign, truncated);
}

private F80 scaleDecimalPosExp(ref BigUint mantissa, int exp10, bool sign, bool truncated) {
	bigMulPow5(mantissa, cast(uint) exp10);
	immutable uint totalBits = bigBitLength(mantissa);
	immutable int exp2 = exp10 + cast(int) totalBits - 1;
	ulong sigHi = 0, sigLo = 0;
	foreach (bit; 0 .. 64) {
		if (bit >= totalBits) break;
		immutable uint pos = totalBits - 1 - bit;
		if (((mantissa.limbs[pos / 32] >> (pos % 32)) & 1u) != 0)
			sigHi |= 1UL << (63 - bit);
	}
	if (totalBits > 64) {
		immutable uint guardPos = totalBits - 65;
		if (((mantissa.limbs[guardPos / 32] >> (guardPos % 32)) & 1u) != 0)
			sigLo |= 1UL << 63;
		bool sticky = truncated;
		foreach (pos; 0 .. guardPos) {
			if (((mantissa.limbs[pos / 32] >> (pos % 32)) & 1u) != 0) { sticky = true; break; }
		}
		if (sticky) sigLo |= 1UL;
	} else if (truncated) {
		sigLo |= 1UL;
	}
	return roundPackF80(sign, exp2, sigHi, sigLo);
}

private F80 scaleDecimalNegExp(ref BigUint numerator, int negExp10, bool sign, bool truncated) {
	BigUint denominator;
	denominator.limbs[0] = 1;
	denominator.length = 1;
	bigMulPow5(denominator, cast(uint) negExp10);
	immutable int numBits = cast(int) bigBitLength(numerator);
	immutable int denBits = cast(int) bigBitLength(denominator);
	// Align so `quotient = floor(num * 2^shift / den)` lands in `[2^63, 2^64)` (or subnormal scale `-16_382 - 63`).
	int shift = denBits - numBits + 63;
	int exp2 = -negExp10 + 63 - shift;
	if (exp2 < -16_382) {
		shift -= (-16_382 - exp2);
		exp2 = -16_382;
	}
	if (shift > 0) bigShiftLeft(numerator, cast(uint) shift);
	else if (shift < 0) bigShiftLeft(denominator, cast(uint) (-shift));
	BigUint highDen = denominator;
	bigShiftLeft(highDen, 64);
	while (bigCompare(numerator, highDen) >= 0) {
		bigShiftLeft(denominator, 1);
		bigShiftLeft(highDen, 1);
		++exp2;
	}
	if (exp2 > -16_382) {
		BigUint lowDen = denominator;
		bigShiftLeft(lowDen, 63);
		while (bigCompare(numerator, lowDen) < 0 && exp2 > -16_382) {
			bigShiftLeft(numerator, 1);
			--exp2;
		}
	}
	ulong quot = 0;
	foreach_reverse (bit; 0 .. 64) {
		BigUint trial = denominator;
		bigShiftLeft(trial, cast(uint) bit);
		if (bigCompare(numerator, trial) >= 0) {
			bigSubInPlace(numerator, trial);
			quot |= 1UL << bit;
		}
	}
	bigShiftLeft(numerator, 1);
	immutable int cmpHalf = bigCompare(numerator, denominator);
	ulong sigLo = 0;
	if (cmpHalf > 0) sigLo = (1UL << 63) | 1UL;
	else if (cmpHalf == 0) sigLo = truncated ? ((1UL << 63) | 1UL) : (1UL << 63);
	else if (numerator.length != 0 || truncated) sigLo = 1UL;
	if (exp2 == -16_382 && (quot & (1UL << 63)) == 0) {
		immutable bool roundUp = sigLo > (1UL << 63) || (sigLo == (1UL << 63) && (quot & 1UL) != 0);
		if (roundUp) {
			++quot;
			if ((quot & (1UL << 63)) != 0)
				return F80(quot, cast(ushort) ((sign ? 0x8000 : 0) | 1));
		}
		return F80(quot, sign ? 0x8000 : 0);
	}
	return roundPackF80(sign, exp2, quot, sigLo);
}


// --- tests -------------------------------------------------------------------

// --- arbitrary-width integers (_BitInt, up to 4096 bits) ---------------------

/// Maximum bit width supported by `BigInt` (`_BitInt(N)`).
enum ulong maxBigIntBits = 4096;

/// Number of 64-bit limbs in `BigInt`.
enum size_t maxBigIntLimbs = cast(size_t) (maxBigIntBits / 64);

/// Maximum encoded byte length of a `BigInt` payload.
enum size_t maxBigIntBytes = cast(size_t) (maxBigIntBits / 8);

/// Fixed-capacity arbitrary-width integer (`1..4096` bits) stored in little-endian 64-bit limbs (`N-Wrap`, `H-Det`).
struct BigInt {
	ulong[maxBigIntLimbs] limbs = 0; /// Little-endian 64-bit limbs (`limbs[0]` holds bits `0..63`).
	ulong bitWidth = 128; /// Active bit width (`1..maxBigIntBits`).
}

/// Answer returned by an arbitrary-width `BigInt` evaluation or conversion.
struct BigIntAnswer {
	BigInt value; /// Resulting arbitrary-width value when returning a wide integer.
	ulong scalar = 0; /// Resulting scalar (`u1` predicate/overflow or `<= 64`-bit narrowed value).
	doir.core.primitives.Status status = doir.core.primitives.Status.defined; /// Outcome status.
}

/// Returns the number of 64-bit limbs required to hold `bitWidth` bits.
///
/// Params:
///   bitWidth = Active bit width (`1..maxBigIntBits`).
///
/// Returns: Limb count in `1..maxBigIntLimbs`.
///
/// Examples:
/// ---
/// assert(bigIntLimbCount(65) == 2);
/// assert(bigIntLimbCount(256) == 4);
/// ---
size_t bigIntLimbCount(ulong bitWidth) {
	if (bitWidth == 0) return 0;
	immutable clamped = bitWidth > maxBigIntBits ? maxBigIntBits : bitWidth;
	return cast(size_t) ((clamped + 63) / 64);
}

/// Returns the little-endian byte length of a `bitWidth`-bit integer payload.
///
/// Params:
///   bitWidth = Active bit width (`1..maxBigIntBits`).
///
/// Returns: Byte count (`(bitWidth + 7) / 8`).
///
/// Examples:
/// ---
/// assert(bigIntByteCount(72) == 9);
/// assert(bigIntByteCount(256) == 32);
/// ---
size_t bigIntByteCount(ulong bitWidth) {
	if (bitWidth == 0) return 0;
	immutable clamped = bitWidth > maxBigIntBits ? maxBigIntBits : bitWidth;
	return cast(size_t) ((clamped + 7) / 8);
}

/// Masks `value` in place to its declared `bitWidth`, zeroing all upper bits and unused limbs.
///
/// Params:
///   value = Arbitrary-width integer to normalize.
///
/// Returns: Normalized `BigInt`.
///
/// Examples:
/// ---
/// auto masked = bigIntFromU64(0x1FF, 8);
/// assert(masked.limbs[0] == 0xFF);
/// ---
BigInt maskBigInt(BigInt value) {
	if (value.bitWidth == 0 || value.bitWidth > maxBigIntBits) return BigInt.init;
	immutable used = bigIntLimbCount(value.bitWidth);
	immutable rem = value.bitWidth & 63;
	if (rem != 0) value.limbs[used - 1] &= (1UL << rem) - 1UL;
	foreach (i; used .. maxBigIntLimbs) value.limbs[i] = 0;
	return value;
}

/// Constructs a `bitWidth`-bit `BigInt` from an unsigned 64-bit value.
///
/// Params:
///   low = Unsigned 64-bit value.
///   bitWidth = Active bit width (`1..maxBigIntBits`).
///
/// Returns: Zero-extended and masked `BigInt`.
///
/// Examples:
/// ---
/// immutable value = bigIntFromU64(42, 256);
/// assert(value.limbs[0] == 42);
/// assert(value.limbs[1] == 0);
/// ---
BigInt bigIntFromU64(ulong low, ulong bitWidth) {
	BigInt result;
	result.bitWidth = bitWidth;
	result.limbs[0] = low;
	return maskBigInt(result);
}

/// Constructs a `bitWidth`-bit `BigInt` by sign-extending a 64-bit two's-complement value.
///
/// Params:
///   low = Raw 64-bit two's-complement bit pattern.
///   bitWidth = Active bit width (`1..maxBigIntBits`).
///
/// Returns: Sign-extended and masked `BigInt`.
///
/// Examples:
/// ---
/// immutable negOne = bigIntFromSignedI64(ulong.max, 256);
/// assert(negOne.limbs[3] == ulong.max);
/// ---
BigInt bigIntFromSignedI64(ulong low, ulong bitWidth) {
	BigInt result;
	result.bitWidth = bitWidth;
	result.limbs[0] = low;
	if ((low >> 63) != 0) {
		immutable used = bigIntLimbCount(bitWidth);
		foreach (i; 1 .. used) result.limbs[i] = ulong.max;
	}
	return maskBigInt(result);
}

/// Reads a little-endian arbitrary-width integer from interned `strings` at `stringIdBits`.
///
/// Params:
///   strings = Interned string table.
///   stringIdBits = Encoded `StringId.value` stored in `Comptime.bits`.
///   bitWidth = Expected bit width (`1..maxBigIntBits`).
///   outValue = Receives the decoded and masked `BigInt`.
///
/// Returns: True when `stringIdBits` names a valid payload for `bitWidth`.
///
/// Examples:
/// ---
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// ulong idBits;
/// idBits = 0;
/// immutable input = bigIntFromU64(0x1234, 192);
/// assert(internBigIntBytes(strings, input, idBits));
/// BigInt decoded;
/// assert(readBigIntBytes(strings, idBits, 192, decoded));
/// assert(decoded.limbs[0] == 0x1234);
/// ---
bool readBigIntBytes(ref const doir.core.strings.Strings strings, ulong stringIdBits, ulong bitWidth, ref BigInt outValue) {
	if (bitWidth == 0 || bitWidth > maxBigIntBits) return false;
	const raw = cast(const(ubyte)[]) doir.core.strings.text(strings, doir.core.strings.StringId(cast(uint) stringIdBits));
	immutable expected = bigIntByteCount(bitWidth);
	if (raw.length < expected || raw.length > maxBigIntBytes) return false;
	BigInt decoded;
	decoded.bitWidth = bitWidth;
	foreach (i; 0 .. expected)
		decoded.limbs[i >> 3] |= cast(ulong) raw[i] << ((i & 7) * 8);
	outValue = maskBigInt(decoded);
	return true;
}

/// Interns `value` as a little-endian byte buffer into `strings`, returning its `StringId.value` in `outStringIdBits`.
///
/// Params:
///   strings = Interned string table.
///   value = Arbitrary-width integer to encode.
///   outStringIdBits = Receives the interned `StringId.value`.
///
/// Returns: True on success, or false on invalid width or allocation refusal.
///
/// Examples:
/// ---
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// ulong idBits;
/// idBits = 0;
/// immutable value = bigIntFromU64(9, 256);
/// assert(internBigIntBytes(strings, value, idBits));
/// ---
bool internBigIntBytes(ref doir.core.strings.Strings strings, const ref BigInt value, ref ulong outStringIdBits) {
	if (value.bitWidth == 0 || value.bitWidth > maxBigIntBits) return false;
	immutable byteLen = bigIntByteCount(value.bitWidth);
	ubyte[maxBigIntBytes] buffer = 0;
	immutable norm = maskBigInt(value);
	foreach (i; 0 .. byteLen)
		buffer[i] = cast(ubyte) ((norm.limbs[i >> 3] >> ((i & 7) * 8)) & 0xFF);
	immutable id = doir.core.strings.intern(strings, cast(const(char)[]) buffer[0 .. byteLen]);
	if (id == doir.core.strings.refused) return false;
	outStringIdBits = id.value;
	return true;
}

/// Reports whether `value` equals zero.
///
/// Params:
///   value = Arbitrary-width integer.
///
/// Returns: True when every active limb is zero.
///
/// Examples:
/// ---
/// immutable zero = bigIntFromU64(0, 256);
/// immutable one = bigIntFromU64(1, 256);
/// assert(bigIntIsZero(zero));
/// assert(!bigIntIsZero(one));
/// ---
bool bigIntIsZero(const ref BigInt value) {
	immutable used = bigIntLimbCount(value.bitWidth);
	foreach (i; 0 .. used)
		if (value.limbs[i] != 0) return false;
	return true;
}

/// Reports whether the sign bit (bit `bitWidth - 1`) of `value` is set.
///
/// Params:
///   value = Arbitrary-width integer.
///
/// Returns: True when negative in two's complement.
///
/// Examples:
/// ---
/// immutable neg = bigIntFromSignedI64(ulong.max, 256);
/// immutable pos = bigIntFromU64(1, 256);
/// assert(bigIntIsNegative(neg));
/// assert(!bigIntIsNegative(pos));
/// ---
bool bigIntIsNegative(const ref BigInt value) {
	if (value.bitWidth == 0 || value.bitWidth > maxBigIntBits) return false;
	immutable topBit = value.bitWidth - 1;
	return ((value.limbs[cast(size_t) (topBit >> 6)] >> (topBit & 63)) & 1UL) != 0;
}

private bool bigIntGetBit(const ref BigInt value, ulong bitIndex) {
	if (bitIndex >= value.bitWidth) return false;
	return ((value.limbs[cast(size_t) (bitIndex >> 6)] >> (bitIndex & 63)) & 1UL) != 0;
}

private void bigIntSetBit(ref BigInt value, ulong bitIndex) {
	if (bitIndex < value.bitWidth)
		value.limbs[cast(size_t) (bitIndex >> 6)] |= 1UL << (bitIndex & 63);
}

/// Compares two same-width unsigned `BigInt` values (`-1`, `0`, `+1`).
///
/// Params:
///   left = Left unsigned operand.
///   right = Right unsigned operand.
///
/// Returns: `-1` if `left < right`, `0` if equal, `+1` if `left > right`.
///
/// Examples:
/// ---
/// immutable left = bigIntFromU64(3, 256);
/// immutable right = bigIntFromU64(5, 256);
/// assert(cmpUnsignedBigInt(left, right) < 0);
/// ---
int cmpUnsignedBigInt(const ref BigInt left, const ref BigInt right) {
	immutable used = bigIntLimbCount(left.bitWidth);
	foreach_reverse (i; 0 .. used) {
		if (left.limbs[i] != right.limbs[i])
			return left.limbs[i] < right.limbs[i] ? -1 : 1;
	}
	return 0;
}

/// Compares two same-width `BigInt` values under `signedness` (`-1`, `0`, `+1`).
///
/// Params:
///   signedness = Signed or unsigned interpretation.
///   left = Left operand.
///   right = Right operand.
///
/// Returns: `-1`, `0`, or `+1`.
///
/// Examples:
/// ---
/// immutable neg = bigIntFromSignedI64(ulong.max, 256);
/// immutable pos = bigIntFromU64(1, 256);
/// assert(cmpBigInt(Signedness.signed, neg, pos) < 0);
/// ---
int cmpBigInt(Signedness signedness, const ref BigInt left, const ref BigInt right) {
	if (signedness == Signedness.signed) {
		immutable leftNegative = bigIntIsNegative(left);
		immutable rightNegative = bigIntIsNegative(right);
		if (leftNegative != rightNegative) return leftNegative ? -1 : 1;
	}
	return cmpUnsignedBigInt(left, right);
}

/// Returns `left + right` wrapped to `left.bitWidth`.
///
/// Params:
///   left = Left addend.
///   right = Right addend.
///
/// Returns: Wrapped sum.
///
/// Examples:
/// ---
/// immutable left = bigIntFromSignedI64(ulong.max, 256);
/// immutable right = bigIntFromU64(1, 256);
/// immutable sum = addBigInt(left, right);
/// assert(bigIntIsZero(sum));
/// ---
BigInt addBigInt(const ref BigInt left, const ref BigInt right) {
	BigInt result;
	result.bitWidth = left.bitWidth;
	immutable used = bigIntLimbCount(left.bitWidth);
	ulong carry = 0;
	foreach (i; 0 .. used) {
		immutable s0 = left.limbs[i] + right.limbs[i];
		immutable c0 = s0 < left.limbs[i] ? 1UL : 0UL;
		immutable s1 = s0 + carry;
		immutable c1 = s1 < s0 ? 1UL : 0UL;
		result.limbs[i] = s1;
		carry = c0 + c1;
	}
	return maskBigInt(result);
}

/// Returns `left - right` wrapped to `left.bitWidth`.
///
/// Params:
///   left = Minuend.
///   right = Subtrahend.
///
/// Returns: Wrapped difference.
///
/// Examples:
/// ---
/// immutable zero = bigIntFromU64(0, 256);
/// immutable one = bigIntFromU64(1, 256);
/// immutable diff = subBigInt(zero, one);
/// assert(diff.limbs[3] == ulong.max);
/// ---
BigInt subBigInt(const ref BigInt left, const ref BigInt right) {
	BigInt result;
	result.bitWidth = left.bitWidth;
	immutable used = bigIntLimbCount(left.bitWidth);
	ulong borrow = 0;
	foreach (i; 0 .. used) {
		immutable d0 = left.limbs[i] - right.limbs[i];
		immutable b0 = left.limbs[i] < right.limbs[i] ? 1UL : 0UL;
		immutable d1 = d0 - borrow;
		immutable b1 = d0 < borrow ? 1UL : 0UL;
		result.limbs[i] = d1;
		borrow = b0 + b1;
	}
	return maskBigInt(result);
}

/// Returns two's-complement negation `-value` wrapped to `value.bitWidth`.
///
/// Params:
///   value = Operand to negate.
///
/// Returns: Wrapped negation.
///
/// Examples:
/// ---
/// immutable seven = bigIntFromU64(7, 192);
/// immutable negSeven = negBigInt(seven);
/// immutable sum = addBigInt(seven, negSeven);
/// assert(bigIntIsZero(sum));
/// ---
BigInt negBigInt(const ref BigInt value) {
	BigInt zero;
	zero.bitWidth = value.bitWidth;
	return subBigInt(zero, value);
}

/// Returns `left * right` wrapped to `left.bitWidth`.
///
/// Params:
///   left = Left factor.
///   right = Right factor.
///
/// Returns: Wrapped product.
///
/// Examples:
/// ---
/// immutable one = bigIntFromU64(1, 256);
/// immutable shifted = shlBigInt(one, 100);
/// immutable product = mulBigInt(shifted, shifted);
/// assert(product.limbs[3] == (1UL << 8));
/// ---
BigInt mulBigInt(const ref BigInt left, const ref BigInt right) {
	BigInt result;
	result.bitWidth = left.bitWidth;
	immutable used = bigIntLimbCount(left.bitWidth);
	foreach (i; 0 .. used) {
		if (left.limbs[i] == 0) continue;
		ulong carry = 0;
		foreach (j; 0 .. used - i) {
			immutable prod = mul64x64(left.limbs[i], right.limbs[j]);
			immutable k = i + j;
			immutable s0 = result.limbs[k] + prod.low;
			immutable c0 = s0 < result.limbs[k] ? 1UL : 0UL;
			immutable s1 = s0 + carry;
			immutable c1 = s1 < s0 ? 1UL : 0UL;
			result.limbs[k] = s1;
			carry = prod.high + c0 + c1;
		}
	}
	return maskBigInt(result);
}

/// Shifts `value` left by `amount` bits (`amount < value.bitWidth`), masking to `value.bitWidth`.
///
/// Params:
///   value = Input operand.
///   amount = Non-negative shift count.
///
/// Returns: Shifted `BigInt`.
///
/// Examples:
/// ---
/// immutable one = bigIntFromU64(1, 256);
/// immutable shifted = shlBigInt(one, 130);
/// assert(shifted.limbs[2] == 4);
/// ---
BigInt shlBigInt(const ref BigInt value, ulong amount) {
	BigInt result;
	result.bitWidth = value.bitWidth;
	if (amount >= value.bitWidth) return result;
	immutable used = bigIntLimbCount(value.bitWidth);
	immutable wordShift = cast(size_t) (amount >> 6);
	immutable bitShift = cast(uint) (amount & 63);
	foreach (i; wordShift .. used) {
		ulong word = value.limbs[i - wordShift] << bitShift;
		if (bitShift != 0 && i > wordShift)
			word |= value.limbs[i - wordShift - 1] >> (64 - bitShift);
		result.limbs[i] = word;
	}
	return maskBigInt(result);
}

/// Shifts `value` right by `amount` bits (arithmetic when `Signedness.signed`, logical when unsigned).
///
/// Params:
///   signedness = Signed (arithmetic) or unsigned (logical) shift.
///   value = Input operand.
///   amount = Shift count (`< value.bitWidth`).
///
/// Returns: Shifted `BigInt`.
///
/// Examples:
/// ---
/// immutable neg = bigIntFromSignedI64(ulong.max, 256);
/// assert(shrBigInt(Signedness.signed, neg, 100).limbs[3] == ulong.max);
/// ---
BigInt shrBigInt(Signedness signedness, const ref BigInt value, ulong amount) {
	BigInt result;
	result.bitWidth = value.bitWidth;
	immutable isNeg = signedness == Signedness.signed && bigIntIsNegative(value);
	immutable used = bigIntLimbCount(value.bitWidth);
	if (amount >= value.bitWidth) {
		if (isNeg) {
			foreach (i; 0 .. used) result.limbs[i] = ulong.max;
		}
		return maskBigInt(result);
	}
	immutable wordShift = cast(size_t) (amount >> 6);
	immutable bitShift = cast(uint) (amount & 63);
	foreach (i; 0 .. used - wordShift) {
		ulong word = value.limbs[i + wordShift] >> bitShift;
		if (bitShift != 0 && i + wordShift + 1 < used)
			word |= value.limbs[i + wordShift + 1] << (64 - bitShift);
		result.limbs[i] = word;
	}
	if (isNeg && amount > 0) {
		foreach (bit; value.bitWidth - amount .. value.bitWidth)
			bigIntSetBit(result, bit);
	}
	return maskBigInt(result);
}

/// Computes unsigned arbitrary-width `dividend / divisor` and `dividend % divisor`.
///
/// Params:
///   dividend = Unsigned numerator.
///   divisor = Unsigned denominator.
///   quotient = Receives quotient.
///   remainder = Receives remainder.
///
/// Returns: False when `divisor == 0`.
///
/// Examples:
/// ---
/// immutable one = bigIntFromU64(1, 256);
/// immutable dividend = shlBigInt(one, 200);
/// immutable divisor = bigIntFromU64(97, 256);
/// BigInt quotient;
/// BigInt remainder;
/// assert(divRemUnsignedBigInt(dividend, divisor, quotient, remainder));
/// immutable prod = mulBigInt(quotient, divisor);
/// assert(addBigInt(prod, remainder) == dividend);
/// ---
bool divRemUnsignedBigInt(const ref BigInt dividend, const ref BigInt divisor, ref BigInt quotient, ref BigInt remainder) {
	if (bigIntIsZero(divisor)) return false;
	quotient = BigInt.init;
	quotient.bitWidth = dividend.bitWidth;
	remainder = BigInt.init;
	remainder.bitWidth = dividend.bitWidth;
	immutable used = bigIntLimbCount(dividend.bitWidth);
	for (ulong step = dividend.bitWidth; step > 0; --step) {
		immutable ulong bitIdx = step - 1;
		ulong carry = bigIntGetBit(dividend, bitIdx) ? 1UL : 0UL;
		foreach (i; 0 .. used) {
			immutable nextCarry = remainder.limbs[i] >> 63;
			remainder.limbs[i] = (remainder.limbs[i] << 1) | carry;
			carry = nextCarry;
		}
		if (cmpUnsignedBigInt(remainder, divisor) >= 0) {
			remainder = subBigInt(remainder, divisor);
			bigIntSetBit(quotient, bitIdx);
		}
	}
	quotient = maskBigInt(quotient);
	remainder = maskBigInt(remainder);
	return true;
}

private BigIntAnswer bigIntDivRem(doir.core.primitives.Operation operation, Signedness signedness, const ref BigInt left, const ref BigInt right) {
	if (bigIntIsZero(right)) return BigIntAnswer(BigInt.init, 0, doir.core.primitives.Status.undefined);
	BigInt quotient;
	BigInt remainder;
	if (signedness == Signedness.unsigned) {
		cast(void) divRemUnsignedBigInt(left, right, quotient, remainder);
		return BigIntAnswer(operation == doir.core.primitives.Operation.divide ? quotient : remainder);
	}
	immutable lNeg = bigIntIsNegative(left);
	immutable rNeg = bigIntIsNegative(right);
	immutable lMag = lNeg ? negBigInt(left) : left;
	immutable rMag = rNeg ? negBigInt(right) : right;
	cast(void) divRemUnsignedBigInt(lMag, rMag, quotient, remainder);
	if (operation == doir.core.primitives.Operation.divide)
		return BigIntAnswer((lNeg != rNeg) ? negBigInt(quotient) : quotient);
	return BigIntAnswer(lNeg ? negBigInt(remainder) : remainder);
}

private BigIntAnswer bigIntBitwise(doir.core.primitives.Operation operation, Signedness signedness, const ref BigInt left, const ref BigInt right) {
	alias Op = doir.core.primitives.Operation;
	BigInt outVal;
	outVal.bitWidth = left.bitWidth;
	immutable used = bigIntLimbCount(left.bitWidth);
	if (operation == Op.bitwiseAnd) {
		foreach (i; 0 .. used) outVal.limbs[i] = left.limbs[i] & right.limbs[i];
		return BigIntAnswer(maskBigInt(outVal));
	}
	if (operation == Op.bitwiseOr) {
		foreach (i; 0 .. used) outVal.limbs[i] = left.limbs[i] | right.limbs[i];
		return BigIntAnswer(maskBigInt(outVal));
	}
	if (operation == Op.bitwiseXor) {
		foreach (i; 0 .. used) outVal.limbs[i] = left.limbs[i] ^ right.limbs[i];
		return BigIntAnswer(maskBigInt(outVal));
	}
	if (operation == Op.bitwiseNot) {
		foreach (i; 0 .. used) outVal.limbs[i] = ~left.limbs[i];
		return BigIntAnswer(maskBigInt(outVal));
	}
	foreach (i; 1 .. used)
		if (right.limbs[i] != 0) return BigIntAnswer(BigInt.init, 0, doir.core.primitives.Status.undefined);
	if (right.limbs[0] >= left.bitWidth)
		return BigIntAnswer(BigInt.init, 0, doir.core.primitives.Status.undefined);
	return BigIntAnswer(operation == Op.shiftLeft ? shlBigInt(left, right.limbs[0]) : shrBigInt(signedness, left, right.limbs[0]));
}

/// Evaluates any integer primitive `operation` on same-width arbitrary-width `BigInt` operands (`1..4096` bits).
///
/// Params:
///   operation = Primitive operation.
///   signedness = Signed or unsigned interpretation.
///   left = Left operand.
///   right = Right operand (ignored for unary operations).
///
/// Returns: Exact `BigIntAnswer` with wrapped value or `u1` scalar result.
///
/// Examples:
/// ---
/// immutable left = bigIntFromU64(100, 192);
/// immutable right = bigIntFromU64(30, 192);
/// immutable ans = evaluateBigInt(doir.core.primitives.Operation.add, Signedness.unsigned, left, right);
/// assert(ans.value.limbs[0] == 130);
/// ---
BigIntAnswer evaluateBigInt(doir.core.primitives.Operation operation, Signedness signedness, const ref BigInt left, const ref BigInt right) {
	alias Op = doir.core.primitives.Operation;
	final switch (operation) {
		case Op.add: return BigIntAnswer(addBigInt(left, right));
		case Op.subtract: return BigIntAnswer(subBigInt(left, right));
		case Op.multiply: return BigIntAnswer(mulBigInt(left, right));
		case Op.divide, Op.remainder: return bigIntDivRem(operation, signedness, left, right);
		case Op.negate: return BigIntAnswer(negBigInt(left));
		case Op.max: return BigIntAnswer(cmpBigInt(signedness, left, right) < 0 ? right : left);
		case Op.min: return BigIntAnswer(cmpBigInt(signedness, left, right) < 0 ? left : right);
		case Op.isEqual: return BigIntAnswer(BigInt.init, cmpUnsignedBigInt(left, right) == 0 ? 1UL : 0UL);
		case Op.isNotEqual: return BigIntAnswer(BigInt.init, cmpUnsignedBigInt(left, right) != 0 ? 1UL : 0UL);
		case Op.isLess: return BigIntAnswer(BigInt.init, cmpBigInt(signedness, left, right) < 0 ? 1UL : 0UL);
		case Op.isLessEqual: return BigIntAnswer(BigInt.init, cmpBigInt(signedness, left, right) <= 0 ? 1UL : 0UL);
		case Op.isGreater: return BigIntAnswer(BigInt.init, cmpBigInt(signedness, left, right) > 0 ? 1UL : 0UL);
		case Op.isGreaterEqual: return BigIntAnswer(BigInt.init, cmpBigInt(signedness, left, right) >= 0 ? 1UL : 0UL);
		case Op.isNegative: return BigIntAnswer(BigInt.init, (signedness == Signedness.signed && bigIntIsNegative(left)) ? 1UL : 0UL);
		case Op.isPositive: return BigIntAnswer(BigInt.init, (!bigIntIsZero(left) && (signedness == Signedness.unsigned || !bigIntIsNegative(left))) ? 1UL : 0UL);
		case Op.bitwiseAnd, Op.bitwiseOr, Op.bitwiseXor, Op.bitwiseNot, Op.shiftLeft, Op.shiftRight:
			return bigIntBitwise(operation, signedness, left, right);
		case Op.logicalAnd, Op.logicalOr, Op.logicalNot:
			return BigIntAnswer(BigInt.init, 0, doir.core.primitives.Status.unsupported);
	}
}

/// Reports whether `operation` on `BigInt` operands would overflow their `bitWidth` (`N-Overflow`).
///
/// Params:
///   operation = Checked operation (`add`, `subtract`, `multiply`, `divide`, `negate`, `shiftLeft`).
///   signedness = Signed or unsigned interpretation.
///   left = Left operand.
///   right = Right operand.
///
/// Returns: `Answer` with `bits == 1` on overflow, `0` when exact, or `Status.undefined`/`unsupported`.
///
/// Examples:
/// ---
/// immutable maxU = bigIntFromSignedI64(ulong.max, 192);
/// immutable one = bigIntFromU64(1, 192);
/// assert(wouldOverflowBigInt(doir.core.primitives.Operation.add, Signedness.unsigned, maxU, one).bits == 1);
/// ---
doir.core.primitives.Answer wouldOverflowBigInt(doir.core.primitives.Operation operation, Signedness signedness, const ref BigInt left, const ref BigInt right) {
	alias Op = doir.core.primitives.Operation;
	immutable width = left.bitWidth;
	if (operation == Op.add) {
		immutable sum = addBigInt(left, right);
		if (signedness == Signedness.unsigned) return doir.core.primitives.Answer(cmpUnsignedBigInt(sum, left) < 0 ? 1UL : 0UL);
		immutable sameSign = bigIntIsNegative(left) == bigIntIsNegative(right);
		return doir.core.primitives.Answer((sameSign && bigIntIsNegative(sum) != bigIntIsNegative(left)) ? 1UL : 0UL);
	}
	if (operation == Op.subtract) {
		immutable diff = subBigInt(left, right);
		if (signedness == Signedness.unsigned) return doir.core.primitives.Answer(cmpUnsignedBigInt(left, right) < 0 ? 1UL : 0UL);
		immutable diffSign = bigIntIsNegative(left) != bigIntIsNegative(right);
		return doir.core.primitives.Answer((diffSign && bigIntIsNegative(diff) != bigIntIsNegative(left)) ? 1UL : 0UL);
	}
	if (operation == Op.negate) {
		if (signedness == Signedness.unsigned) return doir.core.primitives.Answer(bigIntIsZero(left) ? 0UL : 1UL);
		BigInt minSigned;
		minSigned.bitWidth = width;
		bigIntSetBit(minSigned, width - 1);
		return doir.core.primitives.Answer(cmpUnsignedBigInt(left, minSigned) == 0 ? 1UL : 0UL);
	}
	if (operation == Op.divide) {
		if (bigIntIsZero(right)) return doir.core.primitives.Answer(0, doir.core.primitives.Status.undefined);
		if (signedness == Signedness.unsigned) return doir.core.primitives.Answer(0);
		BigInt minSigned;
		minSigned.bitWidth = width;
		bigIntSetBit(minSigned, width - 1);
		immutable one = bigIntFromU64(1, width);
		immutable minusOne = negBigInt(one);
		return doir.core.primitives.Answer((cmpUnsignedBigInt(left, minSigned) == 0 && cmpUnsignedBigInt(right, minusOne) == 0) ? 1UL : 0UL);
	}
	if (operation == Op.multiply) {
		if (bigIntIsZero(left) || bigIntIsZero(right)) return doir.core.primitives.Answer(0);
		immutable prod = mulBigInt(left, right);
		immutable check = bigIntDivRem(Op.divide, signedness, prod, right);
		if (check.status != doir.core.primitives.Status.defined) return doir.core.primitives.Answer(1);
		return doir.core.primitives.Answer(cmpUnsignedBigInt(check.value, left) != 0 ? 1UL : 0UL);
	}
	return doir.core.primitives.Answer(0, doir.core.primitives.Status.unsupported);
}

/// Converts between a `<= 64`-bit scalar or arbitrary-width `BigInt` and another integer width (`N-Convert`).
///
/// Params:
///   from = Source numeric descriptor.
///   into = Destination numeric descriptor.
///   wideSrc = Source `BigInt` when `from.width > 64`.
///   scalarSrc = Source bits when `from.width <= 64`.
///
/// Returns: Converted `BigIntAnswer` (`value` when `into.width > 64`, `scalar` when `into.width <= 64`).
///
/// Examples:
/// ---
/// immutable sourceType = doir.core.primitives.Number(192, true, false);
/// immutable targetType = doir.core.primitives.Number(256, true, false);
/// immutable value = bigIntFromSignedI64(ulong.max, 192);
/// immutable ans = convertBigInt(sourceType, targetType, value, 0);
/// assert(ans.value.limbs[3] == ulong.max);
/// ---
BigIntAnswer convertBigInt(doir.core.primitives.Number from, doir.core.primitives.Number into, const ref BigInt wideSrc, ulong scalarSrc) {
	if (from.float_ || into.float_ || from.width == 0 || into.width == 0 || from.width > maxBigIntBits || into.width > maxBigIntBits)
		return BigIntAnswer(BigInt.init, 0, doir.core.primitives.Status.unsupported);
	BigInt source = wideSrc;
	if (from.width <= 64) {
		immutable mask = doir.core.primitives.maskOf(from.width);
		immutable masked = scalarSrc & mask;
		immutable isNeg = from.signed && from.width < 64 && ((masked >> (from.width - 1)) & 1UL) != 0;
		immutable ext = isNeg ? (masked | ~mask) : masked;
		source = from.signed ? bigIntFromSignedI64(ext, from.width) : bigIntFromU64(masked, from.width);
	}
	if (into.width <= 64) {
		immutable mask = doir.core.primitives.maskOf(into.width);
		return BigIntAnswer(BigInt.init, source.limbs[0] & mask);
	}
	BigInt target;
	target.bitWidth = into.width;
	immutable srcUsed = bigIntLimbCount(from.width);
	immutable dstUsed = bigIntLimbCount(into.width);
	immutable copyCount = srcUsed < dstUsed ? srcUsed : dstUsed;
	foreach (i; 0 .. copyCount) target.limbs[i] = source.limbs[i];
	if (into.width > from.width && from.signed && bigIntIsNegative(source)) {
		foreach (bit; from.width .. into.width)
			bigIntSetBit(target, bit);
	}
	return BigIntAnswer(maskBigInt(target));
}

@system unittest {
	alias Op = doir.core.primitives.Operation;
	immutable one = bigIntFromU64(1, 256);
	immutable dividend = shlBigInt(one, 200);
	immutable divisor = bigIntFromU64(97, 256);
	BigInt quotient;
	BigInt remainder;
	assert(divRemUnsignedBigInt(dividend, divisor, quotient, remainder), "256-bit division succeeds");
	immutable prod = mulBigInt(quotient, divisor);
	assert(addBigInt(prod, remainder) == dividend, "256-bit div/rem identity");
	immutable neg5 = bigIntFromSignedI64(cast(ulong) -5L, 192);
	immutable wide256 = convertBigInt(doir.core.primitives.Number(192, true, false), doir.core.primitives.Number(256, true, false), neg5, 0);
	assert(wide256.value.limbs[3] == ulong.max, "192-bit to 256-bit sign extension");
	immutable five = bigIntFromU64(5, 256);
	assert(evaluateBigInt(Op.add, Signedness.signed, wide256.value, five).value == bigIntFromU64(0, 256), "256-bit signed add cancels");
}

@system unittest {
	alias Op = doir.core.primitives.Operation;
	assert(addU128(U128(ulong.max, 0), U128(1, 0)) == U128(0, 1), "u128 carry propagation");
	assert(subU128(U128(0, 1), U128(1, 0)) == U128(ulong.max, 0), "u128 borrow propagation");
	assert(mulU128(U128(1UL << 40, 0), U128(1UL << 40, 0)) == U128(0, 1UL << 16), "u128 cross-word multiply");
	U128 quot, rem;
	assert(divRemUnsigned128(U128(0, 100), U128(7, 0), quot, rem), "u128 division succeeds");
	assert(addU128(mulU128(quot, U128(7, 0)), rem) == U128(0, 100), "u128 div/rem identity");
	assert(cmpUnsigned128(rem, U128(7, 0)) < 0, "u128 remainder strictly less than divisor");

	immutable neg100 = negU128(U128(100, 0));
	immutable divSigned = evaluateInt128(Op.divide, Signedness.signed, neg100, U128(7, 0));
	immutable remSigned = evaluateInt128(Op.remainder, Signedness.signed, neg100, U128(7, 0));
	assert(u128FromBytes(divSigned.bytes) == negU128(U128(14, 0)), "i128 signed quotient truncates toward zero");
	assert(u128FromBytes(remSigned.bytes) == negU128(U128(2, 0)), "i128 signed remainder keeps dividend sign");
	assert(wouldOverflowInt128(Op.divide, Signedness.signed, U128(0, 1UL << 63), negU128(U128(1, 0))).bits == 1, "i128.min / -1 overflows");
	assert(wouldOverflowInt128(Op.multiply, Signedness.unsigned, U128(0, 1), U128(0, 1)).bits == 1, "2^64 * 2^64 overflows u128");
	assert(wouldOverflowInt128(Op.multiply, Signedness.unsigned, U128(1UL << 63, 0), U128(1UL << 63, 0)).bits == 0, "2^63 * 2^63 fits u128");

	U128 parsed;
	bool neg;
	bool ovf;
	neg = false;
	ovf = false;
	parseInteger128("340282366920938463463374607431768211455", parsed, neg, ovf);
	assert(!neg, "u128.max is non-negative");
	assert(!ovf, "u128.max does not overflow");
	assert(parsed == U128(ulong.max, ulong.max), "parses u128.max");
	parseInteger128("-170141183460469231731687303715884105728", parsed, neg, ovf);
	assert(neg, "i128.min is negative");
	assert(!ovf, "i128.min does not overflow");
	assert(parsed == U128(0, 1UL << 63), "parses i128.min magnitude");
	parseInteger128("340282366920938463463374607431768211456", parsed, neg, ovf);
	assert(ovf, "detects > 128-bit overflow");
}

@system unittest {
	immutable pi = parseF80("3.141592653589793238462643383279502884197");
	assert(pi == F80(0xC90F_DAA2_2168_C235UL, 0x4000), "pi parses to exact 80-bit extended bit pattern");
	immutable tenth = parseF80("0.1");
	assert(tenth == F80(0xCCCC_CCCC_CCCC_CCCDUL, 0x3FFB), "0.1 parses to exact 80-bit extended bit pattern");
	immutable huge = parseF80("1e4000");
	assert(!f80IsInf(huge), "1e4000 is finite in f80");
	assert(!f80IsZero(huge), "1e4000 is non-zero in f80");
	immutable tiny = parseF80("1e-4932");
	assert(!f80IsZero(tiny), "1e-4932 is non-zero in f80");
	assert((tiny.se & 0x7FFF) == 0, "1e-4932 is subnormal in f80");
	immutable two = parseF80("2.0");
	immutable root2 = f80Sqrt(two);
	assert(root2 == F80(0xB504_F333_F9DE_6484UL, 0x3FFF), "sqrt(2) matches 64-bit extended significand");
	immutable three = parseF80("3.0");
	immutable oneThird = f80Div(parseF80("1.0"), three);
	assert(oneThird == F80(0xAAAA_AAAA_AAAA_AAABUL, 0x3FFD), "1/3 rounds to nearest even in f80");
	assert(f80ToF64(f80Mul(oneThird, three)) == 0x3FF0_0000_0000_0000UL, "(1/3)*3 == 1.0");
	immutable remVal = f80Rem(parseF80("5.5"), parseF80("2.0"));
	assert(remVal == parseF80("1.5"), "f80Rem(5.5, 2.0) == 1.5");

	version(X86_64) {
		static F80 fromReal(real value) @trusted {
			ubyte[16] buffer = 0;
			const raw = (cast(const(ubyte)*) &value)[0 .. 10];
			foreach (i; 0 .. 10) buffer[i] = raw[i];
			return f80FromBytes(buffer);
		}
		static immutable string[] samples = [
			"0.0", "-0.0", "1.0", "0.1", "0.3", "3.1415926535897932384626433832795",
			"1e4000", "1e-4000", "1e-4932", "1e-4940", "1.18973149535723176502e4932",
		];
		static immutable real[] expected = [
			0.0L, -0.0L, 1.0L, 0.1L, 0.3L, 3.1415926535897932384626433832795L,
			1e4000L, 1e-4000L, 1e-4932L, 1e-4940L, 1.18973149535723176502e4932L,
		];
		foreach (i, text; samples)
			assert(parseF80(text) == fromReal(expected[i]), "parseF80 matches x86-64 hardware long double bit-for-bit");
		immutable real first = 3.14159265358979323846L;
		immutable real second = 2.71828182845904523536L;
		assert(f80Add(fromReal(first), fromReal(second)) == fromReal(first + second), "f80Add matches x87 hardware");
		assert(f80Sub(fromReal(first), fromReal(second)) == fromReal(first - second), "f80Sub matches x87 hardware");
		assert(f80Mul(fromReal(first), fromReal(second)) == fromReal(first * second), "f80Mul matches x87 hardware");
		assert(f80Div(fromReal(first), fromReal(second)) == fromReal(first / second), "f80Div matches x87 hardware");
	}
}
