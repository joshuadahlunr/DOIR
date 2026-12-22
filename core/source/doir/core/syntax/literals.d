/// String and identifier literal decoding for `doir.core.syntax.parser`.
module doir.core.syntax.literals;

static import doir.core.strings;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;
static import fp.string.utf;

@nogc nothrow:


// --- literals ----------------------------------------------------------------

/// The decoded result of one `StringChar` escape or character.
package(doir) struct DecodedChar {
	uint value; /// The decoded code point or byte value.
	bool isByte; /// True for `\x` and octal byte escapes.
	bool overflow; /// True when the escape exceeded the valid range.
}

/// Decodes one `StringChar` at `text[index]`.
package(doir) DecodedChar stringChar(const(char)[] text, ref size_t index) {
	if (text[index] != '\\') {
		return DecodedChar(fp.string.utf.decode(text, index).codepoint, false, false);
	}
	assert(index + 1 < text.length, "a lone backslash ends the content, which the lexer never matches");
	immutable escape = text[index + 1];
	index += 2;
	switch (escape) {
		case 'a': return DecodedChar(7, false, false);
		case 'b': return DecodedChar(8, false, false);
		case 'f': return DecodedChar(12, false, false);
		case 'n': return DecodedChar(10, false, false);
		case 'r': return DecodedChar(13, false, false);
		case 't': return DecodedChar(9, false, false);
		case 'v': return DecodedChar(11, false, false);
		case 'x':
		case '0': .. case '7':
			immutable base = escape == 'x' ? 16 : 8;
			if (escape != 'x') --index;
			ulong value = 0;
			bool overflow = false;
			while (index < text.length && (base == 16 ? fp.string.ascii.isHexDigit(text[index]) : (text[index] >= '0' && text[index] <= '7'))) {
				value = value * base + fp.string.numbers.hexDigitValue(text[index++]);
				if (value > 0x10_FFFF) overflow = true;
			}
			return DecodedChar(cast(uint) value, true, overflow);
		case 'u', 'U':
			immutable count = escape == 'u' ? 4 : 8;
			uint codepoint = 0;
			foreach (k; 0 .. count) codepoint = codepoint * 16 + fp.string.numbers.hexDigitValue(text[index++]);
			immutable overflow = codepoint > 0x10_FFFF || (codepoint >= 0xD800 && codepoint <= 0xDFFF);
			return DecodedChar(codepoint, false, overflow);
		default: return DecodedChar(escape, false, false); // ' " ? \ %
	}
}

/// The outcome of decoding a string literal's body.
package(doir) struct DecodedString {
	string error; /// The `V-Literal` error message, or null on success.
	bool refused; /// True if appending to the output string failed due to allocation refusal.
}

/// Decodes `content`, the `StringChar`s between a string literal's quotes, appending the UTF-8 it spells to `*out_` unless `out_` is null; `doir.printer` asserts its escaping against it.
///
/// Params:
///   content = The raw characters between a string literal's quotes.
///   out_ = Optional output string to append decoded UTF-8 bytes to.
///
/// Returns: A `DecodedString` holding any `V-Literal` error or allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// fp.string.String decoded;
/// scope(exit) fp.string.free(decoded);
/// immutable ok = decodeString(`a\x41\n`, &decoded);
/// assert(ok.error is null);
/// assert(!ok.refused);
/// assert(fp.string.slice(decoded) == "aA\n");
/// assert(decodeString(`\xFF`, null).error is null);
/// assert(decodeString(`\xFFFF`, null).error !is null);
/// assert(decodeString(`\U00110000`, null).error !is null);
/// ---
package(doir) DecodedString decodeString(const(char)[] content, fp.string.String* out_) {
	size_t index = 0;
	while (index < content.length) {
		immutable start = index;
		immutable decoded = stringChar(content, index);
		if (decoded.overflow || (decoded.isByte && decoded.value > 0xFF)) return DecodedString("V-Literal: an escape in a string must be a byte or a Unicode scalar value", false);
		if (out_ is null) continue;
		bool appended;
		if (content[start] != '\\') appended = fp.string.concatenate(*out_, content[start .. index]);
		else if (decoded.isByte || decoded.value < 0x80) appended = fp.string.append(*out_, cast(char) decoded.value);
		else appended = fp.string.utf.append(*out_, decoded.value) == fp.string.utf.EncodeError.none;
		if (!appended) return DecodedString(null, true);
	}
	return DecodedString(null, false);
}

/// The parsed magnitude of an integer literal and whether it overflowed.
package(doir) struct ParsedInteger {
	ulong value; /// The parsed magnitude (ignoring any leading `-`).
	bool overflow; /// True when the value needs more than 64 bits (or 63 for negative).
}

/// Parses an integer literal's magnitude (`0x`, `0b`, `0o`, or decimal, ignoring `_` digit separators), flagging overflow when it does not fit in 64 bits (or 63 for negative).
package(doir) ParsedInteger integerValue(const(char)[] text) {
	immutable negative = text.length > 0 && text[0] == '-';
	size_t index = negative ? 1 : 0;
	uint base = 10;
	if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'x') { base = 16; index += 2; }
	else if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'b') { base = 2; index += 2; }
	else if (text.length - index > 2 && text[index] == '0' && text[index + 1] == 'o') { base = 8; index += 2; }
	ulong value = 0;
	bool overflow = false;
	for (; index < text.length; ++index) {
		if (text[index] == '_') continue;
		immutable digit = fp.string.numbers.hexDigitValue(text[index]);
		if (value > (ulong.max - digit) / base) overflow = true;
		value = value * base + digit;
	}
	if (negative && value > (ulong(1) << 63)) overflow = true;
	return ParsedInteger(value, overflow);
}

/// Copies `spelled` into `out_` omitting `_` digit separators, returning true on success or false on refusal.
package(doir) bool stripNumericUnderscores(const(char)[] spelled, ref fp.string.String out_) {
	foreach (character; spelled) {
		if (character == '_') continue;
		if (!fp.string.append(out_, character)) return false;
	}
	return true;
}

/// Returns the inner text of a raw string literal token without its delimiters.
package(doir) const(char)[] rawContent(const(char)[] text) {
	size_t count = 0;
	while (text[count] == '"') ++count;
	return text[count .. $ - count];
}


/// The interned name an identifier spells: `%"text"` names `text`, its escapes decoded (spec Part I); any other spells itself.
///
/// Returns `refused` if allocation fails, leaving `strings` as it was.
///
/// Params:
///   spelled = The `spelled` argument.
///   strings = The interned string table.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import doir.core.strings;
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// assert(internSpelling(`%"a b"`, strings) == doir.core.strings.intern(strings, "a b"));
/// assert(doir.core.strings.text(strings, internSpelling("std.u8", strings)) == "std.u8");
/// ---
doir.core.strings.StringId internSpelling(const(char)[] spelled, ref doir.core.strings.Strings strings) {
	if (fp.string.find(spelled, "%\"") == fp.pointer.notFound)
		return doir.core.strings.intern(strings, spelled);
	if (spelled.length >= 3 && spelled[0] == '%' && spelled[1] == '"' && spelled[$ - 1] == '"') {
		size_t scan = 2;
		bool singleQuoted = true;
		while (scan + 1 < spelled.length) {
			if (spelled[scan] == '"') { singleQuoted = false; break; }
			scan += spelled[scan] == '\\' ? 2 : 1;
		}
		if (singleQuoted) {
			fp.string.String decoded;
			scope(exit) fp.string.free(decoded);
			if (decodeString(spelled[2 .. $ - 1], &decoded).refused) return doir.core.strings.refused;
			return doir.core.strings.intern(strings, fp.string.slice(decoded));
		}
	}
	fp.string.String joined;
	scope(exit) fp.string.free(joined);
	size_t i = 0;
	while (i < spelled.length) {
		if (i + 1 < spelled.length && spelled[i] == '%' && spelled[i + 1] == '"') {
			size_t close = i + 2;
			while (close < spelled.length && spelled[close] != '"')
				close += spelled[close] == '\\' ? 2 : 1;
			if (close >= spelled.length || decodeString(spelled[i + 2 .. close], &joined).refused)
				return doir.core.strings.refused;
			i = close + 1;
		} else {
			if (!fp.string.append(joined, spelled[i++])) return doir.core.strings.refused;
		}
	}
	return doir.core.strings.intern(strings, fp.string.slice(joined));
}


