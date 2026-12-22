/// The lexer: a file's text as a token stream, trivia included, that both the parser and the editor's highlighting read (`roadmap.md` Phase 2).
///
/// It decides what each token is, following `doir.peg`'s lexical rules and their PEG ordered choice exactly: identifiers and keywords (from the tables `tools/gen_tables.py` generates), constants, comments, and `newline` as a token of its own, so a newline inside a `LongComment` is never one.
/// A `language` body (`matching_braces`) and a `SourceInfo` are single opaque tokens, since neither is made of DOIR tokens.
/// Whether a `newline` is a `Terminator` depends on the production, so the parser decides it.
///
/// Lexing reads only the text, so files can be lexed in parallel.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// auto tokens = lex("x : std.u8 = 5\n");
/// scope(exit) fp.dynarray.free(tokens);
/// assert(tokens[0].kind == TokenKind.identifier);
/// assert(tokens[1].kind == TokenKind.colon);
/// assert(text(tokens[fp.dynarray.size(tokens) - 2], "x : std.u8 = 5\n") == "\n");
/// ---
module doir.core.syntax.lexer;

static import doir.core.syntax.tables;
static import fp.dynarray;
static import fp.string;
static import fp.string.ascii;
static import fp.string.utf;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// What a token is.
enum TokenKind : ubyte {
	whitespace, /// A run of `wsc` whitespace: trivia.
	lineComment, /// `//` or `#` to the end of the line: trivia.
	longComment, /// `/* ... */`: trivia, newlines included.
	newline, /// `\n`, `\r\n` or `\r`; a `Terminator` where the grammar has `wsc`, whitespace where it has `_`.
	identifier, /// `Identifier`, `%"quoted"` included.
	keyword, /// A word of `Keywords`, which no identifier is.
	integer, /// `IntegerConstant`, optionally preceded by `-`.
	float_, /// `FloatConstant`, optionally preceded by `-`.
	string_, /// `'"' StringChar* '"'`.
	rawString, /// `RawString`.
	character, /// `'\'' StringChar '\''`.
	colon, /// `:`.
	equals, /// `=`.
	comma, /// `,`.
	leftParen, /// `(`.
	rightParen, /// `)`.
	leftBrace, /// `{`.
	rightBrace, /// `}`.
	arrow, /// `->`.
	semicolon, /// `;`, a `Terminator`.
	dot, /// `.`, path segment separator.
	sourceInfo, /// A whole `SourceInfo`, `<"file":1-2:3-4>`.
	languageBody, /// The `matching_braces` or `RawString` of a `language` block, delimiters included.
	invalid, /// A character no token starts with; parsing fails at its start.
	unterminated, /// A token that started but did not finish, `attempted` saying which; lexing failed at its end.
	end, /// The end of the text, a `Terminator`; always the last token.
}

/// A token: its kind and where it is in the text.
struct Token {
	TokenKind kind; /// What it is.
	TokenKind attempted; /// For `unterminated`, the kind it would have been; otherwise `kind`.
	uint start; /// Its byte offset.
	uint length; /// Its length in bytes.
}

/// Whether tokens of `kind` are trivia, which `wsc` skips: whitespace and comments, but not newlines.
///
/// Params:
///   kind = The diagnostic or token kind.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// assert(isTrivia(TokenKind.lineComment));
/// assert(!isTrivia(TokenKind.newline));
/// ---
bool isTrivia(TokenKind kind) {
	return kind <= TokenKind.longComment;
}

/// The text of `token` in `source`, the text it was lexed from.
///
/// Params:
///   token = The token to inspect.
///   source = The DOIR source text.
///
/// Returns: The resulting text.
/// Examples:
/// ---
/// assert(text(Token(TokenKind.identifier, TokenKind.identifier, 2, 3), "x abc") == "abc");
/// ---
const(char)[] text(Token token, const(char)[] source) {
	return source[token.start .. token.start + token.length];
}


// --- character classes -------------------------------------------------------

// The ASCII rows of the tables, one bit per class, so the common case is a single load.
private enum ubyte startBit = 1, continueBit = 2, spaceBit = 4;
private immutable ubyte[0x80] ascii = () {
	ubyte[0x80] tokenTable;
	foreach (codepoint; 0 .. 0x80) {
		immutable letter = ((codepoint | 0x20) >= 'a' && (codepoint | 0x20) <= 'z') || codepoint == '_';
		if (letter) tokenTable[codepoint] |= startBit | continueBit;
		if (codepoint >= '0' && codepoint <= '9') tokenTable[codepoint] |= continueBit;
		if (codepoint == ' ' || codepoint == '\t' || codepoint == '\v' || codepoint == '\f') tokenTable[codepoint] |= spaceBit;
	}
	return tokenTable;
}();

/// Whether code point `c` may start an identifier (`UnicodeIdentifierStart`).
///
/// Params:
///   codepoint = The Unicode code point.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// assert(isIdentifierStart('_'));
/// assert(isIdentifierStart(0x3B1));
/// assert(!isIdentifierStart('1'));
/// ---
bool isIdentifierStart(uint codepoint) {
	if (codepoint < 0x80) return (ascii[codepoint] & startBit) != 0;
	return fp.string.utf.inRanges(doir.core.syntax.tables.identifierStart[], codepoint);
}

/// Whether code point `c` may continue an identifier (`UnicodeIdentifierContinue`).
///
/// Params:
///   codepoint = The Unicode code point.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// assert(isIdentifierContinue('1'));
/// assert(!isIdentifierContinue('.'));
/// ---
bool isIdentifierContinue(uint codepoint) {
	if (codepoint < 0x80) return (ascii[codepoint] & continueBit) != 0;
	return fp.string.utf.inRanges(doir.core.syntax.tables.identifierContinue[], codepoint);
}

/// Whether code point `c` is `wsc` whitespace; newlines are not.
///
/// Params:
///   codepoint = The Unicode code point.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// assert(isWhitespace(' '));
/// assert(isWhitespace(0x2028));
/// assert(!isWhitespace('\n'));
/// ---
bool isWhitespace(uint codepoint) {
	if (codepoint < 0x80) return (ascii[codepoint] & spaceBit) != 0;
	return fp.string.utf.inRanges(doir.core.syntax.tables.whitespace[], codepoint);
}

private enum size_t failed = size_t.max;

// The code point at `i` and the index after it; an invalid byte decodes as one code point no class contains.
private uint decode(const(char)[] inputText, ref size_t i) {
	assert(i < inputText.length, "decoding past the source");
	if (inputText[i] < 0x80) return inputText[i++];
	immutable start = i;
	immutable decoded = fp.string.utf.decode(inputText, i);
	if (!decoded.valid) {
		i = start + 1;
		return uint.max;
	}
	assert(i > start + 1, "a sequence that did not advance by its length");
	assert(i <= inputText.length, "a sequence that did not advance by its length");
	assert(i - start <= 4, "a sequence that did not advance by its length");

	return decoded.codepoint;
}

private bool digitAt(const(char)[] inputText, size_t i) { return i < inputText.length && fp.string.ascii.isDigit(inputText[i]); }
private bool hexDigitAt(const(char)[] inputText, size_t i) { return i < inputText.length && fp.string.ascii.isHexDigit(inputText[i]); }
private bool octDigitAt(const(char)[] inputText, size_t i) { return i < inputText.length && inputText[i] >= '0' && inputText[i] <= '7'; }
private bool binDigitAt(const(char)[] inputText, size_t i) { return i < inputText.length && (inputText[i] == '0' || inputText[i] == '1'); }
private bool charAt(const(char)[] inputText, size_t i, char codepoint) { return i < inputText.length && inputText[i] == codepoint; }

private size_t skipHex(const(char)[] inputText, size_t i) { while (hexDigitAt(inputText, i)) ++i; return i; }

private size_t skipDecDigits(const(char)[] inputText, size_t i) {
	if (!digitAt(inputText, i)) return i;
	++i;
	for (;;) {
		if (digitAt(inputText, i)) ++i;
		else if (charAt(inputText, i, '_') && digitAt(inputText, i + 1)) i += 2;
		else return i;
	}
}

private size_t skipHexDigits(const(char)[] inputText, size_t i) {
	if (!hexDigitAt(inputText, i)) return i;
	++i;
	for (;;) {
		if (hexDigitAt(inputText, i)) ++i;
		else if (charAt(inputText, i, '_') && hexDigitAt(inputText, i + 1)) i += 2;
		else return i;
	}
}

private size_t skipOctDigits(const(char)[] inputText, size_t i) {
	if (!octDigitAt(inputText, i)) return i;
	++i;
	for (;;) {
		if (octDigitAt(inputText, i)) ++i;
		else if (charAt(inputText, i, '_') && octDigitAt(inputText, i + 1)) i += 2;
		else return i;
	}
}

private size_t skipBinDigits(const(char)[] inputText, size_t i) {
	if (!binDigitAt(inputText, i)) return i;
	++i;
	for (;;) {
		if (binDigitAt(inputText, i)) ++i;
		else if (charAt(inputText, i, '_') && binDigitAt(inputText, i + 1)) i += 2;
		else return i;
	}
}


// --- lexical rules -----------------------------------------------------------

/// `IntegerConstant <- ('0x' HexDigits) / ('0b' BinDigits) / ('0o' OctDigits) / ('0' ![0-9_]) / ([1-9] ('_'? [0-9])*)`: the index after the integer at `i`, or `size_t.max`.
///
/// Params:
///   inputText = The input source text.
///   i = The starting byte offset.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(integerEnd("0x1_F;", 0) == 5);
/// assert(integerEnd("0o17", 0) == 4);
/// assert(integerEnd("09", 0) == size_t.max);
/// assert(integerEnd("x", 0) == size_t.max);
/// ---
size_t integerEnd(const(char)[] inputText, size_t i) {
	if (fp.string.startsWith(inputText, "0x", i) && hexDigitAt(inputText, i + 2)) return skipHexDigits(inputText, i + 2);
	if (fp.string.startsWith(inputText, "0b", i) && binDigitAt(inputText, i + 2)) return skipBinDigits(inputText, i + 2);
	if (fp.string.startsWith(inputText, "0o", i) && octDigitAt(inputText, i + 2)) return skipOctDigits(inputText, i + 2);
	if (charAt(inputText, i, '0')) return (digitAt(inputText, i + 1) || charAt(inputText, i + 1, '_')) ? failed : i + 1;
	if (i < inputText.length && inputText[i] >= '1' && inputText[i] <= '9') return skipDecDigits(inputText, i);
	return failed;
}

// `[pP][-+]? DecDigits` or `[eE][-+]? DecDigits`, or `i` itself when it is absent, as `?` makes it.
private size_t exponentEnd(const(char)[] inputText, size_t i, char lower, char upper) {
	assert(i <= inputText.length, "an exponent past the source");
	if (!charAt(inputText, i, lower) && !charAt(inputText, i, upper)) return i;
	size_t j = i + 1;
	if (charAt(inputText, j, '+') || charAt(inputText, j, '-')) ++j;
	immutable end = digitAt(inputText, j) ? skipDecDigits(inputText, j) : i;
	assert(end == i || (end > j && end <= inputText.length), "an exponent with no digits");
	return end;
}

/// `FloatConstant`, hexadecimal or decimal: the index after the float at `i`, or `size_t.max`.
///
/// Params:
///   inputText = The input source text.
///   i = The starting byte offset.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(floatEnd("1_0.5e3 ", 0) == 7);
/// assert(floatEnd(".5", 0) == 2);
/// assert(floatEnd("0x1p4", 0) == 5);
/// assert(floatEnd("12", 0) == size_t.max);
/// ---
size_t floatEnd(const(char)[] inputText, size_t i) {
	if (fp.string.startsWith(inputText, "0x", i)) {
		immutable matchedEnd = i + 2;
		// `HexDigits? '.' HexDigits / HexDigits '.' HexDigits?`
		immutable lead = skipHexDigits(inputText, matchedEnd);
		if (charAt(inputText, lead, '.') && (hexDigitAt(inputText, lead + 1) || lead > matchedEnd))
			return exponentEnd(inputText, skipHexDigits(inputText, lead + 1), 'p', 'P');
		// '0x' HexDigits HexExponent
		if (lead > matchedEnd) {
			immutable endOffset = exponentEnd(inputText, lead, 'p', 'P');
			if (endOffset > lead) return endOffset;
		}
	}
	immutable lead = skipDecDigits(inputText, i);
	if (charAt(inputText, lead, '.') && (digitAt(inputText, lead + 1) || lead > i))
		return exponentEnd(inputText, skipDecDigits(inputText, lead + 1), 'e', 'E');
	if (lead > i) {
		immutable endOffset = exponentEnd(inputText, lead, 'e', 'E');
		if (endOffset > lead) return endOffset;
	}
	return failed;
}

/// `StringChar`: the index after the character or escape at `i`, or `size_t.max`.
///
/// Params:
///   inputText = The input source text.
///   i = The starting byte offset.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// assert(stringCharEnd(`\x41"`, 0) == 4);
/// assert(stringCharEnd(`"`, 0) == size_t.max);
/// assert(stringCharEnd("é", 0) == 2);
/// ---
size_t stringCharEnd(const(char)[] inputText, size_t i) {
	if (i >= inputText.length || inputText[i] == '"' || inputText[i] == '\n' || inputText[i] == '\r') return failed;
	if (inputText[i] != '\\') {
		cast(void) decode(inputText, i);
		return i;
	}
	if (i + 1 >= inputText.length) return failed;
	immutable endOffset = inputText[i + 1];
	switch (endOffset) {
		case '\'', '"', '?', '\\', '%', 'a', 'b', 'f', 'n', 'r', 't', 'v': return i + 2;
		case '0': .. case '7':
			size_t j = i + 1;
			while (j < inputText.length && inputText[j] >= '0' && inputText[j] <= '7') ++j;
			return j;
		case 'x': return hexDigitAt(inputText, i + 2) ? skipHex(inputText, i + 2) : failed;
		case 'u', 'U':
			immutable want = endOffset == 'u' ? 4 : 8;
			foreach (k; 0 .. want) {
				if (!hexDigitAt(inputText, i + 2 + k)) return failed;
			}
			return i + 2 + want;
		default: return failed;
	}
}

// `'"' StringChar* '"'` from `i`, at its opening quote: its end, or the negated position it failed at.
private size_t quotedEnd(const(char)[] inputText, size_t i, ref size_t failedAt) {
	assert(charAt(inputText, i, '"'), "a quoted string that does not open with a quote");
	size_t j = i + 1;
	for (;;) {
		immutable next = stringCharEnd(inputText, j);
		if (next == failed) break;
		assert(next > j, "a string character that did not advance");
		j = next;
	}
	if (charAt(inputText, j, '"')) return j + 1;
	failedAt = j;
	return failed;
}

// RawString: an opening run of n >= 3 quotes, closed by the first run of n quotes not followed by another.
private size_t rawStringEnd(const(char)[] inputText, size_t i) {
	assert(i < inputText.length, "a raw string past the source");
	size_t integerEndOffset = 0;
	while (charAt(inputText, i + integerEndOffset, '"')) ++integerEndOffset;
	if (integerEndOffset < 3) return failed;
	for (size_t j = i + integerEndOffset; j < inputText.length; ++j) {
		if (inputText[j] != '"') continue;
		size_t run = 0;
		while (charAt(inputText, j + run, '"')) ++run;
		assert(run >= 1, "a run of quotes past the source");
		assert(j + run <= inputText.length, "a run of quotes past the source");

		if (run >= integerEndOffset) return j + run;
		j += run - 1;
	}
	return failed;
}

// SourceInfo from `i`, at its `<`: its end, or `failed` with `failedAt` set to where it stopped.
private size_t sourceInfoEnd(const(char)[] inputText, size_t i, ref size_t failedAt) {
	size_t probeOffset = failed;
	if (charAt(inputText, i + 1, '"')) {
		size_t j = i + 2;
		while (j < inputText.length && inputText[j] != '"') ++j;
		if (fp.string.startsWith(inputText, "\":", j)) probeOffset = j + 2;
	}
	if (probeOffset == failed) {
		size_t j = i + 1;
		while (j < inputText.length && inputText[j] != ':') ++j;
		if (j >= inputText.length) {
			failedAt = j;
			return failed;
		}
		probeOffset = j + 1;
	}
	foreach (part; 0 .. 2) {
		immutable first = integerEnd(inputText, probeOffset);
		if (first == failed) {
			failedAt = probeOffset;
			return failed;
		}
		probeOffset = first;
		if (charAt(inputText, probeOffset, '-')) {
			immutable second = integerEnd(inputText, probeOffset + 1);
			if (second != failed) probeOffset = second;
		}
		immutable want = part == 0 ? ':' : '>';
		if (!charAt(inputText, probeOffset, want)) {
			failedAt = probeOffset;
			return failed;
		}
		++probeOffset;
	}
	assert(probeOffset > i, "source info that does not end at its `>`");
	assert(probeOffset <= inputText.length, "source info that does not end at its `>`");
	assert(inputText[probeOffset - 1] == '>', "source info that does not end at its `>`");

	return probeOffset;
}

// `matching_braces` from `i`, at its `{`; braces inside it count whatever surrounds them.
private size_t matchingBracesEnd(const(char)[] inputText, size_t i) {
	assert(charAt(inputText, i, '{'), "matching braces from something that is not a `{`");
	size_t depth = 0;
	foreach (j; i .. inputText.length) {
		if (inputText[j] == '{') ++depth;
		else if (inputText[j] == '}' && --depth == 0) return j + 1;
		assert(depth > 0, "a brace count that fell to zero without closing");
	}
	return failed;
}

// The end of the identifier characters from `i`, whose first qualifies.
private size_t wordEnd(const(char)[] inputText, size_t i) {
	immutable start = i;
	cast(void) decode(inputText, i);
	assert(i > start, "a word of no characters");
	while (i < inputText.length) {
		immutable braceDepth = inputText[i];
		if (braceDepth < 0x80) {
			if (!(ascii[braceDepth] & continueBit)) break;
			++i;
			continue;
		}
		size_t j = i;
		if (!isIdentifierContinue(decode(inputText, j))) break;
		i = j;
	}
	return i;
}

// `Keywords`: a whole word, which no identifier character follows.
private bool isKeyword(const(char)[] word) {
	foreach (k; doir.core.syntax.tables.keywords) {
		if (word == k) return true;
	}
	return false;
}


// --- lexing ------------------------------------------------------------------

/// Whether `lex` emits trivia tokens.
/// The parser needs none, since trivia is the gap between the tokens around it; highlighting asks for them.
enum Trivia : bool {
	skip = false, /// Whitespace and comments are left out; an unclosed `/*` is still an `unterminated` token.
	keep = true, /// Every byte belongs to a token.
}

// About one token per this many bytes of DOIR without trivia, as `standard.doir` measures: the first guess at the array's size.
private enum size_t bytesPerToken = 6;

/// A position in a text being lexed one token at a time, for a scan that needs each token only once; `lex` stores what `next` hands out.
struct Cursor {
	const(char)[] source; /// The text.
	size_t at; /// The byte offset of the next token.
	int language; /// `language` _ string _ (`{` / `"""`) state: 1 after keyword, 2 after name, so next `{` or `"""` opens a body.
}

// End of a float or integer starting at `digits` (token at `start`); returns `start + 1` as `invalid` otherwise.
pragma(inline, true)
private size_t numberEnd(const(char)[] source, size_t start, size_t digits, ref TokenKind kind) {
	immutable floatEndOffset = floatEnd(source, digits);
	if (floatEndOffset != failed) {
		kind = TokenKind.float_;
		return floatEndOffset;
	}
	immutable integerEndOffset = integerEnd(source, digits);
	if (integerEndOffset == failed) return start + 1;
	kind = TokenKind.integer;
	return integerEndOffset;
}

// The end of the string, raw string or character at `i`, setting `kind`, and `unterminated` if it does not close.
pragma(inline, true)
private size_t quotedTokenEnd(const(char)[] source, size_t i, ref TokenKind kind, ref bool unterminated) {
	if (source[i] == '"') {
		immutable raw = rawStringEnd(source, i);
		if (raw != failed) {
			kind = TokenKind.rawString;
			return raw;
		}
		kind = TokenKind.string_;
		size_t at;
		immutable endOffset = quotedEnd(source, i, at);
		if (endOffset != failed) return endOffset;
		unterminated = true;
		return at;
	}
	kind = TokenKind.character;
	immutable endOffset = stringCharEnd(source, i + 1);
	if (endOffset != failed && charAt(source, endOffset, '\'')) return endOffset + 1;
	unterminated = true;
	return endOffset == failed ? i + 1 : endOffset;
}

// The end of the token at `i` that no ASCII rule took, setting `kind`: Unicode whitespace, a keyword, an identifier, or one character left `invalid`.
pragma(inline, true)
private size_t wordOrSpaceEnd(const(char)[] source, size_t i, ref TokenKind kind) {
	size_t j = i;
	immutable codepoint = decode(source, j);
	if (isWhitespace(codepoint)) {
		kind = TokenKind.whitespace;
		while (j < source.length) {
			size_t k = j;
			if (!isWhitespace(decode(source, k))) break;
			j = k;
		}
		return j;
	}
	if (!isIdentifierStart(codepoint)) return j;
	immutable end = wordEnd(source, i);
	// Keywords are 4 to 8 bytes; anything else is an identifier without comparing.
	if (end - i >= 4 && end - i <= 8 && isKeyword(source[i .. end])) {
		kind = TokenKind.keyword;
		return end;
	}
	kind = TokenKind.identifier;
	return end;
}

private size_t slashTokenEnd(const(char)[] source, size_t i, ref TokenKind kind, ref bool unterminated) {
	if (charAt(source, i + 1, '/')) {
		kind = TokenKind.lineComment;
		while (i < source.length && source[i] != '\n' && source[i] != '\r') ++i;
		return i;
	}
	if (charAt(source, i + 1, '*')) {
		kind = TokenKind.longComment;
		i += 2;
		size_t depth = 1;
		while (i < source.length && depth > 0) {
			if (fp.string.startsWith(source, "/*", i)) { ++depth; i += 2; }
			else if (fp.string.startsWith(source, "*/", i)) { --depth; i += 2; }
			else ++i;
		}
		if (depth == 0) return i;
		unterminated = true;
		return i;
	}
	return wordOrSpaceEnd(source, i, kind);
}

pragma(inline, true)
private TokenKind singleCharKind(char character) {
	switch (character) {
		case ':': return TokenKind.colon;
		case '=': return TokenKind.equals;
		case ',': return TokenKind.comma;
		case '(': return TokenKind.leftParen;
		case ')': return TokenKind.rightParen;
		case '}': return TokenKind.rightBrace;
		case ';': return TokenKind.semicolon;
		default: return TokenKind.invalid;
	}
}

pragma(inline, true)
private size_t percentTokenEnd(const(char)[] source, size_t i, ref TokenKind kind) {
	kind = TokenKind.identifier;
	size_t at;
	immutable quoted = charAt(source, i + 1, '"') ? quotedEnd(source, i + 1, at) : failed;
	if (quoted != failed) return quoted;
	return wordEnd(source, i);
}

pragma(inline, true)
private size_t languageBodyEnd(const(char)[] source, size_t i, ref TokenKind kind, ref bool unterminated) {
	kind = TokenKind.languageBody;
	immutable endOffset = source[i] == '{' ? matchingBracesEnd(source, i) : rawStringEnd(source, i);
	if (endOffset != failed) return endOffset;
	unterminated = true;
	return source.length;
}

pragma(inline, true)
private size_t sourceInfoTokenEnd(const(char)[] source, size_t i, ref TokenKind kind, ref bool unterminated) {
	kind = TokenKind.sourceInfo;
	size_t at;
	immutable end = sourceInfoEnd(source, i, at);
	if (end != failed) return end;
	unterminated = true;
	return at;
}

/// The token at `cursor.at`, trivia included, advancing past it; `cursor.at` must be below the text's length.
/// It cannot fail.
///
/// Params:
///   cursor = The lexer cursor to advance.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// auto cursor = Cursor("a -> b");
/// assert(next(cursor).kind == TokenKind.identifier);
/// assert(next(cursor).kind == TokenKind.whitespace);
/// assert(next(cursor).kind == TokenKind.arrow);
/// assert(cursor.at == 4);
/// ---
pragma(inline, true)
Token next(ref Cursor cursor) @trusted {
	const source = cursor.source;
	int language = cursor.language;
	size_t i = cursor.at;
	assert(i < source.length, "lexing past the end of the source");
	immutable start = i;
	TokenKind kind = TokenKind.invalid, attempted;
	bool unterminated = false;
	immutable codepoint = source[i];

	switch (codepoint) {
		case ' ', '\t':
			kind = TokenKind.whitespace;
			while (i < source.length && (source[i] == ' ' || source[i] == '\t')) ++i;
			break;
		case '\n', '\r':
			kind = TokenKind.newline;
			immutable isCrlf = codepoint == '\r' && charAt(source, i + 1, '\n');
			i += isCrlf ? 2 : 1;
			break;
		case '#':
			kind = TokenKind.lineComment;
			while (i < source.length && source[i] != '\n' && source[i] != '\r') ++i;
			break;
		case '/':
			i = slashTokenEnd(source, i, kind, unterminated);
			break;
		case '{':
			if (language == 2) i = languageBodyEnd(source, i, kind, unterminated);
			else { kind = TokenKind.leftBrace; ++i; }
			break;
		case ':', '=', ',', '(', ')', '}', ';':
			kind = singleCharKind(codepoint);
			++i;
			break;
		case '-':
			if (charAt(source, i + 1, '>')) { kind = TokenKind.arrow; i += 2; }
			else if (digitAt(source, i + 1) || charAt(source, i + 1, '.')) i = numberEnd(source, i, i + 1, kind);
			else i = wordOrSpaceEnd(source, i, kind);
			break;
		case '<':
			i = sourceInfoTokenEnd(source, i, kind, unterminated);
			break;
		case '.':
			if (digitAt(source, i + 1)) i = numberEnd(source, i, i, kind);
			else { kind = TokenKind.dot; ++i; }
			break;
		case '0': .. case '9':
			i = numberEnd(source, i, i, kind);
			break;
		case '"', '\'':
			if (language == 2 && fp.string.startsWith(source, `"""`, i)) i = languageBodyEnd(source, i, kind, unterminated);
			else i = quotedTokenEnd(source, i, kind, unterminated);
			break;
		case '%':
			i = percentTokenEnd(source, i, kind);
			break;
		default: i = wordOrSpaceEnd(source, i, kind); break;
	}

	assert(i > start, "token must consume at least one byte");
	assert(i <= source.length, "token must not run past the source");
	attempted = kind;
	if (unterminated) kind = TokenKind.unterminated;

	if (kind == TokenKind.keyword && source[start .. i] == "language") language = 1;
	else if (kind == TokenKind.string_ && language == 1) language = 2;
	else if (!isTrivia(kind) && kind != TokenKind.newline) language = 0;
	cursor.at = i;
	cursor.language = language;
	return Token(kind, attempted, cast(uint) start, cast(uint) (i - start));
}

/// Lexes `source` into a new fp dynarray of tokens in order, ending with one `end` token; with `Trivia.keep` they cover every byte.
/// A character no rule matches becomes an `invalid` token, and a token that does not finish an `unterminated` one, so lexing always reaches the end.
///
/// Returns null if allocation fails.
///
/// Params:
///   source = The DOIR source text.
///   trivia = Whether to keep or skip trivia tokens.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import fp.dynarray;
/// auto tokens = lex("a /* x */ -> b", Trivia.keep);
/// scope(exit) fp.dynarray.free(tokens);
/// assert(tokens[2].kind == TokenKind.longComment);
/// assert(tokens[4].kind == TokenKind.arrow);
/// auto bare = lex("a /* x */ -> b");
/// scope(exit) fp.dynarray.free(bare);
/// assert(bare[1].kind == TokenKind.arrow);
/// assert(fp.dynarray.size(bare) == 4);
/// ---
fp.dynarray.DynamicArray!Token lex(const(char)[] source, Trivia trivia = Trivia.skip) @trusted {
	if (source.length >= uint.max) return fp.dynarray.DynamicArray!Token.init;
	fp.dynarray.DynamicArray!Token out_;
	if (!fp.dynarray.reserve(out_, source.length / bytesPerToken + 16)) return fp.dynarray.DynamicArray!Token.init;
	auto cursor = Cursor(source);
	while (cursor.at < source.length) {
		immutable tokenTable = next(cursor);
		if ((trivia || !isTrivia(tokenTable.kind)) && !fp.dynarray.pushBack(out_, tokenTable)) {
			fp.dynarray.free(out_);
			return fp.dynarray.DynamicArray!Token.init;
		}
	}
	if (fp.dynarray.pushBack(out_, Token(TokenKind.end, TokenKind.end, cast(uint) source.length, 0))) return out_;
	fp.dynarray.free(out_);
	return fp.dynarray.DynamicArray!Token.init;
}


version(unittest) {

	// The kinds of `source`'s tokens, trivia left out, `end` included; lexing without trivia must give the same tokens.
	private bool kindsAre(const(char)[] source, const(TokenKind)[] expected...) {
		auto all = lex(source, Trivia.keep), bare = lex(source);
		scope(exit) { fp.dynarray.free(all); fp.dynarray.free(bare); }
		size_t integerEndOffset = 0;
		foreach (tokenTable; fp.dynarray.slice(all)) {
			if (isTrivia(tokenTable.kind)) continue;
			if (integerEndOffset >= expected.length || expected[integerEndOffset] != tokenTable.kind || integerEndOffset >= fp.dynarray.size(bare) || bare[integerEndOffset] != tokenTable) return false;
			++integerEndOffset;
		}
		return integerEndOffset == expected.length && fp.dynarray.size(bare) == integerEndOffset;
	}
}

@system unittest { // the ASCII fast paths classify as the generated tables do
	foreach (uint codepoint; 0 .. 0x80) {
		assert(isIdentifierStart(codepoint) == fp.string.utf.inRanges(doir.core.syntax.tables.identifierStart[], codepoint), "isIdentifierStart(c) == fp.string.utf.inRanges(doir.core.synt...");

		assert(isIdentifierContinue(codepoint) == fp.string.utf.inRanges(doir.core.syntax.tables.identifierContinue[], codepoint), "isIdentifierContinue(c) == fp.string.utf.inRanges(doir.core.s...");

		assert(isWhitespace(codepoint) == fp.string.utf.inRanges(doir.core.syntax.tables.whitespace[], codepoint), "isWhitespace(c) == fp.string.utf.inRanges(doir.core.syntax.ta...");

	}
}

@system unittest { // tokens cover the text, and follow the grammar's ordered choices
	with (TokenKind) {
		assert(kindsAre("x : std.u8 = 5\n", identifier, colon, identifier, dot, identifier, equals, integer, newline, end), "kindsAre(\"x : std.u8 = 5\\n\", identifier, colon, identifier, dot, identifier...)");

		assert(kindsAre("a;b\r\nc\rd", identifier, semicolon, identifier, newline, identifier, newline, identifier, end), "kindsAre(\"a;b\\r\\nc\\rd\", identifier, semicolon, identifie...");


		// Numbers: floats first, then integers, each rule possessive as PEG is.
		assert(kindsAre("1.5 .5 1. 0x1.8p3 0x1p4 1e5 1_0.2_5e1_0", float_, float_, float_, float_, float_, float_, float_, end), "kindsAre(\"1.5 .5 1. 0x1.8p3 0x1p4 1e5 1_0.2_5e1_0\"...)");

		assert(kindsAre("0x1_F 0b1_01 0o1_7 0 4_2", integer, integer, integer, integer, integer, end), "kindsAre(\"0x1_F 0b1_01 0o1_7 0 4_2\"...)");

		assert(kindsAre("-1.5 -.5 -1. -0x1.8p3 -0x1p4 -1e5", float_, float_, float_, float_, float_, float_, end), "kindsAre(\"-1.5 -.5 -1. -0x1.8p3 -0x1p4 -1e5\", float_, float...");

		assert(kindsAre("-0x1F -0b101 -0o17 -42", integer, integer, integer, integer, end), "kindsAre(\"-0x1F -0b101 -0o17 -42\", integer, integer, integer...");

		assert(kindsAre("09", invalid, integer, end), "kindsAre(\"09\", invalid, integer, end)"); // C-style leading zero rejected
		assert(kindsAre("010", invalid, integer, end), "kindsAre(\"010\", invalid, integer, end)");
		assert(kindsAre("1e", integer, identifier, end), "kindsAre(\"1e\", integer, identifier, end)"); // an exponent needs digits
		assert(kindsAre("0x", integer, identifier, end), "kindsAre(\"0x\", integer, identifier, end)");

		assert(kindsAre(".", dot, end), "kindsAre(\".\", dot, end)");

		assert(kindsAre("- 5", invalid, integer, end), "kindsAre(\"- 5\", invalid, integer, end)"); // the sign must touch its number
		assert(kindsAre("-.", invalid, dot, end), "kindsAre(\"-.\", invalid, dot, end)");

		assert(kindsAre("->", arrow, end), "kindsAre(\"->\", arrow, end)");


		// Strings: a raw string first, then a quoted one; `""""""` with no close is two empty strings and a third.
		assert(kindsAre(`"a\n\x41" 'c' '\'' """r"aw"""`, string_, character, character, rawString, end), "kindsAre(`\"a\\n\\x41\" 'c' '\\'' \"\"\"r\"aw\"\"\"`, string_...");

		assert(kindsAre(`""""""`, string_, string_, string_, end), "kindsAre(`\"\"\"\"\"\"`, string_, string_, string_, end)");

		assert(kindsAre("\"abc\nx", unterminated, newline, identifier, end), "kindsAre(\"\\\"abc\\nx\", unterminated, newline, identifier, ...");

		assert(kindsAre("\"abc\rx", unterminated, newline, identifier, end), "kindsAre(\"\\\"abc\\rx\", unterminated, newline, identifier, ...");
		assert(kindsAre("\"abc\r\nx", unterminated, newline, identifier, end), "kindsAre(\"\\\"abc\\r\\nx\", unterminated, newline, identifie..."); // a lone `\r` breaks a line too
		assert(kindsAre(`"\101\0"`, string_, end), "kindsAre(`\"\\101\\0\"`, string_, end)");

		assert(kindsAre(`"\q"`, unterminated, invalid, identifier, unterminated, end), "kindsAre(`\"\\q\"`, unterminated, invalid, identifier, unterm..."); // no such escape
		assert(kindsAre(`'ab'`, unterminated, identifier, unterminated, end), "kindsAre(`'ab'`, unterminated, identifier, unterminated, end)");


		// Identifiers: single segments separated by `.`, keywords are whole words, `%` starts one or quotes it.
		assert(kindsAre("std.types.pointer a. %1 %\"any text\" %", identifier, dot, identifier, dot, identifier, identifier, dot, identifier, identifier, identifier, end), "kindsAre(\"std.types.pointer a. %1 %\\\"any text\\\" %\"...)");

		assert(kindsAre("export internal exported tail.x deduced type", keyword, keyword, identifier, keyword, dot, identifier, keyword, identifier, end), "kindsAre(\"export internal exported tail.x deduced type\"...)");

		assert(kindsAre("αβ _x a.β", identifier, identifier, identifier, dot, identifier, end), "kindsAre(\"αβ _x a.β\"...)");

		assert(kindsAre("\xFF", invalid, end), "kindsAre(\"\\xFF\", invalid, end)"); // invalid UTF-8 is one code point no class contains

		// Comments: long comments nest and swallow their newlines; line comments stop at `\n` or `\r`.
		assert(kindsAre("a /* outer /* inner */ \n */ b // c\r\nd # e", identifier, identifier, newline, identifier, end), "nested long comments and line comments");

		assert(kindsAre("a // c\rd", identifier, newline, identifier, end), "kindsAre(\"a // c\\rd\", identifier, newline, identifier, end)");

		assert(kindsAre("/* open", unterminated, end), "kindsAre(\"/* open\", unterminated, end)");
		assert(kindsAre("/* outer /* inner */", unterminated, end), "unclosed nested comment");


		// Opaque tokens.
		assert(kindsAre(`x : T = 1 <"f.doir":1-2:3-4>`, identifier, colon, identifier, equals, integer, sourceInfo, end), "kindsAre(`x : T = 1 <\"f.doir\":1-2:3-4>`, identifier, colon,...");

		assert(kindsAre("x : T <f:1:2>", identifier, colon, identifier, sourceInfo, end), "kindsAre(\"x : T <f:1:2>\", identifier, colon, identifier, so...");

		assert(kindsAre("x : T <f:1:", identifier, colon, identifier, unterminated, end), "kindsAre(\"x : T <f:1:\", identifier, colon, identifier, unte...");

		assert(kindsAre("<f", unterminated, end), "kindsAre(\"<f\", unterminated, end)");

		assert(kindsAre("<f:1x", unterminated, identifier, end), "kindsAre(\"<f:1x\", unterminated, identifier, end)");

		assert(kindsAre("language \"c\" { open", keyword, string_, unterminated, end), "kindsAre(\"language \\\"c\\\" { open\", keyword, string_, unt...");

		assert(kindsAre("language \"c\" /* */ {int f() { \"}\" }\n}", keyword, string_, languageBody, newline, rightBrace, end), "kindsAre(\"language \\\"c\\\" /* */ {int f() { \\\"}\\\" }\\n..."); // a brace in foreign code counts even inside its strings
		assert(kindsAre("language \"c\" { if (a) { b; } }\nx", keyword, string_, languageBody, newline, identifier, end), "kindsAre(\"language \\\"c\\\" { if (a) { b; } }\\nx\", keywor...");
		assert(kindsAre("language \"c\" \"\"\"int f() { return '}'; }\"\"\"\nx", keyword, string_, languageBody, newline, identifier, end), "raw-delimited language block");
		assert(kindsAre("language \"c\" \"\"\"unclosed", keyword, string_, unterminated, end), "unterminated raw language block");

		assert(kindsAre("{ }", leftBrace, rightBrace, end), "kindsAre(\"{ }\", leftBrace, rightBrace, end)");

		assert(kindsAre("@", invalid, end), "kindsAre(\"@\", invalid, end)");

	}

	// Unicode whitespace is trivia, and U+2028 is not a newline.
	auto tokens = lex("a\xE2\x80\xA8\xE3\x80\x80b", Trivia.keep);
	scope(exit) fp.dynarray.free(tokens);
	assert(fp.dynarray.size(tokens) == 4, "fp.dynarray.size(tokens) == 4");
	assert(tokens[1].kind == TokenKind.whitespace, "tokens[1].kind == TokenKind.whitespace");
	assert(tokens[1].length == 6, "tokens[1].length == 6");


	// Input denser than the first guess grows the array: a token per byte.
	char[1000] dense = ';';
	auto many = lex(dense[]);
	scope(exit) fp.dynarray.free(many);
	assert(fp.dynarray.size(many) == dense.length + 1, "fp.dynarray.size(many) == dense.length + 1");
	assert(many[999].kind == TokenKind.semicolon, "many[999].kind == TokenKind.semicolon");
	assert(many[999].start == 999, "many[999].start == 999");


	// A refused allocation while growing frees what was lexed and returns null.
	auto previous = fp.testing.limitAllocations(1);
	assert(lex(dense[]).isNull, "lex(dense[]).isNull");

	fp.testing.restoreAllocator(previous);

	// Every byte belongs to exactly one token, in order.
	static immutable source = "x : (a: T, b: deduced type) -> U = {\n\t_ : _ = tail f(a, b) <g:1:1>; # c\n}\n";
	auto all = lex(source, Trivia.keep);
	scope(exit) fp.dynarray.free(all);
	size_t at = 0;
	foreach (tokenTable; fp.dynarray.slice(all)) {
		assert(tokenTable.start == at, "t.start == at");

		at += tokenTable.length;
	}
	assert(at == source.length, "at == source.length");

}
