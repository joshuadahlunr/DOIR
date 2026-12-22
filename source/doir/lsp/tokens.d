/// Semantic tokens for the language server (`roadmap.md` Phase 3): highlighting from the lexer's tokens, not the store, since trivia never becomes entities.
/// Text is lexed as it is encoded, one token at a time, so highlighting a range costs that range and keeps no token array.
///
/// An identifier's type comes from its neighbours: a declaration's name is followed by `:`, a type follows `:` or `->`, and a call's callee is followed by `(`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import doir.lsp.positions;
/// fp.dynarray.DynamicArray!uint data;
/// scope(exit) fp.dynarray.free(data);
/// assert(encode("x : T = 1\n", doir.lsp.positions.Encoding.utf16, 0, 0, 0, size_t.max, data));
/// // x, `:`, T, `=`, 1: five tokens of five integers each
/// assert(fp.dynarray.size(data) == 25);
/// assert(data[3] == Type.variable);
/// assert(data[4] == Modifier.declaration);
/// assert(data[5 * 2 + 3] == Type.type);
/// assert(data[5 * 4 + 3] == Type.number);
/// ---
module doir.lsp.tokens;

static import doir.core.syntax.lexer;
static import doir.lsp.positions;
static import fp.dynarray;
static import fp.pointer;
static import fp.string.utf;

@nogc nothrow:


/// The token types the server's legend lists, in this order.
enum Type : uint { keyword, variable, type, function_, string_, number, comment, operator, macro_ }

/// The legend's names for `Type`, as LSP's predefined types spell them.
static immutable string[9] typeNames = ["keyword", "variable", "type", "function", "string", "number", "comment", "operator", "macro"];

/// The token modifiers, as bits.
enum Modifier : uint { declaration = 1 }

/// The legend's names for `Modifier`'s bits, in bit order.
static immutable string[1] modifierNames = ["declaration"];

// Where encoding has reached in its text: a byte offset, and the line and character it is at in the file.
private struct Place {
	size_t at, line, character;
}

private void advance(const(char)[] text, doir.lsp.positions.Encoding encoding, ref Place previous, size_t to) {
	for (size_t i = previous.at; i < to; ++i) {
		immutable character = text[i];
		if (character == '\r') {
			if (i + 1 < to && text[i + 1] == '\n') ++i;
			++previous.line;
			previous.character = 0;
		} else if (character == '\n') {
			++previous.line;
			previous.character = 0;
		} else if (encoding == doir.lsp.positions.Encoding.utf8) ++previous.character;
		else previous.character += fp.string.utf.utf16Units(character);
	}
	previous.at = to;
}

private struct Encoder {
	const(char)[] text;
	doir.lsp.positions.Encoding encoding;
	size_t start, end;
	Place place;
	size_t lastLine, lastCharacter;
	fp.dynarray.DynamicArray!uint* data;
	bool refused;
}

// Appends `token` as `type`, a line at a time, if it reaches into the requested range.
private void emit(ref Encoder entity, doir.core.syntax.lexer.Token token, uint type, uint modifiers) {
	immutable from = token.start, to = token.start + token.length;
	if (to <= entity.start || from >= entity.end || entity.refused) return;
	advance(entity.text, entity.encoding, entity.place, from);
	while (entity.place.at < to) {
		size_t lineEnd = entity.place.at;
		while (lineEnd < to && entity.text[lineEnd] != '\n' && entity.text[lineEnd] != '\r') ++lineEnd;
		Place end = entity.place;
		advance(entity.text, entity.encoding, end, lineEnd);
		immutable length = end.character - entity.place.character;
		if (length) {
			immutable deltaLine = entity.place.line - entity.lastLine;
			immutable deltaStart = deltaLine ? entity.place.character : entity.place.character - entity.lastCharacter;
			uint[5] five = [cast(uint) deltaLine, cast(uint) deltaStart, cast(uint) length, type, modifiers];
			if (!fp.dynarray.concatenate(*entity.data, five[])) {
				entity.refused = true;
				return;
			}
			entity.lastLine = entity.place.line;
			entity.lastCharacter = entity.place.character;
		}
		entity.place = end;
		if (lineEnd < to) {
			immutable isCrlf = entity.text[lineEnd] == '\r' && lineEnd + 1 < to && entity.text[lineEnd + 1] == '\n';
			advance(entity.text, entity.encoding, entity.place, lineEnd + (isCrlf ? 2 : 1));
		}
	}
}

// The type a token that is not an identifier shows as, or uint.max for none.
private uint typeOf(doir.core.syntax.lexer.TokenKind kind) {
	final switch (kind) with (doir.core.syntax.lexer.TokenKind) {
		case keyword: return Type.keyword;
		case integer, float_: return Type.number;
		case string_, rawString, character, languageBody: return Type.string_;
		case lineComment, longComment: return Type.comment;
		case colon, equals, comma, arrow: return Type.operator;
		case sourceInfo: return Type.macro_;
		case identifier, dot, whitespace, newline, leftParen, rightParen, leftBrace, rightBrace, semicolon, invalid, unterminated, end: return uint.max;
	}
}

/// Appends to `data` the semantic tokens of `text` that reach into bytes `start` to `end`, as LSP's five integers each, relative to the token before.
/// `text` must begin where a token of the whole file begins, at `line` and `character` of the file, so it lexes as the file does; a token cut off at its end is shown as what it would have been.
///
/// Returns false if allocation is refused, having appended some of the tokens.
///
/// Params:
///   text = Input `text`.
///   encoding = Input `encoding`.
///   line = Input `line`.
///   character = Input `character`.
///   start = Input `start`.
///   end = Input `end`.
///   data = Input `data`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import doir.lsp.positions;
/// fp.dynarray.DynamicArray!uint data;
/// scope(exit) fp.dynarray.free(data);
/// assert(encode("/* a\nb */ x\n", doir.lsp.positions.Encoding.utf8, 0, 0, 0, size_t.max, data));
/// assert(fp.dynarray.size(data) == 15);
/// assert(data[2] == 4);
/// assert(data[5] == 1);
/// assert(data[7] == 4); // the comment, a line at a time
/// ---
bool encode(const(char)[] text, doir.lsp.positions.Encoding encoding, size_t line, size_t character, size_t start, size_t end, ref fp.dynarray.DynamicArray!uint data) @trusted {
	// The first token is placed from the file's start, as LSP counts it.
	Encoder entity = Encoder(text, encoding, start, end, Place(0, line, character), 0, 0, &data);
	auto cursor = doir.core.syntax.lexer.Cursor(text);
	// An identifier waits for the next significant token, which says what it is; trivia after it waits with it, to keep the tokens in order.
	doir.core.syntax.lexer.Token pending;
	bool hasPending;
	fp.dynarray.DynamicArray!(doir.core.syntax.lexer.Token) held;
	scope(exit) fp.dynarray.free(held);
	auto previous = doir.core.syntax.lexer.TokenKind.newline;
	bool inType = false;
	void settle(doir.core.syntax.lexer.TokenKind next) {
		if (!hasPending) return;
		if (next == doir.core.syntax.lexer.TokenKind.colon) emit(entity, pending, Type.variable, Modifier.declaration);
		else if (inType) emit(entity, pending, Type.type, 0);
		else if (next == doir.core.syntax.lexer.TokenKind.leftParen) emit(entity, pending, Type.function_, 0);
		else emit(entity, pending, Type.variable, 0);
		foreach (token; fp.dynarray.slice(held)) {
			immutable type = typeOf(token.kind == doir.core.syntax.lexer.TokenKind.unterminated ? token.attempted : token.kind);
			if (type != uint.max) emit(entity, token, type, 0);
		}
		fp.dynarray.clear(held);
		hasPending = false;
		previous = doir.core.syntax.lexer.TokenKind.identifier;
	}
	while (cursor.at < text.length && !entity.refused) {
		auto token = doir.core.syntax.lexer.next(cursor);
		immutable kind = token.kind == doir.core.syntax.lexer.TokenKind.unterminated ? token.attempted : token.kind;
		if (token.start >= end && !hasPending) break;
		if (doir.core.syntax.lexer.isTrivia(kind) || kind == doir.core.syntax.lexer.TokenKind.newline) {
			if (hasPending && doir.core.syntax.lexer.isTrivia(kind)) {
				if (!fp.dynarray.pushBack(held, token)) entity.refused = true;
			} else if (typeOf(kind) != uint.max) emit(entity, token, typeOf(kind), 0);
			continue;
		}
		settle(kind);
		if (kind == doir.core.syntax.lexer.TokenKind.identifier) {
			if (previous == doir.core.syntax.lexer.TokenKind.colon || previous == doir.core.syntax.lexer.TokenKind.arrow) inType = true;
			else if (previous != doir.core.syntax.lexer.TokenKind.dot) inType = false;
			pending = token;
			hasPending = true;
			continue;
		}
		if (kind != doir.core.syntax.lexer.TokenKind.dot) inType = false;
		if (typeOf(kind) != uint.max) emit(entity, token, typeOf(kind), 0);
		previous = kind;
	}
	settle(doir.core.syntax.lexer.TokenKind.end);
	return !entity.refused;
}


@system unittest { // identifiers by their neighbours, in both encodings, and a token split across lines and characters
	fp.dynarray.DynamicArray!uint data;
	scope(exit) fp.dynarray.free(data);
	static immutable source = "f : (a: T) -> U\n_ : _ = g(f) // é\n";
	assert(encode(source, doir.lsp.positions.Encoding.utf16, 0, 0, 0, size_t.max, data), "encode(source, doir.lsp.positions.Encoding.utf16, 0, 0, 0...");
	// f, `:`, `(`a, `:`, T, `->`, U, _, `:`, _, `=`, g, f, comment
	with (Type) {
		static immutable uint[14] expected = [variable, operator, variable, operator, type, operator, type, variable, operator, type, operator, function_, variable, comment];
		assert(fp.dynarray.size(data) == expected.length * 5, "fp.dynarray.size(data) == expected.length * 5");
		foreach (i, type; expected) assert(data[i * 5 + 3] == type, "data[i * 5 + 3] == type");
	}
	immutable comment = fp.dynarray.size(data) - 5;
	assert(data[comment + 2] == 4, "data[comment + 2] == 4"); // `// é`, four UTF-16 units
	fp.dynarray.clear(data);
	assert(encode(source, doir.lsp.positions.Encoding.utf8, 0, 0, 0, size_t.max, data), "encode(source, doir.lsp.positions.Encoding.utf8, 0, 0, 0,...");
	assert(data[fp.dynarray.size(data) - 5 + 2] == 5, "data[fp.dynarray.size(data) - 5 + 2] == 5"); // five bytes

	// Only tokens reaching into the range, positions still counted from the text's start.
	fp.dynarray.clear(data);
	assert(encode(source, doir.lsp.positions.Encoding.utf8, 3, 2, 16, 21, data), "encode(source, doir.lsp.positions.Encoding.utf8, 3, 2, 16...");
	assert(fp.dynarray.size(data) == 15, "fp.dynarray.size(data) == 15");
	assert(data[0] == 4, "data[0] == 4");
	assert(data[1] == 0, "data[1] == 0");
	assert(data[5] == 0, "data[5] == 0");
	assert(data[6] == 2, "data[6] == 2");

	// Multi-line tokens with CRLF advance one line per `\r\n` pair, not two.
	fp.dynarray.clear(data);
	assert(encode("/* a\r\nb */\r\nx\r\n", doir.lsp.positions.Encoding.utf8, 0, 0, 0, fp.pointer.notFound, data), "encode(\"/* a\\r\\nb */\\r\\nx\\r\\n\", doir.lsp.positions.Encodi...");
	assert(fp.dynarray.size(data) == 15, "fp.dynarray.size(data) == 15");
	assert(data[0] == 0, "data[0] == 0");
	assert(data[5] == 1, "data[5] == 1");
	assert(data[10] == 1, "data[10] == 1");
}
