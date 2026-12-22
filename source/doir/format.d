/// Formatting from the lexer's token stream (`roadmap.md` Phase 3) for the language server and `doir.printer`, so comments survive and a file with parse errors still formats: each line is indented with a tab per bracket open around it, its trailing whitespace dropped, and the spaces around punctuation made the corpus's (`x : T = v`, `(a: T, b: U) -> R`, `a ; b`).
/// Only the whitespace between tokens changes, never a token or a newline, except that a blank line after another is removed and `Options` may move a line break; space between two words, or before a call's `(`, is kept as written, since removing it could change what the line lexes as.
/// A multi-line token, such as a raw string, is copied as it is, and lines it spans are not reindented.
///
/// Examples:
/// ---
/// Formatted formatted;
/// scope(exit) free(formatted);
/// assert(format("x:T=f( a ,b )\n", 0, formatted));
/// assert(formatted.edits[0].start == 0);
/// assert(formatted.edits[0].end == 13);
/// assert(formatted.text[formatted.edits[0].from .. formatted.edits[0].from + formatted.edits[0].length] == "x : T = f(a, b)");
/// ---
module doir.format;

static import doir.core.syntax.lexer;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.io;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// A replacement: bytes `start` to `end` of the formatted source become `length` bytes of `Formatted.text` from `from`.
struct Edit {
	size_t start; /// The first byte replaced.
	size_t end; /// Past the last byte replaced.
	size_t from; /// Where the replacement starts in `Formatted.text`.
	size_t length; /// The replacement's length.
}

/// What `format` produces: the edits in source order, none overlapping, and the text they insert.
struct Formatted {
	fp.dynarray.DynamicArray!char text; /// An fp dynarray holding every edit's replacement.
	fp.dynarray.DynamicArray!Edit edits; /// An fp dynarray.
	size_t unlexed = fp.pointer.notFound; /// Where the token the lexer could not finish, or does not know, starts, when `format` made no edits because of it; `fp.pointer.notFound` otherwise.
}

/// Frees `formatted`'s text and edits, leaving it empty.
///
/// Params:
///   formatted = Input `formatted`.
///
/// Examples:
/// ---
/// Formatted formatted;
/// assert(format("x  : T\n", 0, formatted));
/// free(formatted);
/// assert(formatted.edits.isNull);
/// ---
void free(ref Formatted formatted) {
	fp.dynarray.free(formatted.text);
	fp.dynarray.free(formatted.edits);
	assert(formatted.text.isNull, "a formatting left holding memory");
	assert(formatted.edits.isNull, "a formatting left holding memory");
}


/// Checks structural invariants of `formatted`.
///
/// Params:
///   formatted = Formatting result to inspect.
///
/// Returns: True when `formatted`'s buffers are valid and its edits are ordered and non-overlapping.
///
/// Examples:
/// ---
/// Formatted formatted;
/// assert(validateInvariants(formatted));
/// ---
bool validateInvariants(ref const Formatted formatted) @trusted {
	if (!formatted.text.isNull && !fp.dynarray.validateInvariants(formatted.text)) return false;
	if (!formatted.edits.isNull && !fp.dynarray.valid(formatted.edits)) return false;
	auto items = fp.dynarray.slice(formatted.edits);
	foreach (i, ref edit; items) {
		if (edit.start > edit.end) return false;
		if (i > 0 && items[i - 1].end > edit.start) return false;
	}
	return true;
}

/// What `format` does with a `;` that ends a statement.
enum Semicolons : ubyte {
	kept, /// Leaves it.
	newlines, /// Ends the line there instead, or drops it where the line ends anyway.
	newlinesAfterBraces, /// As `newlines`, and ends the line after a `{` that has a statement after it on its line.
}

/// Whether `format` puts a space before a `:`, as `Options.definitionColons` and `Options.parameterColons` choose for definitions and parameters.
enum Colons : ubyte {
	spaced, /// `x : T = v`, `(a : T)`.
	attached, /// `x: T = v`, `(a: T)`.
}

/// Where `format` puts the `{` of a block an `=` opens, when the block spans lines.
enum Braces : ubyte {
	kept, /// Where it is written.
	sameLine, /// After the `=`, joining a `{` that starts the next line.
	nextLine, /// On a line of its own, below the `=`.
}

/// How `format` lays a file out.
struct Options {
	/// Writes the file on one line: comments, indentation and blank lines go, a newline that ends a statement becomes `;`, and a space stays only between two words.
	/// `depth` and the other options are then ignored.
	bool minify;
	Semicolons semicolons; /// What to do with a `;` that ends a statement.
	Colons definitionColons; /// Whether a definition's `:` has a space before it.
	Colons parameterColons = Colons.attached; /// Whether a parameter's `:` has a space before it.
	Braces braces; /// Where a block's `{` goes.
}


// --- spacing -----------------------------------------------------------------

private enum Space : ubyte { none, one, kept }

// The space between tokens `p` and `t` on one line; `inParentheses` whether the innermost open bracket is a parenthesis, so a `:` is a parameter's.
private Space between(doir.core.syntax.lexer.TokenKind position, doir.core.syntax.lexer.TokenKind token, bool inParentheses, ref const Options options) {
	with (doir.core.syntax.lexer.TokenKind) {
		if (token == lineComment || token == longComment || token == sourceInfo) return Space.one;
		if (token == dot || position == dot) return Space.none;
		if (token == comma || token == rightParen || position == leftParen) return Space.none;
		if (token == colon) return (inParentheses ? options.parameterColons : options.definitionColons) == Colons.attached ? Space.none : Space.one;
		if (position == comma || position == colon || position == semicolon || token == semicolon || position == equals || token == equals || position == arrow || token == arrow) return Space.one;
		if (position == leftBrace && token == rightBrace) return Space.kept;
		if (token == leftBrace || token == rightBrace || position == leftBrace) return Space.one;
		return Space.kept;
	}
}


// --- statements --------------------------------------------------------------

// The kind of the first token from `cursor` that is not whitespace, nor, with `lines`, a newline or comment; `end` at the text's end.
private doir.core.syntax.lexer.TokenKind peek(doir.core.syntax.lexer.Cursor cursor, bool lines) {
	while (cursor.at < cursor.source.length) {
		immutable before = cursor.at;
		immutable token = doir.core.syntax.lexer.next(cursor);
		assert(cursor.at > before, "a token that did not advance");
		with (doir.core.syntax.lexer.TokenKind)
			if (token.kind == whitespace || (lines && (token.kind == newline || token.kind == lineComment || token.kind == longComment))) continue;
		return token.kind;
	}
	return doir.core.syntax.lexer.TokenKind.end;
}

// Whether a statement may end with a token of kind `k`, so a newline after it, outside parentheses, is its `Terminator`.
private bool endsStatement(doir.core.syntax.lexer.TokenKind k) {
	with (doir.core.syntax.lexer.TokenKind) return k == identifier || k == rightParen || k == rightBrace || k == integer || k == float_ || k == string_ || k == rawString || k == character || k == sourceInfo;
}

// Whether `k` starts a new statement after a `Terminator` instead of continuing the previous one.
private bool startsStatement(doir.core.syntax.lexer.TokenKind k) {
	with (doir.core.syntax.lexer.TokenKind) return k == identifier || k == keyword || k == rightBrace || k == end;
}

// Whether `{` followed by `after` ends its line under `semicolons`, making the block multi-line.
private bool endsLineAfterBrace(doir.core.syntax.lexer.TokenKind after, Semicolons semicolons) {
	with (doir.core.syntax.lexer.TokenKind) return after == newline || after == end || after == lineComment || (semicolons == Semicolons.newlinesAfterBraces && after != rightBrace);
}

/// Whether `character` may be part of a word or a dotted name, so two tokens meeting at it and another such byte need a space between them.
///
/// Examples:
/// ---
/// assert(wordByte('%'));
/// assert(wordByte('.'));
/// assert(!wordByte('('));
/// ---
package(doir) bool wordByte(char character) {
	return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') || (character >= '0' && character <= '9') || character == '_' || character == '.' || character == '%' || character >= 0x80;
}

// Whether `f`'s edits lie within `source`, ordered and non-overlapping, with replacements within `f.text`.
private bool editsValid(ref const Formatted formatted, size_t source) {
	size_t previousEnd = 0;
	foreach (ref edit; fp.dynarray.slice(formatted.edits)) {
		if (edit.start < previousEnd || edit.start > edit.end || edit.end > source || edit.from + edit.length > fp.dynarray.size(formatted.text)) return false;
		previousEnd = edit.end;
	}
	return true;
}

// Writes `source` on one line into `out_` for `Options.minify`; false on refusal.
private bool minify(const(char)[] source, ref Formatted out_) {
	fp.dynarray.DynamicArray!char text;
	scope(exit) fp.dynarray.free(text);
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	doir.core.syntax.lexer.TokenKind last = doir.core.syntax.lexer.TokenKind.end;
	size_t parentheses = 0;
	bool kept = true;
	while (kept && cursor.at < source.length) {
		immutable token = doir.core.syntax.lexer.next(cursor);
		with (doir.core.syntax.lexer.TokenKind) switch (token.kind) {
			case invalid, unterminated:
				out_.unlexed = token.start;
				return true;
			case whitespace, lineComment, longComment: continue;
			case newline:
				if (parentheses == 0 && endsStatement(last) && startsStatement(peek(cursor, true))) {
					kept = fp.dynarray.pushBack(text, ';');
					last = semicolon;
				}
				continue;
			default: break;
		}
		const lexeme = doir.core.syntax.lexer.text(token, source);
		immutable count = fp.dynarray.size(text);
		if (count && token.kind != doir.core.syntax.lexer.TokenKind.dot && last != doir.core.syntax.lexer.TokenKind.dot && wordByte(text[count - 1]) && wordByte(lexeme[0]))
			kept = fp.dynarray.pushBack(text, ' ');
		kept = kept && fp.dynarray.concatenate(text, lexeme);
		if (token.kind == doir.core.syntax.lexer.TokenKind.leftParen) ++parentheses;
		else if (token.kind == doir.core.syntax.lexer.TokenKind.rightParen && parentheses) --parentheses;
		last = token.kind;
	}
	immutable count = fp.dynarray.size(text);
	const written = fp.dynarray.slice(text);
	if (kept && source != written) kept = (count == 0 || fp.dynarray.concatenate(out_.text, written)) && fp.dynarray.pushBack(out_.edits, Edit(0, source.length, 0, count));
	if (!kept) free(out_);
	assert(!kept || editsValid(out_, source.length), "edits outside the source, or out of order");
	return kept;
}


// --- formatting --------------------------------------------------------------

private struct State {
	Formatted* out_;
	const(char)[] source;
	fp.dynarray.DynamicArray!char line; // the current line as formatted
	fp.dynarray.DynamicArray!bool brackets; // the open brackets, true for a parenthesis
	size_t lineStart;
	uint blank; // blank lines in a row before the current one
	bool any; // whether the current line has a token
	bool atStart; // whether nothing is written since the current line, or a break `Semicolons` made, began
}

// Records that bytes `start` to `end` become `replacement`, unless they are it already.
// False on refusal.
private bool replace(ref State state, size_t start, size_t end, const(char)[] replacement) {
	assert(start <= end, "replacing bytes past the source");
	assert(end <= state.source.length, "replacing bytes past the source");
	assert(fp.dynarray.size(state.out_.edits) == 0 || fp.dynarray.back(state.out_.edits).end <= start, "an edit before or over the last one");
	if (state.source[start .. end] == replacement) return true;
	immutable from = fp.dynarray.size(state.out_.text);
	if (replacement.length && !fp.dynarray.concatenate(state.out_.text, replacement)) return false;
	return fp.dynarray.pushBack(state.out_.edits, Edit(start, end, from, replacement.length));
}

// Ends the current line at the newline from `newline` to `next`, the start of the next line.
// False on refusal.
private bool endLine(ref State state, size_t newline, size_t next) {
	bool kept = true;
	if (state.any) {
		state.blank = 0;
		kept = replace(state, state.lineStart, newline, fp.dynarray.slice(state.line));
	} else kept = state.blank++ ? replace(state, state.lineStart, next, "") : replace(state, state.lineStart, newline, "");
	if (!state.line.isNull) fp.dynarray.clear(state.line);
	assert(next >= newline, "a line that ends before it starts");
	assert(next >= state.lineStart, "a line that ends before it starts");
	state.lineStart = next;
	state.any = false;
	state.atStart = true;
	return kept;
}

// Appends indentation at line start (one fewer tab for a closer) or spacing from `between`; false on refusal.
private bool appendSpacing(ref State state, size_t levels, bool closes, bool inParentheses, doir.core.syntax.lexer.TokenKind previous, doir.core.syntax.lexer.TokenKind kind, bool spaced, Options options) {
	if (state.atStart) {
		immutable dedent = closes && levels > 0;
		immutable tabs = dedent ? levels - 1 : levels;
		foreach (_; 0 .. tabs)
			if (!fp.dynarray.pushBack(state.line, '\t')) return false;
		return true;
	}
	immutable space = between(previous, kind, inParentheses, options);
	return !(space == Space.one || (space == Space.kept && spaced)) || fp.dynarray.pushBack(state.line, ' ');
}

// Appends token `t` (`text`); multi-line tokens end the line at their first newline and keep their last line verbatim.
private bool appendToken(ref State state, doir.core.syntax.lexer.Token token, const(char)[] text) {
	assert(text.length > 0, "an empty token, or one past the source");
	assert(token.start + text.length <= state.source.length, "an empty token, or one past the source");
	if (token.kind == doir.core.syntax.lexer.TokenKind.lineComment)
		text = fp.string.trimEnd(text, " \t");
	state.any = true;
	state.atStart = false;
	immutable newline = fp.string.find(text, '\n');
	immutable first = newline == fp.pointer.notFound ? text.length : newline;
	if (first < text.length) {
		size_t last = text.length;
		while (text[last - 1] != '\n') --last;
		if (!(first == 0 || fp.dynarray.concatenate(state.line, text[0 .. first])) || !endLine(state, token.start + first, token.start + last)) return false;
		state.any = true;
		state.atStart = false;
		text = text[last .. $];
	}
	return text.length == 0 || fp.dynarray.concatenate(state.line, text);
}

private bool appendSignificantToken(ref State state, ref doir.core.syntax.lexer.Cursor cursor, doir.core.syntax.lexer.Token token, const(char)[] text, uint depth, ref doir.core.syntax.lexer.TokenKind previous, ref bool spaced, Options options) {
	immutable open = fp.dynarray.size(state.brackets);
	if (token.kind == doir.core.syntax.lexer.TokenKind.semicolon && options.semicolons != Semicolons.kept && (open == 0 || !state.brackets[open - 1]) && startsStatement(peek(cursor, true))) {
		immutable after = peek(cursor, false);
		bool kept = true;
		with (doir.core.syntax.lexer.TokenKind) if (after != newline && after != end && after != lineComment) {
			kept = fp.dynarray.pushBack(state.line, '\n');
			state.atStart = true;
		}
		previous = token.kind;
		spaced = false;
		return kept;
	}
	bool kept = true;
	immutable closes = token.kind == doir.core.syntax.lexer.TokenKind.rightBrace || token.kind == doir.core.syntax.lexer.TokenKind.rightParen;
	with (doir.core.syntax.lexer.TokenKind) if (token.kind == leftBrace && options.braces == Braces.nextLine && !state.atStart && previous == equals && endsLineAfterBrace(peek(cursor, false), options.semicolons)) {
		kept = fp.dynarray.pushBack(state.line, '\n');
		state.atStart = true;
	}
	kept = kept && appendSpacing(state, depth + open, closes, open && state.brackets[open - 1], previous, token.kind, spaced, options) && appendToken(state, token, text);
	with (doir.core.syntax.lexer.TokenKind) {
		if (token.kind == leftBrace || token.kind == leftParen) kept = kept && fp.dynarray.pushBack(state.brackets, token.kind == leftParen);
		else if (closes && open) cast(void) fp.dynarray.removeLast(state.brackets);
		if (token.kind == leftBrace && options.semicolons == Semicolons.newlinesAfterBraces) {
			immutable after = peek(cursor, false);
			if (after != newline && after != end && after != lineComment && endsLineAfterBrace(after, options.semicolons)) {
				kept = kept && fp.dynarray.pushBack(state.line, '\n');
				state.atStart = true;
			}
		}
	}
	previous = token.kind;
	spaced = false;
	return kept;
}

/// Formats `source`, whose first byte starts a line `depth` brackets deep, into `out_`, which must be empty, laid out as `options` says.
/// On a token the lexer cannot finish or does not know, it makes no edits, since the file's brackets cannot be trusted, and sets `out_.unlexed` to where the token starts.
///
/// Returns false on a refused allocation, leaving `out_` empty.
///
/// Params:
///   source = Input `source`.
///   depth = Input `depth`.
///   out_ = Input `out_`.
///   options = Input `options`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// Formatted formatted;
/// scope(exit) free(formatted);
/// assert(format("{\nx : T\n}\n", 1, formatted));
/// assert(formatted.text[0 .. formatted.edits[0].length] == "\t{");
/// Formatted group;
/// scope(exit) free(group);
/// assert(format("x : T = 1 ; y : T\n", 0, group, Options(false, Semicolons.newlines)));
/// assert(group.text[0 .. group.edits[0].length] == "x : T = 1\ny : T");
/// ---
bool format(const(char)[] source, uint depth, ref Formatted out_, Options options = Options.init) {
	assert(fp.dynarray.size(out_.text) == 0, "formatting into a result that already holds edits; free it first");
	assert(fp.dynarray.size(out_.edits) == 0, "formatting into a result that already holds edits; free it first");
	if (options.minify) return minify(source, out_);
	State state = State(&out_, source);
	state.atStart = true;
	scope(exit) {
		fp.dynarray.free(state.line);
		fp.dynarray.free(state.brackets);
	}
	auto cursor = doir.core.syntax.lexer.Cursor(source);
	doir.core.syntax.lexer.TokenKind previous;
	bool spaced = false, kept = true;
	while (kept && cursor.at < source.length) {
		immutable token = doir.core.syntax.lexer.next(cursor);
		auto text = doir.core.syntax.lexer.text(token, source);
		with (doir.core.syntax.lexer.TokenKind) switch (token.kind) {
			case invalid, unterminated:
				free(out_);
				out_.unlexed = token.start;
				return true;
			case whitespace:
				spaced = true;
				continue;
			case newline:
				// The grammar's `_` after `=` takes a newline, so joining the `{` below changes only the layout.
				if (options.braces == Braces.sameLine && state.any && previous == equals && peek(cursor, false) == leftBrace) {
					spaced = true;
					continue;
				}
				kept = endLine(state, token.start, token.start + token.length);
				spaced = false;
				continue;
			default: break;
		}
		kept = appendSignificantToken(state, cursor, token, text, depth, previous, spaced, options);
	}
	kept = kept && endLine(state, source.length, source.length);
	if (!kept) free(out_);
	assert(!kept || editsValid(out_, source.length), "edits outside the source, or out of order");
	return kept;
}


/// Appends `source` with every edit of `formatted`, which `format` made of it, applied to the fp string `out_`.
///
/// Returns false on a refused allocation, `out_` then holding part of the text.
///
/// Params:
///   source = Input `source`.
///   formatted = Input `formatted`.
///   out_ = Input `out_`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import fp.string;
/// Formatted formatted;
/// scope(exit) free(formatted);
/// assert(format("x:T\n", 0, formatted));
/// fp.string.String text;
/// scope(exit) fp.string.free(text);
/// assert(apply("x:T\n", formatted, text));
/// assert(fp.string.slice(text) == "x : T\n");
/// ---
bool apply(const(char)[] source, ref const Formatted formatted, ref fp.string.String out_) {
	// Concatenating nothing gives the empty fp string, which is not a refusal.
	size_t at = 0;
	foreach (ref edit; fp.dynarray.slice(formatted.edits)) {
		if ((edit.start > at && !fp.string.concatenate(out_, source[at .. edit.start])) || (edit.length && !fp.string.concatenate(out_, fp.dynarray.slice(formatted.text)[edit.from .. edit.from + edit.length]))) return false;
		at = edit.end;
	}
	return at == source.length || fp.string.concatenate(out_, source[at .. $]);
}


version(unittest) {
	// `text` parsed and printed back by `doir.printer`, as an fp string: what the store holds, without comments or spelling.
	private fp.string.String printed(const(char)[] text) {
		static import doir.core.strings;
		static import doir.printer;
		static import doir.query;
		static import doir.source;
		static import ecrs.context;
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto engine = doir.query.create(store);
		scope(exit) doir.query.free(engine);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		immutable file = doir.source.addFile(engine, strings, "f.doir");
		assert(doir.source.commit(engine, strings, file, text) == 0, "doir.source.commit(engine, strings, file, text) == 0");
		return doir.printer.print(store, strings, doir.source.rootOf(engine, file)).get;
	}

	// Checks formatting preserves parsed AST, is idempotent, and matches `printer` under default options.
	private fp.string.String checkFormat(const(char)[] text, Options options = Options.init) {
		Formatted result;
		scope(exit) free(result);
		assert(format(text, 0, result, options), "format(text, 0, f, options)");
		fp.string.String once;
		assert(apply(text, result, once), "apply(text, f, once)");
		auto formatted = fp.string.slice(once);
		Formatted again;
		scope(exit) free(again);
		assert(format(formatted, 0, again, options), "format(formatted, 0, again, options)");
		assert(fp.dynarray.size(again.edits) == 0, "fp.dynarray.size(again.edits) == 0");
		auto before = printed(text), after = printed(formatted);
		scope(exit) fp.string.free(before);
		scope(exit) fp.string.free(after);
		assert(fp.string.slice(before) == fp.string.slice(after), "fp.string.slice(before) == fp.string.slice(after)");
		Formatted ofPrinted;
		scope(exit) free(ofPrinted);
		assert(format(fp.string.slice(before), 0, ofPrinted), "format(fp.string.slice(before), 0, ofPrinted)");
		assert((options != Options.init || fp.dynarray.size(ofPrinted.edits) == 0), "(options != Options.init || fp.dynarray.size(ofPrinted.ed...");
		return once;
	}
}

@system unittest { // indentation, spacing, comments, modes, minifying, idempotence, and printer agreement
	static immutable string[2][] cases = [
		["n:namespace={\nf:(a:T,b:U)->V={\n  x : T = g( a ,b );y:T=1   \n}\n}\n", "n : namespace = {\n\tf : (a: T, b: U) -> V = {\n\t\tx : T = g(a, b) ; y : T = 1\n\t}\n}\n"],
		["a : T = 1\n\n\n\nb : T = 2\n   \n", "a : T = 1\n\nb : T = 2\n\n"],
		["n : namespace = {\n// above   \n    x : T = 1    // after\n}", "n : namespace = {\n\t// above\n\tx : T = 1 // after\n}"],
		["n : namespace = {\n  s : T = \"\"\"\n   kept  \n  as is\"\"\"  ; t : T = 1\n}\n", "n : namespace = {\n\ts : T = \"\"\"\n   kept  \n  as is\"\"\" ; t : T = 1\n}\n"],
		["f : (x: deduced  type) -> T = g (y)\nb : block = {}\n", "f : (x: deduced type) -> T = g (y)\nb : block = {}\n"],
		["x : T = f(\na,\nb\n)\n", "x : T = f(\n\ta,\n\tb\n)\n"],
	];
	foreach (character; cases) {
		auto once = checkFormat(character[0]);
		scope(exit) fp.string.free(once);
		assert(fp.string.slice(once) == character[1], "fp.string.slice(once) == c[1]");
	}
	// Semicolons become line breaks, where a newline does not already end the statement; minifying turns the newlines that end one into `;`.
	static immutable source = "vec : type = { x : f32 ; y : f32 ; }\na : T = 1 ; // c\nb : T = 2 ; c : T = 3\nn : namespace = {\n\t// c\n\tx : T = 1\n\ty : T = f(x)\n}\nexport z : T\n= 2\n";
	static immutable string[1][] modes = [
		["vec : type = { x : f32\n\ty : f32\n}\na : T = 1 // c\nb : T = 2\nc : T = 3\nn : namespace = {\n\t// c\n\tx : T = 1\n\ty : T = f(x)\n}\nexport z : T\n= 2\n"],
		["vec : type = {\n\tx : f32\n\ty : f32\n}\na : T = 1 // c\nb : T = 2\nc : T = 3\nn : namespace = {\n\t// c\n\tx : T = 1\n\ty : T = f(x)\n}\nexport z : T\n= 2\n"],
		["vec:type={x:f32;y:f32;};a:T=1;b:T=2;c:T=3;n:namespace={x:T=1;y:T=f(x);};export z:T=2;"],
	];
	foreach (i, options; [Options(false, Semicolons.newlines), Options(false, Semicolons.newlinesAfterBraces), Options(true)]) {
		auto once = checkFormat(source, options);
		scope(exit) fp.string.free(once);
		assert(fp.string.slice(once) == modes[i][0], "fp.string.slice(once) == modes[i][0]");
	}
	// Braces move only for multi-line `=` blocks; definition and parameter colons are configured independently.
	static immutable blocks = "n : namespace =\n{\n\tf : (a: T) -> T = { // c\n\t\tx : T = a\n\t}\n\tb : block = {}\n\tv : type = { x : f32 ; }\n\tw : type = { x : f32 ; y : f32 ; }\n}\n";
	static immutable Options[4] layouts = [Options(false, Semicolons.kept, Colons.spaced, Colons.attached, Braces.sameLine), Options(false, Semicolons.kept, Colons.attached, Colons.attached, Braces.nextLine), Options(false, Semicolons.newlinesAfterBraces, Colons.spaced, Colons.attached, Braces.nextLine), Options(false, Semicolons.kept, Colons.attached, Colons.spaced)];
	static immutable string[4] laidOut = [
		"n : namespace = {\n\tf : (a: T) -> T = { // c\n\t\tx : T = a\n\t}\n\tb : block = {}\n\tv : type = { x : f32 ; }\n\tw : type = { x : f32 ; y : f32 ; }\n}\n",
		"n: namespace =\n{\n\tf: (a: T) -> T =\n\t{ // c\n\t\tx: T = a\n\t}\n\tb: block = {}\n\tv: type = { x: f32 ; }\n\tw: type = { x: f32 ; y: f32 ; }\n}\n",
		"n : namespace =\n{\n\tf : (a: T) -> T =\n\t{ // c\n\t\tx : T = a\n\t}\n\tb : block = {}\n\tv : type =\n\t{\n\t\tx : f32\n\t}\n\tw : type =\n\t{\n\t\tx : f32\n\t\ty : f32\n\t}\n}\n",
		"n: namespace =\n{\n\tf: (a : T) -> T = { // c\n\t\tx: T = a\n\t}\n\tb: block = {}\n\tv: type = { x: f32 ; }\n\tw: type = { x: f32 ; y: f32 ; }\n}\n",
	];
	foreach (i, options; layouts) {
		auto once = checkFormat(blocks, options);
		scope(exit) fp.string.free(once);
		assert(fp.string.slice(once) == laidOut[i], "fp.string.slice(once) == laidOut[i]");
	}
	// A `{` the `=` is not right before, here after a comment, stays where it is.
	auto commented = checkFormat("n : namespace = // c\n{\n}\n", layouts[0]);
	scope(exit) fp.string.free(commented);
	assert(fp.string.slice(commented) == "n : namespace = // c\n{\n}\n", "fp.string.slice(commented) == \"n : namespace = // c\\n{\\n}\\n\"");
	// The corpus formats without changing what it parses to (only its layout), and the printer agrees with the formatter on layout.
	static immutable string[11] corpus = ["std/standard.doir", "std/standard.os.doir", "os/os.linux.doir", "os/os.freestanding.doir", "formats/format.flat.doir", "reference/compiler.doir", "reference/format.doir", "reference/machine.doir", "reference/operating_system.doir", "reference/host.doir", "reference/backends.doir"];
	foreach (path; corpus) {
		static import doir.source;
		auto text = fp.io.readFile(path).get;
		scope(exit) fp.string.free(text);
		foreach (options; [Options.init, Options(false, Semicolons.newlines), Options(false, Semicolons.newlinesAfterBraces), Options(true), Options(false, Semicolons.kept, Colons.attached, Colons.spaced, Braces.sameLine), Options(false, Semicolons.newlinesAfterBraces, Colons.attached, Colons.attached, Braces.nextLine)])
			fp.string.free(checkFormat(fp.string.slice(text), options));
	}
	// A token the lexer cannot finish leaves the file as it is.
	Formatted broken;
	assert(format("x:T = \"open\n", 0, broken), "format(\"x:T = \\\"open\\n\", 0, broken)");
	assert(broken.edits.isNull, "broken.edits.isNull");
	assert(broken.unlexed == 6, "broken.unlexed == 6");
	Formatted brokenMinified;
	assert(format("x:T = \"open\n", 0, brokenMinified, Options(true)), "format(\"x:T = \\\"open\\n\", 0, brokenMinified, Options(true))");
	assert(brokenMinified.edits.isNull, "brokenMinified.edits.isNull");
	assert(brokenMinified.unlexed == 6, "brokenMinified.unlexed == 6");
}
