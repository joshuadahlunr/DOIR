/// Syntax tree record types, syntax errors, and human-readable diagnostics, hints, explanations, and quick-fix edits for `doir.core.syntax.parser`.
module doir.core.syntax.errors;

static import doir.core.components.source;
static import doir.core.limits;
static import doir.core.syntax.lexer;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;

@nogc nothrow:


// --- types and layout --------------------------------------------------------

/// The token index that names no token, where a token is absent: no source annotation, no default, no nested record.
enum uint noToken = uint.max;

/// `Record.name` for a `_` declaration, which has no name token.
enum uint unnamed = noToken;

/// `Record.blockOpen` and `Record.blockClose` for a declaration whose value is not a block.
enum uint noBlock = noToken;

/// `SyntaxError.declaration` for an error outside every declaration.
enum uint outsideDeclaration = noToken;

/// One parsed declaration: where its tokens are, the records of the declarations nested in its block, and its hash.
struct Record {
	uint first; /// The index of its first token.
	uint terminator; /// The index of its `Terminator` token (a newline, `;` or the `end`).
	uint end; /// The index of the record after its last nested one; its nested records are those between it and `end`.
	uint name = unnamed; /// The index of its name token, or `unnamed` for `_`.
	uint blockOpen = noBlock; /// The `{` of its block value, or `noBlock`.
	uint blockClose = noBlock; /// The `}` of its block value, or `noBlock`.
	uint spanStart; /// The byte offset of its first token.
	uint spanEnd; /// The byte offset after its last token before the terminator.
	ulong hash; /// Its non-trivia tokens, its nested declarations each replaced by a placeholder, and its terminator left out.
}

/// Which part of a declaration the parser was reading when a syntax error stopped it, so the error can say what belongs there.
enum Reading : ubyte {
	declaration, /// The start of a declaration: its name, or `export`, `internal` or `language`.
	colon, /// After a declaration's name, where `:` goes.
	type, /// After `:`, where the declared type goes.
	afterType, /// After the declared type: `=` and a value, or the end of the declaration.
	value, /// After `=`, where the value goes.
	afterValue, /// After the value, where the declaration ends.
	parameter, /// Inside a function type's `(`, where a parameter or `)` goes.
	parameterColon, /// After a parameter's name, where `:` goes.
	parameterType, /// After a parameter's `:`, where its type goes.
	afterParameter, /// After a parameter: `,`, `)` or a default value.
	parameterDefault, /// After a parameter's `=`, where its default value goes.
	returnType, /// After `->`, where the return type goes.
	callArgument, /// Inside a call's `(`, where an argument or `)` goes.
	block, /// Inside a block, where a declaration or `}` goes.
	language, /// After `language`, where the language's name and braced body go.
}

/// A syntax error the parser recovered from.
struct SyntaxError {
	/// What went wrong.
	enum Kind : ubyte {
		syntax, /// No rule matched; `token` is where the parse got furthest.
		nesting, /// Blocks or function types nest deeper than `doir.core.limits.maxNesting`.
		language, /// A `language` block, which no frontend handles (`I-Language`); `token` is its name.
		literal, /// A constant the reference cannot represent; `message` says why.
	}
	Kind kind; /// What went wrong.
	uint at; /// The byte offset it is reported at.
	uint token; /// The token it is about.
	string message; /// For `literal`, why.
	string fix; /// For `literal`, how to fix it.
	uint expected; /// For `syntax`, a bit `1 << kind` for each `TokenKind` the parse tried at `at`.
	Reading where; /// For `syntax`, what the parse was reading at `at`.
	uint declaration = outsideDeclaration; /// For `syntax`, the first token of the declaration being read, or `outsideDeclaration`.
}

/// A skimmed file: its tokens, its records in preorder and its syntax errors.
/// Plain data, released by `free`.
struct Syntax {
	fp.dynarray.DynamicArray!(doir.core.syntax.lexer.Token) tokens; /// Every token, trivia included, ending with `end`.
	fp.dynarray.DynamicArray!Record records; /// One per declaration, in preorder.
	fp.dynarray.DynamicArray!SyntaxError errors; /// In source order.
}

/// Releases `syntax`'s arrays, leaving it empty.
///
/// Params:
///   syntax = The skimmed syntax result.
/// Examples:
/// ---
/// Syntax syntax;
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim("x : T\n", syntax);
/// free(syntax);
/// assert(syntax.tokens.isNull);
/// ---
void free(ref Syntax syntax) {
	fp.dynarray.free(syntax.tokens);
	fp.dynarray.free(syntax.records);
	fp.dynarray.free(syntax.errors);
	syntax = Syntax.init;
}

/// Checks `syntax`'s array invariants: every record's token indices stay within `tokens` and nested `end` bounds are ordered.
///
/// Params:
///   syntax = skimmed syntax to validate
/// Returns: true if all structural invariants hold.
///
/// Examples:
/// ---
/// Syntax syntax;
/// assert(validateInvariants(syntax));
/// ---
bool validateInvariants(ref const Syntax syntax) {
	immutable tokenCount = fp.dynarray.size(syntax.tokens);
	auto records = fp.dynarray.slice(syntax.records);
	foreach (i, rec; records) {
		if (rec.first >= tokenCount || rec.terminator >= tokenCount) return false;
		if (rec.end <= i || rec.end > records.length) return false;
	}
	return true;
}

// Where the `>` starts if `error` is at a `-` that only spaces part from it, an arrow written `- >`; otherwise `fp.pointer.notFound`.
private size_t splitArrowHead(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	if (error.kind != SyntaxError.Kind.syntax) return fp.pointer.notFound;
	immutable token = syntax.tokens[error.token];
	if (token.kind != doir.core.syntax.lexer.TokenKind.invalid || doir.core.syntax.lexer.text(token, source) != "-") return fp.pointer.notFound;
	size_t i = error.token + 1;
	while (doir.core.syntax.lexer.isTrivia(syntax.tokens[i].kind)) ++i;
	immutable next = syntax.tokens[i];
	if (next.kind != doir.core.syntax.lexer.TokenKind.invalid || doir.core.syntax.lexer.text(next, source) != ">" || next.start == token.start + 1) return fp.pointer.notFound;
	foreach (character; source[token.start + 1 .. next.start])
		if (character != ' ' && character != '\t') return fp.pointer.notFound;
	return next.start;
}

// Where removing the `;` that `error` finds where a declaration should start begins, with the spaces before it unless they indent it; else `notFound`.
private size_t strayTerminator(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	if (error.kind != SyntaxError.Kind.syntax || error.where != Reading.declaration) return fp.pointer.notFound;
	immutable token = syntax.tokens[error.token];
	if (token.kind != doir.core.syntax.lexer.TokenKind.semicolon) return fp.pointer.notFound;
	size_t from = token.start;
	while (from > 0 && (source[from - 1] == ' ' || source[from - 1] == '\t')) --from;
	immutable lineStart = from == 0 || source[from - 1] == '\n' || source[from - 1] == '\r';
	return lineStart ? token.start : from;
}

// Whether `error` is at a name followed by `:` where a declaration should have ended, the next declaration written on its line.
private bool startsNextDeclaration(ref const Syntax syntax, SyntaxError error) {
	if (error.kind != SyntaxError.Kind.syntax || (error.where != Reading.afterValue && error.where != Reading.afterType)) return false;
	size_t i = error.token;
	if (syntax.tokens[i].kind == doir.core.syntax.lexer.TokenKind.keyword) ++i; // `export` or `internal`
	while (doir.core.syntax.lexer.isTrivia(syntax.tokens[i].kind)) ++i;
	if (syntax.tokens[i].kind != doir.core.syntax.lexer.TokenKind.identifier) return false;
	do ++i;
	while (doir.core.syntax.lexer.isTrivia(syntax.tokens[i].kind));
	return syntax.tokens[i].kind == doir.core.syntax.lexer.TokenKind.colon;
}

// A line break and the most tabs the formatter indents a line with, one per bracket open around it; a fix inserts a prefix.
private immutable string indentedLineBreak = () {
	string text = "\n";
	foreach (_; 0 .. doir.core.limits.maxNesting) text ~= '\t';
	return text;
}();

// The line break that puts the declaration at `error` on its own line, with a tab per bracket open before it, as the formatter indents.
private string lineBreakBefore(ref const Syntax syntax, SyntaxError error) {
	size_t open = 0;
	foreach (token; syntax.tokens[0 .. error.token]) {
		if (token.kind == doir.core.syntax.lexer.TokenKind.leftBrace || token.kind == doir.core.syntax.lexer.TokenKind.leftParen) ++open;
		else if ((token.kind == doir.core.syntax.lexer.TokenKind.rightBrace || token.kind == doir.core.syntax.lexer.TokenKind.rightParen) && open > 0) --open;
	}
	return indentedLineBreak[0 .. 1 + (open < doir.core.limits.maxNesting ? open : doir.core.limits.maxNesting)];
}

/// Writes the message of `error` in `syntax`, parsed from `source`, to `out_`, a new fp string, or null if allocation fails.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   error = The syntax error to inspect.
///
/// Returns: The resulting text.
/// Examples:
/// ---
/// static import fp.string;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "x : = 5\n";
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim(source, syntax);
/// auto message = describe(syntax, source, syntax.errors[0]);
/// scope(exit) fp.string.free(message);
/// assert(fp.string.slice(message) == "syntax error, unexpected '=' where the declared type should be");
/// ---
fp.string.String describe(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	final switch (error.kind) {
		case SyntaxError.Kind.syntax:
			immutable token = syntax.tokens[error.token];
			const where = whereText[error.where];
			if (token.kind == doir.core.syntax.lexer.TokenKind.end) return fp.string.joined("syntax error, the file ends ", where).get(fp.string.String.init);
			if (token.kind == doir.core.syntax.lexer.TokenKind.newline) return fp.string.joined("syntax error, the line ends ", where).get(fp.string.String.init);
			if (token.kind == doir.core.syntax.lexer.TokenKind.unterminated) return fp.string.clone(unclosed[token.attempted] ? unclosed[token.attempted] : "syntax error, this token is never finished").get(fp.string.String.init);
			if (splitArrowHead(syntax, source, error) != fp.pointer.notFound) return fp.string.clone("syntax error, the arrow `->` is split by a space").get(fp.string.String.init);
			if (token.kind == doir.core.syntax.lexer.TokenKind.invalid) return fp.string.clone("syntax error, DOIR has no use for this character").get(fp.string.String.init);
			auto spelled = doir.core.syntax.lexer.text(token, source);
			if (spelled.length > 32) spelled = spelled[0 .. 32];
			return fp.string.joined("syntax error, unexpected '", spelled, "' ", where).get(fp.string.String.init);
		case SyntaxError.Kind.nesting:
			return fp.string.clone("IL-Nest: blocks and function types nest too deeply").get(fp.string.String.init);
		case SyntaxError.Kind.language:
			return fp.string.joined("I-Language: no frontend is registered for language ", doir.core.syntax.lexer.text(syntax.tokens[error.token], source)).get(fp.string.String.init);
		case SyntaxError.Kind.literal:
			return fp.string.clone(error.message).get(fp.string.String.init);
	}
}

/// The five constant token kinds, which a hint names together.
package(doir.core.syntax) enum uint constantKinds = 1u << doir.core.syntax.lexer.TokenKind.integer | 1u << doir.core.syntax.lexer.TokenKind.float_ | 1u << doir.core.syntax.lexer.TokenKind.string_ | 1u << doir.core.syntax.lexer.TokenKind.rawString | 1u << doir.core.syntax.lexer.TokenKind.character;

// Whether a token of `kind` could start a declaration's value.
private bool startsValue(doir.core.syntax.lexer.TokenKind kind) {
	return (constantKinds & (1u << kind)) || kind == doir.core.syntax.lexer.TokenKind.identifier || kind == doir.core.syntax.lexer.TokenKind.leftBrace || kind == doir.core.syntax.lexer.TokenKind.leftParen;
}

// A hint more pointed than the list of expected kinds, and the text it says to insert, if it names one.
private struct ContextHint {
	string text; // Null when the list of expected kinds is the hint.
	string inserted; // Null when the author has to choose what to write.
}

// A hint more pointed than the list of expected kinds, where what the parse was reading makes the fix plain; a null `text` otherwise.
private ContextHint contextHint(ref const Syntax syntax, SyntaxError error) {
	immutable unexpected = syntax.tokens[error.token].kind;
	// A name opening the next line more likely starts a declaration after a missing `)` than continues a list.
	size_t before = error.token;
	while (before > 0 && doir.core.syntax.lexer.isTrivia(syntax.tokens[before - 1].kind)) --before;
	immutable sameLine = before > 0 && syntax.tokens[before - 1].kind != doir.core.syntax.lexer.TokenKind.newline;
	immutable ended = unexpected == doir.core.syntax.lexer.TokenKind.newline || unexpected == doir.core.syntax.lexer.TokenKind.end || unexpected == doir.core.syntax.lexer.TokenKind.semicolon;
	if (startsNextDeclaration(syntax, error)) return ContextHint("end the declaration before this one with `;` or a line break");
	switch (error.where) {
		case Reading.afterType:
			immutable missingEquals = startsValue(unexpected) && (error.expected & (1u << doir.core.syntax.lexer.TokenKind.equals)) != 0;
			return missingEquals ? ContextHint("insert `=` here", "=") : ContextHint.init;
		case Reading.type, Reading.returnType:
			return error.expected & (1u << doir.core.syntax.lexer.TokenKind.identifier) ? ContextHint("insert a type or `_` here", "_") : ContextHint.init;
		case Reading.parameterType:
			return error.expected & (1u << doir.core.syntax.lexer.TokenKind.identifier) ? ContextHint("insert a type here") : ContextHint.init;
		case Reading.value:
			return ContextHint(ended ? "insert a value here, such as `0`, a name or a block in braces" : "replace this with a value: a constant, a name, a call, a block or a function type");
		case Reading.colon:
			return unexpected == doir.core.syntax.lexer.TokenKind.equals ? ContextHint("insert `: _` here", ": _") : ContextHint.init;
		case Reading.afterParameter:
			immutable missingComma = unexpected == doir.core.syntax.lexer.TokenKind.identifier && sameLine;
			return missingComma ? ContextHint("insert `,` here", ",") : ContextHint.init;
		case Reading.callArgument:
			if (unexpected == doir.core.syntax.lexer.TokenKind.identifier && sameLine) return ContextHint("insert `,` here", ",");
			return constantKinds & (1u << unexpected) ? ContextHint("replace this constant with the name of a declaration that holds it") : ContextHint.init;
		default:
			return ContextHint.init;
	}
}

/// The byte offset of the innermost `{` or `(` still open before `error`, if `error` is a syntax error whose parse tried that bracket's closer there and nothing likelier fits, as `,` does between two parameters; otherwise `fp.pointer.notFound`.
///
/// Params:
///   syntax = The skimmed syntax result.
///   error = The syntax error to inspect.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "f : (x: T\n";
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim(source, syntax);
/// assert(opening(syntax, syntax.errors[0]) == 4);
/// ---
size_t opening(ref const Syntax syntax, SyntaxError error) {
	if (error.kind != SyntaxError.Kind.syntax || contextHint(syntax, error).text !is null) return fp.pointer.notFound;
	// A closed brace pair counts whole, its parentheses ignored: they need not balance inside a block, and an edit there must not move this answer.
	size_t braces = 0, parens = 0;
	for (size_t i = error.token; i-- > 0;) {
		immutable token = syntax.tokens[i];
		if (token.kind == doir.core.syntax.lexer.TokenKind.rightBrace) ++braces;
		else if (token.kind == doir.core.syntax.lexer.TokenKind.rightParen) parens += braces == 0;
		else if (token.kind == doir.core.syntax.lexer.TokenKind.leftBrace) {
			if (braces == 0) return error.expected & (1u << doir.core.syntax.lexer.TokenKind.rightBrace) ? token.start : fp.pointer.notFound;
			--braces;
		} else if (token.kind == doir.core.syntax.lexer.TokenKind.leftParen && braces == 0) {
			if (parens == 0) return error.expected & (1u << doir.core.syntax.lexer.TokenKind.rightParen) ? token.start : fp.pointer.notFound;
			--parens;
		}
	}
	return fp.pointer.notFound;
}

// What a hint calls each token kind, or null if no rule expects it.
// Tables, not switches: the lexer and `note` never produce some kinds.
private immutable string[doir.core.syntax.lexer.TokenKind.max + 1] spelling = [
	doir.core.syntax.lexer.TokenKind.newline: "a line break",
	doir.core.syntax.lexer.TokenKind.identifier: "a name",
	doir.core.syntax.lexer.TokenKind.keyword: "a keyword",
	doir.core.syntax.lexer.TokenKind.integer: "an integer",
	doir.core.syntax.lexer.TokenKind.float_: "a float",
	doir.core.syntax.lexer.TokenKind.string_: "a string",
	doir.core.syntax.lexer.TokenKind.rawString: "a raw string",
	doir.core.syntax.lexer.TokenKind.character: "a character",
	doir.core.syntax.lexer.TokenKind.colon: "`:`",
	doir.core.syntax.lexer.TokenKind.equals: "`=`",
	doir.core.syntax.lexer.TokenKind.comma: "`,`",
	doir.core.syntax.lexer.TokenKind.leftParen: "`(`",
	doir.core.syntax.lexer.TokenKind.rightParen: "`)`",
	doir.core.syntax.lexer.TokenKind.leftBrace: "`{`",
	doir.core.syntax.lexer.TokenKind.rightBrace: "`}`",
	doir.core.syntax.lexer.TokenKind.arrow: "`->`",
	doir.core.syntax.lexer.TokenKind.semicolon: "`;`",
	doir.core.syntax.lexer.TokenKind.dot: "`.`",
	doir.core.syntax.lexer.TokenKind.sourceInfo: "a source annotation",
	doir.core.syntax.lexer.TokenKind.languageBody: "a braced block",
];

// What closes a token that `unterminated` says started as each kind, or null for one that cannot be left open.
private immutable string[doir.core.syntax.lexer.TokenKind.max + 1] closing = [
	doir.core.syntax.lexer.TokenKind.string_: "close the string with `\"`, and check that its escapes are valid",
	doir.core.syntax.lexer.TokenKind.character: "close the character with `'`; it holds exactly one character or escape",
	doir.core.syntax.lexer.TokenKind.rawString: "close the raw string with the same run of quotes that opens it",
	doir.core.syntax.lexer.TokenKind.longComment: "close the comment with `*/`",
	doir.core.syntax.lexer.TokenKind.sourceInfo: "finish the source annotation, as in `<\"file.doir\":1:1>`",
	doir.core.syntax.lexer.TokenKind.languageBody: "close the block with `}` or the matching run of quotes",
];

// Where each `Reading` is, as a message ends: "unexpected '{' after the declared type".
private immutable string[Reading.max + 1] whereText = [
	Reading.declaration: "where a declaration should start",
	Reading.colon: "after the declaration's name",
	Reading.type: "where the declared type should be",
	Reading.afterType: "after the declared type",
	Reading.value: "where the value after `=` should be",
	Reading.afterValue: "after the declaration's value",
	Reading.parameter: "in a parameter list",
	Reading.parameterColon: "after a parameter's name",
	Reading.parameterType: "where a parameter's type should be",
	Reading.afterParameter: "after a parameter",
	Reading.parameterDefault: "where a parameter's default value should be",
	Reading.returnType: "where the return type after `->` should be",
	Reading.callArgument: "in a call's arguments",
	Reading.block: "inside a block",
	Reading.language: "in a `language` block",
];

// What a message calls a token that `unterminated` says started as each kind and never finished.
private immutable string[doir.core.syntax.lexer.TokenKind.max + 1] unclosed = [
	doir.core.syntax.lexer.TokenKind.string_: "syntax error, this string is never closed",
	doir.core.syntax.lexer.TokenKind.character: "syntax error, this character constant is never closed",
	doir.core.syntax.lexer.TokenKind.rawString: "syntax error, this raw string is never closed",
	doir.core.syntax.lexer.TokenKind.longComment: "syntax error, this comment is never closed",
	doir.core.syntax.lexer.TokenKind.sourceInfo: "syntax error, this source annotation is never finished",
	doir.core.syntax.lexer.TokenKind.languageBody: "syntax error, this `language` block is never closed",
];

// What a hint calls each kind in `expected`, in order, the five constant kinds as one.
private struct ExpectedNames {
	string[doir.core.syntax.lexer.TokenKind.max + 2] items;
	size_t length;
}

// The names a hint lists for `expected`, without the end of the file, which cannot be inserted.
private ExpectedNames expectedNames(uint expected) {
	// A keyword or source annotation is rarely what a beginner meant, so the hint names them only when nothing else fits.
	enum uint rare = 1u << doir.core.syntax.lexer.TokenKind.keyword | 1u << doir.core.syntax.lexer.TokenKind.sourceInfo;
	if (expected & ~rare & ~(1u << doir.core.syntax.lexer.TokenKind.end)) expected &= ~rare;
	immutable allConstants = (expected & constantKinds) == constantKinds;
	ExpectedNames names;
	foreach (kind; 0 .. doir.core.syntax.lexer.TokenKind.max + 1) {
		if (!(expected & (1u << kind)) || (allConstants && (constantKinds & (1u << kind)))) continue;
		if (auto name = spelling[kind]) names.items[names.length++] = name;
	}
	if (allConstants) names.items[names.length++] = "a constant";
	return names;
}

/// Formats `"insert A, B or C here"` for the token kinds in `expected`.
package(doir.core.syntax) fp.string.String expectedHint(uint expected) {
	const names = expectedNames(expected);
	immutable fixCount = names.length;
	if (fixCount == 0) return fp.string.clone(expected & (1u << doir.core.syntax.lexer.TokenKind.end) ? "remove everything from here to the end of the file" : "remove this, or finish the declaration before it").get(fp.string.String.init);
	auto out_ = fp.string.clone("insert ").get(fp.string.String.init);
	bool ok = !out_.isNull;
	foreach (i; 0 .. fixCount)
		ok = ok && (i == 0 || fp.string.concatenate(out_, i + 1 == fixCount ? " or " : ", ")) && fp.string.concatenate(out_, names.items[i]);
	if (ok && fp.string.concatenate(out_, " here")) return out_;
	fp.string.free(out_);
	return fp.string.String.init;
}

/// Writes how to fix `error` in `syntax`, parsed from `source`, to `out_`, a new fp string, or null if allocation fails.
/// A diagnostic draws it at `error.at`.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   error = The syntax error to inspect.
///
/// Returns: The resulting text.
/// Examples:
/// ---
/// static import fp.string;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "x : = 5\n";
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim(source, syntax);
/// auto fix = hint(syntax, source, syntax.errors[0]);
/// scope(exit) fp.string.free(fix);
/// assert(fp.string.slice(fix) == "insert a type or `_` here");
/// ---
fp.string.String hint(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	final switch (error.kind) {
		case SyntaxError.Kind.syntax:
			immutable token = syntax.tokens[error.token];
			if (token.kind == doir.core.syntax.lexer.TokenKind.unterminated) return fp.string.clone(closing[token.attempted] ? closing[token.attempted] : "finish or remove this token").get(fp.string.String.init);
			if (splitArrowHead(syntax, source, error) != fp.pointer.notFound) return fp.string.clone("remove the space between `-` and `>`").get(fp.string.String.init);
			if (token.kind == doir.core.syntax.lexer.TokenKind.invalid) return fp.string.clone("remove this character; no token starts with it").get(fp.string.String.init);
			if (strayTerminator(syntax, source, error) != fp.pointer.notFound) return fp.string.clone("remove this extra `;`").get(fp.string.String.init);
			if (auto specific = contextHint(syntax, error).text) return fp.string.clone(specific).get(fp.string.String.init);
			immutable open = opening(syntax, error);
			if (open != fp.pointer.notFound) return fp.string.joined("insert `", source[open] == '{' ? "}" : ")", "` here to close the `", source[open .. open + 1], "` left open").get(fp.string.String.init);
			return expectedHint(error.expected);
		case SyntaxError.Kind.nesting:
			return fp.string.format("move some of these blocks or function types into declarations of their own; at most %u may nest", doir.core.limits.maxNesting).get(fp.string.String.init);
		case SyntaxError.Kind.language:
			return fp.string.clone("remove this block, or rewrite it in DOIR").get(fp.string.String.init);
		case SyntaxError.Kind.literal:
			return fp.string.clone(error.fix).get(fp.string.String.init);
	}
}

// Builds an insertion fix for `text` at `at` with DOIR spacing (tight for `,`/`)`, spaced otherwise).
private doir.core.components.source.SyntaxFix insertion(const(char)[] source, size_t reported, size_t at, string text) {
	if (text == "," || text == ")" || text == ";")
		while (at > 0 && (source[at - 1] == ' ' || source[at - 1] == '\t')) --at;
	immutable before = at > 0 ? source[at - 1] : '\n', after = at < source.length ? source[at] : '\n';
	immutable bracket = text == "(" || text == ")" || text == "}";
	immutable separator = text == "," || text == ":" || text == ";";
	immutable offset = cast(int) (cast(ptrdiff_t) at - cast(ptrdiff_t) reported);
	return doir.core.components.source.SyntaxFix(offset, offset, text, !fp.string.ascii.isWhitespace(before) && !bracket && !separator, !fp.string.ascii.isWhitespace(after) && !bracket);
}

/// The edits that `hint` states exactly for `error` in `syntax`, parsed from `source`: each token in backquotes it offers to insert, a split arrow written together, a stray `;` removed, and `;` or a line break between two declarations on one line.
/// A hint that needs the author to choose, such as "insert a type here", offers none.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   error = The syntax error to inspect.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "f : (a: T\n";
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim(source, syntax);
/// const offered = fixes(syntax, source, syntax.errors[0]);
/// assert(offered.length == 1);
/// assert(offered.items[0].text == ")");
/// ---
doir.core.components.source.SyntaxFixes fixes(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	// Each token spelled as its text in backquotes, as `=`, is one a fix can insert; a hint lists at most all of them.
	static assert(() {
		size_t count = 0;
		foreach (name; spelling) {
			if (name.length && name[0] == '`') ++count;
		}
		return count;
	}() <= doir.core.components.source.maxSyntaxFixes, "fixable token count fits in maxSyntaxFixes");
	doir.core.components.source.SyntaxFixes out_;
	if (error.kind != SyntaxError.Kind.syntax) return out_;
	immutable token = syntax.tokens[error.token];
	if (token.kind == doir.core.syntax.lexer.TokenKind.unterminated || token.kind == doir.core.syntax.lexer.TokenKind.invalid) {
		immutable head = splitArrowHead(syntax, source, error);
		if (head != fp.pointer.notFound) out_.items[out_.length++] = doir.core.components.source.SyntaxFix(cast(int) (token.start - error.at), cast(int) (head + 1 - error.at), "->");
		return out_;
	}
	immutable stray = strayTerminator(syntax, source, error);
	if (stray != fp.pointer.notFound) {
		out_.items[out_.length++] = doir.core.components.source.SyntaxFix(cast(int) (stray - error.at), cast(int) (token.start + 1 - error.at), "", title: "Remove `;`");
		return out_;
	}
	if (startsNextDeclaration(syntax, error)) {
		size_t end = token.start;
		while (end > 0 && (source[end - 1] == ' ' || source[end - 1] == '\t')) --end;
		// Both replace the spaces between the two declarations.
		immutable from = cast(int) (end - error.at), to = cast(int) (token.start - error.at);
		out_.items[out_.length++] = doir.core.components.source.SyntaxFix(from, to, ";", spaceAfter: true);
		out_.items[out_.length++] = doir.core.components.source.SyntaxFix(from, to, lineBreakBefore(syntax, error), title: "Insert a line break");
		return out_;
	}
	if (auto inserted = contextHint(syntax, error).inserted) {
		out_.items[out_.length++] = insertion(source, error.at, error.at, inserted);
		return out_;
	}
	if (contextHint(syntax, error).text !is null) return out_;
	immutable open = opening(syntax, error);
	if (open != fp.pointer.notFound) {
		out_.items[out_.length++] = insertion(source, error.at, error.at, source[open] == '{' ? "}" : ")");
		return out_;
	}
	const names = expectedNames(error.expected);
	foreach (name; names.items[0 .. names.length])
		if (name[0] == '`') out_.items[out_.length++] = insertion(source, error.at, error.at, name[1 .. $ - 1]);
	return out_;
}

// `source` from declaration `first` to `at`, the part an example rewrites, or null when it is too long or spans lines to quote.
private const(char)[] writtenSoFar(ref const Syntax syntax, const(char)[] source, uint first, uint at) {
	if (first == outsideDeclaration) return null;
	auto written = source[syntax.tokens[first].start .. at];
	written = fp.string.trimEnd(written, " \t");
	if (written.length == 0 || written.length > 48 || fp.string.contains(written, "\n", 0)) return null;
	return written;
}

/// Writes an explanation of `error` in `syntax`, parsed from `source`, for someone new to DOIR, to a new fp string: how DOIR writes what the parse was reading, with an example, quoting the declaration where that helps.
/// A diagnostic shows it as its closing note, after the hint.
/// Returns null if allocation fails.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   error = The syntax error to inspect.
///
/// Returns: The resulting text.
/// Examples:
/// ---
/// static import fp.string;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "stack : namespace {\n}\n";
/// static import doir.core.syntax.parser;
/// cast(void) doir.core.syntax.parser.skim(source, syntax);
/// auto note = explain(syntax, source, syntax.errors[0]);
/// scope(exit) fp.string.free(note);
/// assert(fp.string.contains(fp.string.slice(note), "`stack : namespace = {`", 0));
/// ---
fp.string.String explain(ref const Syntax syntax, const(char)[] source, SyntaxError error) {
	final switch (error.kind) {
		case SyntaxError.Kind.syntax:
			break;
		case SyntaxError.Kind.nesting:
			return fp.string.clone("Each block or function type written inside another adds a level. Declaring the inner ones separately, under names of their own, keeps the nesting shallow.").get(fp.string.String.init);
		case SyntaxError.Kind.language:
			return fp.string.clone("A `language` block holds code in another language for a frontend to translate into DOIR, and this compiler has no frontend for that language.").get(fp.string.String.init);
		case SyntaxError.Kind.literal:
			return fp.string.clone("DOIR stores every constant exactly, so a constant it cannot store exactly is an error rather than being rounded or cut short.").get(fp.string.String.init);
	}
	immutable token = syntax.tokens[error.token];
	if (token.kind == doir.core.syntax.lexer.TokenKind.unterminated) return fp.string.clone("Everything from where it starts to the end of the file was read as part of it, so errors reported after it may go away once it is closed.").get(fp.string.String.init);
	if (splitArrowHead(syntax, source, error) != fp.pointer.notFound) return fp.string.clone("An arrow is the two characters `->` written together, as in `(a: std.u8) -> std.u8`. With a space between them, DOIR reads `-` and `>` as two characters, and neither means anything alone.").get(fp.string.String.init);
	if (startsNextDeclaration(syntax, error)) return fp.string.clone("A declaration ends at the end of its line or at `;`, so the next one cannot start on the same line until something ends this one, as in `a : std.u8 = 1; b : std.u8 = 2`.").get(fp.string.String.init);
	if (strayTerminator(syntax, source, error) != fp.pointer.notFound) return fp.string.clone("A declaration ends at the first `;` or line break after it, so a second `;` has no declaration to end. One is enough, as in `count : std.u8 = 5;`, and none is needed at the end of a line.").get(fp.string.String.init);
	if (token.kind == doir.core.syntax.lexer.TokenKind.invalid) return fp.string.clone("DOIR code is made of names, constants, comments and the punctuation `:`, `=`, `,`, `.`, `(`, `)`, `{`, `}`, `->` and `;`. A stray character is often left over from another language or from pasted text.").get(fp.string.String.init);
	final switch (error.where) {
		case Reading.declaration, Reading.colon, Reading.type, Reading.afterType, Reading.value, Reading.afterValue:
			return explainDeclaration(syntax, source, error, token);
		case Reading.parameter, Reading.parameterColon, Reading.parameterType, Reading.afterParameter, Reading.parameterDefault, Reading.returnType, Reading.callArgument, Reading.block, Reading.language:
			return explainCompound(error.where);
	}
}

private fp.string.String explainDeclaration(ref const Syntax syntax, const(char)[] source, SyntaxError error, doir.core.syntax.lexer.Token token) {
	switch (error.where) {
		case Reading.declaration:
			return fp.string.clone("Each line of DOIR declares one name, written `name : type = value`, as in `count : std.u8 = 5`; the `= value` part is optional. A line starts with the name it declares.").get(fp.string.String.init);
		case Reading.colon:
			if (token.kind == doir.core.syntax.lexer.TokenKind.equals) return fp.string.clone("Every declaration names its type between its name and `=`, as in `count : std.u8 = 5`. Write `_` as the type to have the compiler work it out: `count : _ = 5`.").get(fp.string.String.init);
			return fp.string.clone("A declaration's name is followed by `:` and its type, as in `count : std.u8`. A name cannot contain spaces; join words with `_`, as in `item_count`.").get(fp.string.String.init);
		case Reading.type:
			if (token.kind == doir.core.syntax.lexer.TokenKind.equals) return fp.string.clone("Every declaration names its type between `:` and `=`. Write `_` there to have the compiler work the type out, as in `count : _ = 5`.").get(fp.string.String.init);
			return fp.string.clone("After `:` comes the declared type: a name such as `std.u8` or `namespace`, or a function type such as `(a: std.u8) -> std.u8`.").get(fp.string.String.init);
		case Reading.afterType:
			if (startsValue(token.kind)) {
				const written = writtenSoFar(syntax, source, error.declaration, error.at);
				const what = token.kind == doir.core.syntax.lexer.TokenKind.leftBrace ? "A block in braces is a value, and a declaration's value" : "A declaration's value";
				const next = token.kind == doir.core.syntax.lexer.TokenKind.leftBrace ? "{" : doir.core.syntax.lexer.text(token, source);
				if (written is null || next.length > 32) return fp.string.joined(what, " comes after `=`, as in `count : std.u8 = 5`.").get(fp.string.String.init);
				return fp.string.joined(what, " comes after `=`: write `", written, " = ", next, "`.").get(fp.string.String.init);
			}
			return fp.string.clone("A declaration ends at the end of its line or at `;`. Between its type and its end there can only be `=` and a value, as in `count : std.u8 = 5`; anything else goes on a line of its own.").get(fp.string.String.init);
		case Reading.value:
			return fp.string.clone("After `=` comes the declaration's value: a constant such as `5` or `\"text\"`, the name of another declaration, a call such as `add(a, b)`, a block in braces, or a function type. To declare a name without a value, leave out the `=`.").get(fp.string.String.init);
		default:
			return fp.string.clone("A declaration holds one value and ends at the end of its line or at `;`. Put the next declaration on a line of its own, or separate the two with `;`.").get(fp.string.String.init);
	}
}

private fp.string.String explainCompound(Reading where) {
	switch (where) {
		case Reading.parameter:
			return fp.string.clone("A function type lists its parameters between `(` and `)`, each written `name : type` and separated by `,`, as in `(a: std.u8, b: std.u8) -> std.u8`; `()` takes none.").get(fp.string.String.init);
		case Reading.parameterColon:
			return fp.string.clone("Each parameter is written `name : type`, as in `(count: std.u8)`, so its name needs `:` and a type after it.").get(fp.string.String.init);
		case Reading.parameterType:
			return fp.string.clone("A parameter's type follows its `:`, as in `(count: std.u8)`.").get(fp.string.String.init);
		case Reading.afterParameter:
			return fp.string.clone("Separate parameters with `,` and close the list with `)`, as in `(a: std.u8, b: std.u8)`. A default value follows `=`, as in `(a: std.u8 = 0)`.").get(fp.string.String.init);
		case Reading.parameterDefault:
			return fp.string.clone("A parameter's default value is a constant or the name of a declaration, as in `(a: std.u8 = 0)`.").get(fp.string.String.init);
		case Reading.returnType:
			return fp.string.clone("After `->` comes the type the function returns, as in `(a: std.u8) -> std.u8`, or `_` to have the compiler work it out.").get(fp.string.String.init);
		case Reading.callArgument:
			return fp.string.clone("A call's arguments are names of declarations, separated by `,`, as in `add(a, b)`. To pass a constant, declare it first, as in `five : std.u8 = 5`, and pass `five`.").get(fp.string.String.init);
		case Reading.block:
			return fp.string.clone("Every `{` needs a matching `}`. The declarations between them belong to the block, one per line or separated by `;`.").get(fp.string.String.init);
		default:
			return fp.string.clone("A `language` block is written `language \"name\" { ... }` or `language \"name\" \"\"\"...\"\"\"`: the language's name in quotes, then its code in braces or raw quotes.").get(fp.string.String.init);
	}
}


