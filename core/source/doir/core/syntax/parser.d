/// The recursive-descent parser over the lexer's tokens (`roadmap.md` Phase 2), its rules named as `doir.peg`'s so the two can be diffed: `_` skips newlines and trivia, `wsc` trivia only, and each rule restores the token position when it fails, as PEG does.
///
/// It runs in two modes.
/// `skim` parses a whole file into one `Record` per declaration, in preorder, with the declaration's tokens and its hash, and the syntax errors it recovered from; it reads only the tokens, so files can be skimmed in parallel.
/// `describe` parses one record's tokens again into the writes that make its components, skipping its nested block, whose declarations have records of their own; it touches no store, so workers can run it, and `apply` replays the writes through `doir.core.builders`.
/// `build` is the two together.
/// The input commit (`doir.source`) matches records against the previous parse and builds only the ones that are new or changed.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("x : std.u8 = 5\nns : namespace = {\n\ty : T\n}\n", syntax));
/// assert(fp.dynarray.size(syntax.records) == 3);
/// assert(syntax.records[1].end == 3);
/// assert(fp.dynarray.size(syntax.errors) == 0);
/// ---
module doir.core.syntax.parser;

static import core.atomic;
static import diagnose;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.limits;
static import doir.core.strings;
public import doir.core.syntax.errors;
static import doir.core.syntax.lexer;
public import doir.core.syntax.literals;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import fp.string.numbers;
static import fp.string.utf;
static import std.typecons;

version(unittest) static import bc.platform;
version(unittest) static import fp.testing;

/// Re-exports `doir.core.syntax.errors.free` alongside `free(ref Description)`.
alias free = doir.core.syntax.errors.free;
/// Re-exports `doir.core.syntax.errors.describe` alongside `describe(ref const Syntax, ...)`.
alias describe = doir.core.syntax.errors.describe;

@nogc nothrow:


// --- the parser --------------------------------------------------------------

/// What `build` writes into: the store, the declaration's entity, and the entities the parse made for it besides its nested declarations (its function types and parameters), reused in order so a rebuild keeps their ids.
struct Builder {
	ecrs.context.Context* store; /// The store.
	doir.core.strings.Strings* strings; /// Where names and string literals are interned.
	ecrs.registry.EntityId declaration = ecrs.registry.invalidEntity; /// The declaration's entity, with no parsed components.
	const(ecrs.registry.EntityId)[] reuse; /// Entities to build parts into before making new ones; each must have no parsed components.
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) parts; /// Out: every part built, in order, parents first; an fp dynarray the caller frees.
	diagnose.LineColumnRange annotation; /// Out: the declaration's `SourceAnnotation`, if `annotated`.
	bool annotated; /// Out: whether it has one.
}

/// How a `Write` names the declaration it describes; its parts are numbered from `firstPart`, in the order the parse made them.
enum ecrs.registry.EntityId declarationRef = 1;
/// How a `Write` names the declaration's first part.
enum ecrs.registry.EntityId firstPart = 2;

/// A recorded write's type: an interned name, or one of the declaration's parts, a function type written in place.
struct TypeRef {
	doir.core.strings.StringId name; /// The type's name, when `part` is `invalidEntity`.
	ecrs.registry.EntityId part = ecrs.registry.invalidEntity; /// The function type, as a `Write` names a part.
}

/// Controls how `skim` handles embedded `language "name" { ... }` blocks (`I-Language`).
enum LanguageMode : ubyte {
	reject, /// Report `SyntaxError.Kind.language` (core profile default).
	record, /// Record each `language` block as a declaration with `LanguageBlock` for frontend expansion.
}

/// One store write `describe` records and `apply` replays: which `doir.core.builders` call it is, on which of the declaration's entities, and with what.
struct Write {
	/// The builder it replays.
	enum Kind : ubyte { span, inPlaceFunctionType, parameter, defaultValue, defaultName, returnType, functionType, valueless, constant, namespace, aggregate, block, call, alias_, reference, flags, languageBlock }
	Kind kind; /// Which.
	ecrs.registry.EntityId target; /// `declarationRef` or a part.
	ecrs.registry.EntityId other = ecrs.registry.invalidEntity; /// An in-place function type's owner, or a parameter's function type.
	TypeRef type; /// The type, for the writes that give one.
	doir.core.strings.StringId name; /// A parameter's name, a default's, alias's or reference's target, or a call's callee.
	doir.core.components.ast.ConstantVal value; /// A constant, or a parameter's default.
	uint flags; /// For `flags`.
	uint from; /// A span's start from its parent's start, or a call's first argument index in `Description.arguments`.
	uint count; /// A span's length, or a call's argument count in `Description.arguments`.
}

/// What `describe` records of one declaration: the writes `build` would make, in order, and how many part entities they need.
/// Plain data, released by `free`; it holds no entity, so any thread may make one.
struct Description {
	fp.dynarray.DynamicArray!Write writes; /// In order; an fp dynarray.
	fp.dynarray.DynamicArray!(doir.core.strings.StringId) arguments; /// Calls' arguments, which `Write.from` and `Write.count` slice; an fp dynarray.
	uint parts; /// The part entities the writes name, from `firstPart`.
	diagnose.LineColumnRange annotation; /// The declaration's `SourceAnnotation`, if `annotated`.
	bool annotated; /// Whether it has one.
}

/// Releases `d`'s arrays, leaving it empty.
///
/// Params:
///   description = The recorded declaration description.
/// Examples:
/// ---
/// Description description;
/// free(description);
/// assert(description.writes.isNull);
/// ---
void free(ref Description description) {
	fp.dynarray.free(description.writes);
	fp.dynarray.free(description.arguments);
	description = Description.init;
}

private struct Parser {
	const(char)[] source;
	const(doir.core.syntax.lexer.Token)[] tokens;
	size_t pos;
	uint furthest; // byte offset of the furthest failure in the current statement
	uint furthestToken;
	bool failed; // whether any failure was noted in the current statement
	uint expected; // the kinds tried at `furthest`, as `SyntaxError.expected`
	Reading where; // what the rules are reading now
	Reading furthestWhere; // what they were reading at `furthest`
	uint declaration = outsideDeclaration; // the first token of the innermost declaration being read
	uint furthestDeclaration = outsideDeclaration; // `declaration` at `furthest`
	bool tooDeep;
	bool refused; // an allocation was refused; every rule stops and the entry point returns false
	uint depth;
	Syntax* syntax; // skimming
	Description* description; // describing a record to build; null while skimming or validating
	doir.core.strings.Strings* strings; // where a description's names are interned
	const(Record)* record; // the record being built
	uint currentRecord; // the record being skimmed
	LanguageMode languageMode = LanguageMode.reject; // whether `language` blocks are recorded or rejected
}

private bool refuse(ref Parser parser) {
	parser.refused = true;
	return false;
}

private void note(ref Parser parser, doir.core.syntax.lexer.TokenKind expected) {
	static assert(doir.core.syntax.lexer.TokenKind.max < SyntaxError.expected.sizeof * 8, "SyntaxError.expected holds a bit per TokenKind");
	assert(parser.pos < parser.tokens.length, "a failure noted past the end token");
	immutable token = parser.tokens[parser.pos];
	// `_` and `wsc` try a comment between any two tokens, so an unclosed one fails at its end wherever it is.
	immutable reached = token.attempted == expected || token.attempted == doir.core.syntax.lexer.TokenKind.longComment;
	immutable atEndOfUnterminated = token.kind == doir.core.syntax.lexer.TokenKind.unterminated && reached;
	immutable at = atEndOfUnterminated ? token.start + token.length : token.start;
	if (parser.failed && at == parser.furthest) parser.expected |= 1u << expected;
	else if (!parser.failed || at > parser.furthest) parser.expected = 1u << expected;
	if (!parser.failed || at >= parser.furthest) {
		parser.furthest = at;
		parser.furthestToken = cast(uint) parser.pos;
		parser.furthestWhere = parser.where;
		parser.furthestDeclaration = parser.declaration;
		parser.failed = true;
	}
	assert((parser.failed && (parser.expected & (1u << expected)) != 0) || at < parser.furthest, "a failure at the furthest point that forgot what was expected");
}

private bool currentIs(ref Parser parser, doir.core.syntax.lexer.TokenKind kind) {
	assert(parser.pos < parser.tokens.length, "reading past the end token");
	if (parser.tokens[parser.pos].kind == kind) return true;
	note(parser, kind);
	return false;
}

private bool atWord(ref Parser parser, doir.core.syntax.lexer.TokenKind kind, const(char)[] word) {
	assert(parser.pos < parser.tokens.length, "reading past the end token, or for no word");
	assert(word.length > 0, "reading past the end token, or for no word");

	immutable token = parser.tokens[parser.pos];
	if (token.kind == kind && doir.core.syntax.lexer.text(token, parser.source) == word) return true;
	note(parser, kind);
	return false;
}

// `wsc`
private void skipTrivia(ref Parser parser) {
	assert(parser.pos < parser.tokens.length, "skipping trivia past the end token");
	while (doir.core.syntax.lexer.isTrivia(parser.tokens[parser.pos].kind)) ++parser.pos;
	// The end token is no trivia, so the skip stops on it at the latest.
	assert(parser.pos < parser.tokens.length, "skipped past the end token");
}

// `_`
private void skipBlank(ref Parser parser) {
	assert(parser.pos < parser.tokens.length, "skipping blanks past the end token");
	while (doir.core.syntax.lexer.isTrivia(parser.tokens[parser.pos].kind) || parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.newline) ++parser.pos;
	assert(parser.pos < parser.tokens.length, "skipped past the end token");
}

// The byte offset after the last non-trivia token before `parser.pos`.
private uint lastEnd(ref Parser parser, size_t from) {
	size_t i = parser.pos;
	while (i > from && (doir.core.syntax.lexer.isTrivia(parser.tokens[i - 1].kind) || parser.tokens[i - 1].kind == doir.core.syntax.lexer.TokenKind.newline)) --i;
	assert(i > 0, "the end of a statement before the first token");
	assert(i <= parser.tokens.length, "the end of a statement before the first token");

	immutable token = parser.tokens[i - 1];
	assert(token.start + token.length <= parser.source.length, "a token past the source");
	return token.start + token.length;
}

private bool enter(ref Parser parser) {
	if (parser.depth >= doir.core.limits.maxNesting) {
		parser.tooDeep = true;
		return false;
	}
	++parser.depth;
	assert(parser.depth <= doir.core.limits.maxNesting, "nested past doir.core.limits.maxNesting (IL-Nest)");
	return true;
}

private void error(ref Parser parser, SyntaxError.Kind kind, uint at, uint token, string message = null, string fix = null, uint expected = 0) {
	if (parser.syntax is null) return;
	assert(at <= parser.source.length, "an error past the source or its tokens");
	assert(token < parser.tokens.length, "an error past the source or its tokens");

	auto entity = SyntaxError(kind, at, token, message, fix, expected);
	if (kind == SyntaxError.Kind.syntax) {
		entity.where = parser.furthestWhere;
		entity.declaration = parser.furthestDeclaration;
	}
	if (!fp.dynarray.pushBack(parser.syntax.errors, entity)) parser.refused = true;
}

// The intern functions return `refused` and set `parser.refused` if allocation fails.
private doir.core.strings.StringId intern(ref Parser parser, size_t token) {
	assert(token < parser.tokens.length, "interning a token past the end, or with no strings");
	assert(parser.strings !is null, "interning a token past the end, or with no strings");

	immutable id = internSpelling(doir.core.syntax.lexer.text(parser.tokens[token], parser.source), *parser.strings);
	if (id == doir.core.strings.refused) parser.refused = true;
	return id;
}

private doir.core.strings.StringId intern(ref Parser parser, const(char)[] spelled) {
	immutable id = doir.core.strings.intern(*parser.strings, spelled);
	if (id == doir.core.strings.refused) parser.refused = true;
	return id;
}

private bool record(ref Parser parser, Write write) {
	assert(parser.description !is null, "recording a write while not describing");
	return fp.dynarray.pushBack(parser.description.writes, write) || refuse(parser);
}

private bool setSpan(ref Parser parser, ecrs.registry.EntityId entity, uint parentStart, uint start, uint end) {
	assert(parentStart <= start, "a span before its parent, ending before it starts, or past the source");
	assert(start <= end, "a span before its parent, ending before it starts, or past the source");
	assert(end <= parser.source.length, "a span before its parent, ending before it starts, or past the source");

	auto write = Write(kind: Write.Kind.span, target: entity);
	write.from = start - parentStart;
	write.count = end - start;
	return record(parser, write);
}

/// A contiguous `Path <- Identifier ('.' Identifier)*` slice in `parser.source`.
private struct ParsedPath {
	uint startByte;
	uint endByte;
	bool present;
}

// `Path <- Identifier ('.' Identifier)*`: contiguous tokens with no intervening trivia.
private ParsedPath parsePath(ref Parser parser) {
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.identifier)) return ParsedPath.init;
	immutable first = parser.tokens[parser.pos++];
	uint end = first.start + first.length;
	while (parser.pos + 1 < parser.tokens.length
		&& parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.dot
		&& parser.tokens[parser.pos].start == end
		&& parser.tokens[parser.pos + 1].kind == doir.core.syntax.lexer.TokenKind.identifier
		&& parser.tokens[parser.pos + 1].start == end + 1) {
		immutable segment = parser.tokens[parser.pos + 1];
		end = segment.start + segment.length;
		parser.pos += 2;
	}
	return ParsedPath(first.start, end, true);
}

private doir.core.strings.StringId internPath(ref Parser parser, ParsedPath path) {
	assert(path.present, "interning an absent path");
	assert(path.endByte <= parser.source.length, "interning an out-of-range path");
	assert(parser.strings !is null, "interning a path with no strings");
	immutable id = internSpelling(parser.source[path.startByte .. path.endByte], *parser.strings);
	if (id == doir.core.strings.refused) parser.refused = true;
	return id;
}

/// A parsed type position: a path, or a function type written in place.
private struct ParsedType {
	ParsedPath name; // the path, or !present
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity; // while building, the function type
}

private bool isName(ref Parser parser, ParsedType type, const(char)[] word) {
	assert(!type.name.present || type.name.endByte <= parser.source.length, "a type named by a path past the source");
	return type.name.present && parser.source[type.name.startByte .. type.name.endByte] == word;
}

// Calls `f` with the type as a `Write` holds it: the interned path or function type part.
// False on refused interning.
private bool withType(alias fixItem)(ref Parser parser, ParsedType type) {
	if (type.entity != ecrs.registry.invalidEntity) return fixItem(TypeRef(doir.core.strings.unnamed, type.entity));
	immutable name = internPath(parser, type.name);
	return name != doir.core.strings.refused && fixItem(TypeRef(name));
}

/// A parsed constant's payload.
private struct ParsedConstant {
	doir.core.components.ast.ConstantVal value;
}

// `Constant <- '-'? FloatConstant / '-'? IntegerConstant / RawString / '"' StringChar* '"' / '\'' StringChar '\''`
private bool parseIntegerConstant(ref Parser parser, doir.core.syntax.lexer.Token token, const(char)[] spelled, ref doir.core.components.ast.ConstantVal outValue) {
	immutable negative = spelled.length > 0 && spelled[0] == '-';
	immutable parsed = integerValue(spelled);
	if (!parsed.overflow) {
		immutable isNegative = negative && parsed.value != 0;
		outValue = isNegative ? doir.core.components.ast.negativeIntegerConstant(parsed.value) : doir.core.components.ast.integerConstant(parsed.value);
		return true;
	}
	doir.core.wide_numbers.U128 wideMag;
	bool wideNeg;
	bool wideOverflow;
	wideNeg = false;
	wideOverflow = false;
	doir.core.wide_numbers.parseInteger128(spelled, wideMag, wideNeg, wideOverflow);
	if (wideOverflow) {
		error(parser, SyntaxError.Kind.literal, token.start, cast(uint) parser.pos, "V-Literal: an integer literal must fit in 128 bits", negative ? "write a value at or above -2^127" : "write a value below 2^128");
		return true;
	}
	if (parser.description !is null) {
		immutable encoded = doir.core.wide_numbers.u128ToBytes(wideNeg ? doir.core.wide_numbers.negU128(wideMag) : wideMag);
		immutable wideId = intern(parser, cast(const(char)[]) encoded[]);
		if (wideId == doir.core.strings.refused) return false;
		outValue = wideNeg ? doir.core.components.ast.wideNegativeIntegerConstant(wideId) : doir.core.components.ast.wideIntegerConstant(wideId);
	}
	return true;
}

private bool parseFloatConstant(ref Parser parser, const(char)[] spelled, ref doir.core.components.ast.ConstantVal outValue) {
	fp.string.String cleaned;
	scope(exit) fp.string.free(cleaned);
	const(char)[] digits = spelled;
	if (fp.string.find(spelled, "_") != fp.pointer.notFound) {
		if (!stripNumericUnderscores(spelled, cleaned)) return refuse(parser);
		digits = fp.string.slice(cleaned);
	}
	// The lexer admits only spellings `parseFloat` reads, so null means copying a long literal was refused (V-Literal rounds the rest).
	immutable value = fp.string.numbers.parseFloat(digits);
	if (value.isNull) return refuse(parser);
	immutable rawText = intern(parser, digits);
	if (rawText == doir.core.strings.refused) return false;
	outValue = doir.core.components.ast.floatConstant(value.get.value, rawText);
	return true;
}

private std.typecons.Nullable!ParsedConstant constant(ref Parser parser) {
	immutable token = parser.tokens[parser.pos];
	const spelled = doir.core.syntax.lexer.text(token, parser.source);
	ParsedConstant out_;
	switch (token.kind) {
		case doir.core.syntax.lexer.TokenKind.float_:
			if (parser.description is null) break;
			if (!parseFloatConstant(parser, spelled, out_.value)) return typeof(return).init;
			break;
		case doir.core.syntax.lexer.TokenKind.integer:
			if (!parseIntegerConstant(parser, token, spelled, out_.value)) return typeof(return).init;
			break;
		case doir.core.syntax.lexer.TokenKind.rawString, doir.core.syntax.lexer.TokenKind.string_:
			const content = token.kind == doir.core.syntax.lexer.TokenKind.rawString ? rawContent(spelled) : spelled[1 .. $ - 1];
			if (parser.description is null) {
				if (token.kind == doir.core.syntax.lexer.TokenKind.string_) {
					immutable problem = decodeString(content, null).error;
					if (problem !is null) error(parser, SyntaxError.Kind.literal, token.start, cast(uint) parser.pos, problem, "keep `\\x` and octal escapes at or below 0xFF, and `\\u` and `\\U` escapes to Unicode scalar values");
				}
				break;
			}
			doir.core.strings.StringId bytes;
			if (token.kind == doir.core.syntax.lexer.TokenKind.rawString) bytes = intern(parser, content);
			else {
				fp.string.String decoded;
				scope(exit) fp.string.free(decoded);
				if (decodeString(content, &decoded).refused) {
					cast(void) refuse(parser);
					return typeof(return).init;
				}
				bytes = intern(parser, fp.string.slice(decoded));
			}
			if (bytes == doir.core.strings.refused) return typeof(return).init;
			out_.value = doir.core.components.ast.bytesConstant(bytes);
			break;
		case doir.core.syntax.lexer.TokenKind.character:
			size_t i = 1;
			immutable decoded = stringChar(spelled, i);
			out_.value = doir.core.components.ast.integerConstant(decoded.value);
			if (decoded.overflow) error(parser, SyntaxError.Kind.literal, token.start, cast(uint) parser.pos, "V-Literal: a character literal must be a Unicode scalar value", "use a code point up to U+10FFFF, outside the surrogates U+D800 to U+DFFF");
			break;
		default:
			foreach (kind; [doir.core.syntax.lexer.TokenKind.float_, doir.core.syntax.lexer.TokenKind.integer, doir.core.syntax.lexer.TokenKind.rawString, doir.core.syntax.lexer.TokenKind.string_, doir.core.syntax.lexer.TokenKind.character]) note(parser, kind);
			return typeof(return).init;
	}
	++parser.pos;
	return typeof(return)(out_);
}

// Parses in skimming mode and rewinds, so a build makes no part for a function type that does not parse whole.
private bool validates(alias rule)(ref Parser parser) {
	immutable save = parser.pos;
	auto build = parser.description;
	parser.description = null;
	immutable ok = rule(parser);
	parser.description = build;
	build = null; // dscanner false positive: mutable pointer cannot be const
	parser.pos = save;
	return ok;
}

// `Type <- FunctionType / Identifier`; a function type is built as a part owned by `owner`, whose span starts at `ownerStart`.
private std.typecons.Nullable!ParsedType type(ref Parser parser, ecrs.registry.EntityId owner, uint ownerStart) {
	if (parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.leftParen) {
		if (parser.description is null) {
			if (functionType(parser, ecrs.registry.invalidEntity, 0)) return typeof(return)(ParsedType.init);
		} else if (validates!(q => functionType(q, ecrs.registry.invalidEntity, 0))(parser)) {
			immutable start = parser.tokens[parser.pos].start;
			// The next part, which `apply` makes or reuses.
			immutable entity = cast(ecrs.registry.EntityId) (firstPart + parser.description.parts++);
			immutable typeName = intern(parser, "type");
			if (typeName == doir.core.strings.refused) return typeof(return).init;
			if (!record(parser, Write(kind: Write.Kind.inPlaceFunctionType, target: entity, type: TypeRef(typeName), other: owner))) return typeof(return).init;
			if (!functionType(parser, entity, start)) {
				assert(parser.refused, "validated function type did not build");
				return typeof(return).init;
			}
			if (!setSpan(parser, entity, ownerStart, start, lastEnd(parser, 0))) return typeof(return).init;
			return typeof(return)(ParsedType(ParsedPath.init, entity));
		}
		if (parser.refused) return typeof(return).init;
	}
	immutable path = parsePath(parser);
	if (!path.present) return typeof(return).init;
	return typeof(return)(ParsedType(path));
}

// 'deduced' _ 'type' _, a parameter type deduced from its argument: whether it was there, consumed.
private bool consumeDeducedType(ref Parser parser) {
	if (!atWord(parser, doir.core.syntax.lexer.TokenKind.keyword, "deduced")) return false;
	immutable save = parser.pos;
	++parser.pos;
	skipBlank(parser);
	if (!atWord(parser, doir.core.syntax.lexer.TokenKind.identifier, "type")) {
		parser.pos = save;
		return false;
	}
	++parser.pos;
	skipBlank(parser);
	return true;
}

// 'comptime' _ followed by the start of a type (`Identifier` or `(`): per-parameter comptime stage without reserving `comptime`.
private bool consumeComptimeStage(ref Parser parser) {
	if (!atWord(parser, doir.core.syntax.lexer.TokenKind.identifier, "comptime")) return false;
	immutable save = parser.pos;
	++parser.pos;
	skipBlank(parser);
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.identifier)
		&& !currentIs(parser, doir.core.syntax.lexer.TokenKind.leftParen)) {
		parser.pos = save;
		return false;
	}
	return true;
}

private bool recordParameterDefault(ref Parser parser, ecrs.registry.EntityId entity, ref const ParsedConstant defaultConstant, ref const ParsedPath defaultName) {
	if (defaultName.present) {
		immutable value = internPath(parser, defaultName);
		return value != doir.core.strings.refused && record(parser, Write(kind: Write.Kind.defaultName, target: entity, name: value));
	}
	auto write = Write(kind: Write.Kind.defaultValue, target: entity);
	write.value = defaultConstant.value;
	return record(parser, write);
}

// `parameter <- Identifier _ ':'_ deducible_type`; `deducible_type <- ('deduced' _ 'type' _) / (('comptime' _)? Type _ ('='_ (Constant / Identifier) _)?)`
private bool parameter(ref Parser parser, ecrs.registry.EntityId functionType, uint ftStart) {
	immutable start = parser.pos;
	parser.where = Reading.parameter;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.identifier)) return false;
	immutable name = cast(uint) parser.pos++;
	skipBlank(parser);
	parser.where = Reading.parameterColon;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.colon)) { parser.pos = start; return false; }
	++parser.pos;
	skipBlank(parser);
	parser.where = Reading.parameterType;

	immutable deduced = consumeDeducedType(parser);
	immutable comptimeStage = !deduced && consumeComptimeStage(parser);

	ParsedType paramType;
	ParsedConstant defaultConstant;
	ParsedPath defaultName;
	bool hasDefault = false;
	// The parameter's entity is taken before its type's, so its parts stay parent-first; `apply` makes or reuses the next.
	immutable entity = parser.description is null ? ecrs.registry.invalidEntity : cast(ecrs.registry.EntityId) (firstPart + parser.description.parts++);
	if (parser.refused) return false;
	if (!deduced) {
		const parsedType = type(parser, functionType, ftStart);
		if (parsedType.isNull) {
			assert(parser.description is null || parser.refused, "parser.description is null || parser.refused");

			parser.pos = start;
			return false;
		}
		paramType = parsedType.get;
		skipBlank(parser);
		immutable save = parser.pos;
		parser.where = Reading.afterParameter;
		if (currentIs(parser, doir.core.syntax.lexer.TokenKind.equals)) {
			++parser.pos;
			skipBlank(parser);
			parser.where = Reading.parameterDefault;
			const parsedDefault = constant(parser);
			if (!parsedDefault.isNull) {
				defaultConstant = parsedDefault.get;
				hasDefault = true;
			} else if (parser.refused) return false;
			else {
				defaultName = parsePath(parser);
				hasDefault = defaultName.present;
			}
			if (hasDefault) skipBlank(parser);
			else parser.pos = save;
		}
	}
	if (parser.description is null) return true;

	immutable unnamed = doir.core.syntax.lexer.text(parser.tokens[name], parser.source) == "_";
	immutable named = unnamed ? doir.core.strings.unnamed : intern(parser, name);
	if (parser.refused) return false;
	bool ok;
	if (deduced) {
		immutable deducedType = intern(parser, doir.core.components.ast.deducedTypeName);
		ok = deducedType != doir.core.strings.refused && record(parser, Write(kind: Write.Kind.parameter, target: entity, type: TypeRef(deducedType), name: named, other: functionType));
	} else ok = withType!(token => record(parser, Write(kind: Write.Kind.parameter, target: entity, type: token, name: named, other: functionType)))(parser, paramType);
	if (ok && comptimeStage)
		ok = record(parser, Write(kind: Write.Kind.flags, target: entity, flags: doir.core.components.ast.Flags.AlwaysComptime));
	if (ok && hasDefault)
		ok = recordParameterDefault(parser, entity, defaultConstant, defaultName);
	if (!ok) return refuse(parser);
	return setSpan(parser, entity, ftStart, parser.tokens[start].start, lastEnd(parser, start));
}

// `FunctionType <- '('_ (parameter (','_ parameter)*)? ')' (_ '->'_ Type)?`; while building, its parameters and return type go on `functionType`.
private bool functionType(ref Parser parser, ecrs.registry.EntityId functionType, uint ftStart) {
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.leftParen)) return false;
	if (!enter(parser)) return false;
	scope(exit) --parser.depth;
	immutable start = parser.pos;
	++parser.pos;
	skipBlank(parser);
	immutable any = parameter(parser, functionType, ftStart);
	if (any) {
		for (;;) {
			immutable save = parser.pos;
			parser.where = Reading.afterParameter;
			if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.comma)) break;
			++parser.pos;
			skipBlank(parser);
			if (!parameter(parser, functionType, ftStart)) {
				if (parser.refused) return false;
				parser.pos = save;
				break;
			}
		}
	} else if (parser.refused) return false;
	parser.where = any ? Reading.afterParameter : Reading.parameter;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.rightParen)) {
		parser.pos = start;
		return false;
	}
	++parser.pos;
	immutable save = parser.pos;
	skipBlank(parser);
	if (currentIs(parser, doir.core.syntax.lexer.TokenKind.arrow)) {
		++parser.pos;
		skipBlank(parser);
		parser.where = Reading.returnType;
		auto returned = type(parser, functionType, ftStart);
		if (!returned.isNull) {
			if (parser.description is null || withType!(token => record(parser, Write(kind: Write.Kind.returnType, target: functionType, type: token)))(parser, returned.get)) return true;
			return refuse(parser);
		}
		if (parser.refused) return false;
	}
	parser.pos = save;
	return true;
}

/// A parsed call.
private struct ParsedCall {
	uint flags;
	ParsedPath callee;
	fp.dynarray.DynamicArray!ParsedPath arguments; // path slices, an fp dynarray
}

// `function_call <- (('flatten' / 'inline' / 'tail') _)? Path _ '('_ (Path _ (','_ Path _)*)? ')' wsc`
private bool functionCall(ref Parser parser, ref ParsedCall out_) {
	immutable start = parser.pos;
	if (parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.keyword) {
		const word = doir.core.syntax.lexer.text(parser.tokens[parser.pos], parser.source);
		if (word == "flatten") out_.flags = doir.core.components.ast.Flags.Flatten;
		else if (word == "inline") out_.flags = doir.core.components.ast.Flags.Inline;
		else if (word == "tail") out_.flags = doir.core.components.ast.Flags.Tail;
		if (out_.flags) {
			++parser.pos;
			skipBlank(parser);
		}
	} else note(parser, doir.core.syntax.lexer.TokenKind.keyword);
	out_.callee = parsePath(parser);
	if (!out_.callee.present) { parser.pos = start; return false; }
	skipBlank(parser);
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.leftParen)) { parser.pos = start; return false; }
	++parser.pos;
	skipBlank(parser);
	parser.where = Reading.callArgument;
	auto argPath = parsePath(parser);
	if (argPath.present) {
		if (!fp.dynarray.pushBack(out_.arguments, argPath)) return refuse(parser);
		skipBlank(parser);
		for (;;) {
			immutable save = parser.pos;
			if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.comma)) break;
			++parser.pos;
			skipBlank(parser);
			argPath = parsePath(parser);
			if (!argPath.present) {
				parser.pos = save;
				break;
			}
			if (!fp.dynarray.pushBack(out_.arguments, argPath)) return refuse(parser);
			skipBlank(parser);
		}
	}
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.rightParen)) { parser.pos = start; return false; }
	++parser.pos;
	skipTrivia(parser);
	return true;
}

// `Block <- '{'_ assignment* '}'`; while skimming, each failed assignment is reported and skipped.
private bool block(ref Parser parser) {
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.leftBrace)) return false;
	if (parser.description !is null) {
		// A block the skim found unclosed, as in `n : e` followed by `= {`, fails here as it did there.
		if (parser.record.blockOpen == noBlock) return false;
		assert(parser.pos == parser.record.blockOpen, "describing a block the skim did not record");
		parser.pos = parser.record.blockClose + 1;
		return true;
	}
	if (!enter(parser)) return false;
	scope(exit) --parser.depth;
	immutable start = parser.pos;
	immutable owner = parser.currentRecord;
	++parser.pos;
	skipBlank(parser);
	for (;;) {
		immutable token = parser.tokens[parser.pos].kind;
		if (token == doir.core.syntax.lexer.TokenKind.rightBrace) break;
		if (token == doir.core.syntax.lexer.TokenKind.end) {
			parser.where = Reading.block;
			note(parser, doir.core.syntax.lexer.TokenKind.rightBrace);
			parser.pos = start;
			return false;
		}
		statement(parser);
		if (parser.refused) return false;
	}
	parser.syntax.records[owner].blockOpen = cast(uint) start;
	parser.syntax.records[owner].blockClose = cast(uint) parser.pos;
	++parser.pos;
	return true;
}

/// Which `assignment_value` alternative matched.
private enum Value : ubyte { none, constant, block, call, reference, functionType }

// `change_language <- 'language' _ '"' StringChar* '"'_ matching_braces _`
private bool changeLanguage(ref Parser parser) {
	immutable start = parser.pos;
	++parser.pos;
	skipBlank(parser);
	parser.where = Reading.language;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.string_)) { parser.pos = start; return false; }
	immutable name = cast(uint) parser.pos++;
	skipBlank(parser);
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.languageBody)) { parser.pos = start; return false; }
	immutable bodyTokenIdx = cast(uint) parser.pos++;
	skipBlank(parser);
	if (parser.description is null && parser.languageMode == LanguageMode.reject) {
		error(parser, SyntaxError.Kind.language, parser.tokens[start].start, name);
		return true;
	}
	immutable bodyToken = parser.tokens[bodyTokenIdx];
	if (parser.syntax !is null) {
		immutable recordIndex = cast(uint) fp.dynarray.size(parser.syntax.records);
		if (!fp.dynarray.pushBack(parser.syntax.records, Record.init)) return refuse(parser);
		auto rec = &parser.syntax.records[recordIndex];
		rec.first = cast(uint) start;
		rec.terminator = bodyTokenIdx;
		rec.end = cast(uint) fp.dynarray.size(parser.syntax.records);
		rec.name = unnamed;
		rec.spanStart = parser.tokens[start].start;
		rec.spanEnd = bodyToken.start + bodyToken.length;
		rec.hash = hashTokens(hashStart, *parser.syntax, parser.source, rec.first, bodyTokenIdx + 1, noToken);
		return true;
	}
	if (parser.description is null) return true;
	const nameRaw = doir.core.syntax.lexer.text(parser.tokens[name], parser.source);
	const nameInner = nameRaw.length >= 2 ? nameRaw[1 .. $ - 1] : nameRaw;
	fp.string.String decodedName;
	scope(exit) fp.string.free(decodedName);
	if (decodeString(nameInner, &decodedName).refused) return refuse(parser);
	immutable langId = intern(parser, fp.string.slice(decodedName));
	if (langId == doir.core.strings.refused) return false;
	const bodyRaw = doir.core.syntax.lexer.text(bodyToken, parser.source);
	const(char)[] bodyInner = bodyRaw;
	uint bodyStart = bodyToken.start;
	if (bodyRaw.length >= 2 && bodyRaw[0] == '{' && bodyRaw[$ - 1] == '}') {
		bodyInner = bodyRaw[1 .. $ - 1];
		bodyStart += 1u;
	} else if (bodyRaw.length >= 6 && fp.string.startsWith(bodyRaw, `"""`)) {
		size_t quotes = 0;
		while (quotes < bodyRaw.length && bodyRaw[quotes] == '"') ++quotes;
		bodyInner = rawContent(bodyRaw);
		bodyStart += cast(uint) quotes;
	}
	immutable bodyId = intern(parser, bodyInner);
	if (bodyId == doir.core.strings.refused) return false;
	auto write = Write(kind: Write.Kind.languageBlock, target: declarationRef, type: TypeRef(bodyId), name: langId);
	write.from = bodyStart;
	write.count = cast(uint) bodyInner.length;
	return record(parser, write);
}

/// Where a `Record.hash` starts, before `hashTokens` mixes in its tokens.
enum ulong hashStart = 0xcbf29ce484222325;

/// Mixes into `h` tokens `from` to `to` of `syntax`, skimmed from `source`, as a `Record.hash` covers them: each record from `child` on whose first token it reaches, and those after it at its level, is one placeholder, its terminator included; trivia, newlines and semicolons are left out.
/// A hash split across several skims, as a commit that chunks a block's contents makes it, carries `h` from one to the next.
/// It cannot fail.
///
/// Params:
///   hashValue = The running hash seed.
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   from = The starting offset or source type.
///   to = The ending offset or target type.
///   child = Optional first child record index.
///
/// Returns: The computed numeric result.
/// Examples:
/// ---
/// Syntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("ns : namespace = {\n\tx : T\n}\n", syntax));
/// immutable recordIndex = syntax.records[0];
/// assert(hashTokens(hashStart, syntax, "ns : namespace = {\n\tx : T\n}\n", recordIndex.first, recordIndex.terminator, 1) == recordIndex.hash);
/// ---
ulong hashTokens(ulong hashValue, ref const Syntax syntax, const(char)[] source, size_t from, size_t to, size_t child = noToken) {
	auto records = fp.dynarray.slice(syntax.records);
	size_t tokenIndex = from;
	while (tokenIndex < to) {
		if (child < records.length && tokenIndex == records[child].first) {
			hashValue = fp.algorithms.combine(hashValue, 0x9e3779b97f4a7c15);
			immutable childTerm = records[child].terminator;
			immutable childTermKind = syntax.tokens[childTerm].kind;
			tokenIndex = (childTermKind == doir.core.syntax.lexer.TokenKind.rightBrace || childTermKind == doir.core.syntax.lexer.TokenKind.end) ? childTerm : childTerm + 1;
			child = records[child].end;
			continue;
		}
		immutable token = syntax.tokens[tokenIndex++];
		if (doir.core.syntax.lexer.isTrivia(token.kind) || token.kind == doir.core.syntax.lexer.TokenKind.newline || token.kind == doir.core.syntax.lexer.TokenKind.semicolon) continue;
		hashValue = fp.algorithms.combine(hashValue, token.kind);
		hashValue = fp.algorithms.combine(hashValue, fp.algorithms.hashShortBytes(doir.core.syntax.lexer.text(token, source)));
	}
	return hashValue;
}

// A SourceInfo token's parts: its file, first and last line and column, and whether a number needs more than 64 bits.
private struct AnnotationText {
	const(char)[] file;
	ulong[4] values;
	bool overflow;
}

// Reads SourceInfo token `s`, which the lexer has matched.
private AnnotationText readAnnotation(const(char)[] inputText) {
	AnnotationText read;
	size_t i = 1;
	// As the lexer decided: the quoted form only if the first quote after `<"` is followed by `:`.
	immutable quote = inputText[1] == '"' ? fp.string.find(inputText, "\"", 2) : fp.pointer.notFound;
	if (quote != fp.pointer.notFound && quote + 1 < inputText.length && inputText[quote + 1] == ':') {
		read.file = inputText[2 .. quote];
		i = quote + 2;
	} else {
		immutable colon = fp.string.find(inputText, ":", 1);
		read.file = inputText[1 .. colon];
		i = colon + 1;
	}
	foreach (part; 0 .. 2) {
		immutable first = doir.core.syntax.lexer.integerEnd(inputText, i);
		immutable firstParsed = integerValue(inputText[i .. first]);
		read.values[part * 2] = firstParsed.value;
		read.overflow |= firstParsed.overflow;
		i = first;
		read.values[part * 2 + 1] = read.values[part * 2];
		if (inputText[i] == '-') {
			immutable second = doir.core.syntax.lexer.integerEnd(inputText, i + 1);
			if (second != fp.pointer.notFound) {
				immutable secondParsed = integerValue(inputText[i + 1 .. second]);
				read.values[part * 2 + 1] = secondParsed.value;
				read.overflow |= secondParsed.overflow;
				i = second;
			}
		}
		++i;
	}
	return read;
}

// SourceInfo's location, its file name interned.
// Null if interning is refused.
private std.typecons.Nullable!(diagnose.LineColumnRange) annotation(ref Parser parser, size_t token) {
	const read = readAnnotation(doir.core.syntax.lexer.text(parser.tokens[token], parser.source));
	immutable name = intern(parser, read.file);
	if (name == doir.core.strings.refused) return typeof(return).init;
	return typeof(return)(diagnose.LineColumnRange(doir.core.strings.text(*parser.strings, name),
		diagnose.LineColumn(cast(size_t) read.values[0], cast(size_t) read.values[2]), diagnose.LineColumn(cast(size_t) read.values[1], cast(size_t) read.values[3])));
}

// What an assignment's value parsed into, for `assignment` to describe.
private struct ParsedValue {
	ParsedConstant constant;
	ParsedCall call;
	ParsedPath reference;
}

// Parses `=` and a constant, block, call, reference, or function type into `out_`; returns `Value.none` on miss or refusal.
private Value assignmentValue(ref Parser parser, ecrs.registry.EntityId entity, ParsedType declared, uint declStart, ref ParsedValue out_) {
	immutable beforeValue = parser.pos;
	skipBlank(parser);
	parser.where = Reading.afterType;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.equals)) {
		parser.pos = beforeValue;
		return Value.none;
	}
	Value value = Value.none;
	++parser.pos;
	skipBlank(parser);
	parser.where = Reading.value;
	const parsedConstant = constant(parser);
	if (!parsedConstant.isNull) {
		out_.constant = parsedConstant.get;
		value = Value.constant;
	} else if (block(parser)) value = Value.block;
	else if (functionCall(parser, out_.call)) value = Value.call;
	else if ((out_.reference = parsePath(parser)).present) value = Value.reference;
	else if (parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.leftParen) {
		if (parser.description is null) {
			if (functionType(parser, ecrs.registry.invalidEntity, 0)) value = Value.functionType;
		} else if (validates!(q => functionType(q, ecrs.registry.invalidEntity, 0))(parser)) {
			if (!withType!(token => record(parser, Write(kind: Write.Kind.functionType, target: entity, type: token)))(parser, declared)) {
				cast(void) refuse(parser);
				return Value.none;
			}
			if (!functionType(parser, entity, declStart)) {
				assert(parser.refused, "validated function type did not build");
				return Value.none;
			}
			value = Value.functionType;
		}
	}
	if (parser.refused) return Value.none;
	if (value == Value.none) parser.pos = beforeValue;
	else if (value != Value.call) skipTrivia(parser);
	return value;
}

// Fills skimmed record `r`, the assignment from token `first` to `terminator`, named by token `name`, its source annotation token `info` checked (`AT-Source`).
private void fillRecord(ref Parser parser, uint recordIndex, uint first, uint terminator, uint name, uint info, size_t spanStart, size_t spanEnd) {
	if (info != noToken && readAnnotation(doir.core.syntax.lexer.text(parser.tokens[info], parser.source)).overflow)
		error(parser, SyntaxError.Kind.literal, parser.tokens[info].start, info, "AT-Source: a source annotation's lines and columns must fit in 64 bits", "write the line and column where the declaration is in its file");
	auto record = &parser.syntax.records[recordIndex];
	record.first = first;
	record.terminator = terminator;
	record.end = cast(uint) fp.dynarray.size(parser.syntax.records);
	record.name = doir.core.syntax.lexer.text(parser.tokens[name], parser.source) == "_" ? unnamed : name;
	record.spanStart = cast(uint) spanStart;
	record.spanEnd = cast(uint) spanEnd;
	record.hash = hashTokens(hashStart, *parser.syntax, parser.source, record.first, record.terminator, recordIndex + 1 < record.end ? recordIndex + 1 : noToken);
}

// Records writes for assignment `entity` with its value, visibility flag, and source annotation.
private bool describeAssignment(ref Parser parser, ecrs.registry.EntityId entity, Value value, ParsedType declared, ref ParsedValue parsed, uint visibility, uint info) {
	bool ok = true;
	final switch (value) {
		case Value.none:
			ok = withType!(token => record(parser, Write(kind: Write.Kind.valueless, target: entity, type: token)))(parser, declared);
			break;
		case Value.constant:
			ok = withType!((token) {
				auto write = Write(kind: Write.Kind.constant, target: entity, type: token);
				write.value = parsed.constant.value;
				return record(parser, write);
			})(parser, declared);
			break;
		case Value.block:
			if (isName(parser, declared, "namespace")) ok = record(parser, Write(kind: Write.Kind.namespace, target: entity));
			else if (isName(parser, declared, "type")) ok = withType!(token => record(parser, Write(kind: Write.Kind.aggregate, target: entity, type: token)))(parser, declared);
			else ok = withType!(token => record(parser, Write(kind: Write.Kind.block, target: entity, type: token)))(parser, declared);
			break;
		case Value.call:
			immutable from = cast(uint) fp.dynarray.size(parser.description.arguments);
			foreach (argPath; fp.dynarray.slice(parsed.call.arguments)) {
				immutable argument = internPath(parser, argPath);
				if (argument == doir.core.strings.refused || !fp.dynarray.pushBack(parser.description.arguments, argument)) return refuse(parser);
			}
			immutable callee = internPath(parser, parsed.call.callee);
			if (callee == doir.core.strings.refused) return false;
			ok = withType!((token) {
				auto write = Write(kind: Write.Kind.call, target: entity, type: token, name: callee);
				write.from = from;
				write.count = cast(uint) (fp.dynarray.size(parser.description.arguments) - from);
				return record(parser, write);
			})(parser, declared);
			if (ok && parsed.call.flags) {
				auto write = Write(kind: Write.Kind.flags, target: entity);
				write.flags = parsed.call.flags;
				ok = record(parser, write);
			}
			break;
		case Value.reference:
			immutable target = internPath(parser, parsed.reference);
			if (target == doir.core.strings.refused) return false;
			if (isName(parser, declared, "alias")) ok = record(parser, Write(kind: Write.Kind.alias_, target: entity, name: target));
			else ok = withType!(token => record(parser, Write(kind: Write.Kind.reference, target: entity, type: token, name: target)))(parser, declared);
			break;
		case Value.functionType:
			break;
	}
	if (ok && visibility != 0) {
		auto write = Write(kind: Write.Kind.flags, target: entity);
		write.flags = visibility;
		ok = record(parser, write);
	}
	if (!ok) return refuse(parser);
	if (info != noToken) {
		const location = annotation(parser, info);
		if (location.isNull) return false;
		parser.description.annotation = location.get;
		parser.description.annotated = true;
	}
	return true;
}

private uint consumeVisibility(ref Parser parser) {
	if (atWord(parser, doir.core.syntax.lexer.TokenKind.keyword, "export")) {
		++parser.pos;
		skipBlank(parser);
		return doir.core.components.ast.Flags.Export;
	}
	if (atWord(parser, doir.core.syntax.lexer.TokenKind.keyword, "internal")) {
		++parser.pos;
		skipBlank(parser);
		return doir.core.components.ast.Flags.Internal;
	}
	return 0;
}

private bool isTerminatorKind(doir.core.syntax.lexer.TokenKind kind) {
	return kind == doir.core.syntax.lexer.TokenKind.newline
		|| kind == doir.core.syntax.lexer.TokenKind.semicolon
		|| kind == doir.core.syntax.lexer.TokenKind.rightBrace
		|| kind == doir.core.syntax.lexer.TokenKind.end;
}

// `assignment <- change_language / (('export' / 'internal') _)? Identifier _ ':'_ Type wsc (_ '='_ assignment_value)? (SourceInfo wsc)? Terminator _`
// `assignment_value <- Constant wsc / Block wsc / function_call / Path wsc / Type wsc`
private bool assignment(ref Parser parser) {
	immutable start = parser.pos;
	parser.where = Reading.declaration;
	if (atWord(parser, doir.core.syntax.lexer.TokenKind.keyword, "language")) return changeLanguage(parser);
	immutable outerDeclaration = parser.declaration;
	parser.declaration = cast(uint) start;
	scope(exit) parser.declaration = outerDeclaration;

	// While skimming, the record is reserved first so it precedes its nested ones.
	immutable outer = parser.currentRecord;
	immutable recordIndex = parser.syntax is null ? 0 : cast(uint) fp.dynarray.size(parser.syntax.records);
	if (parser.syntax !is null) {
		if (!fp.dynarray.pushBack(parser.syntax.records, Record.init)) return refuse(parser);
		parser.currentRecord = recordIndex;
	}
	scope(exit) parser.currentRecord = outer;
	bool fail() {
		parser.pos = start;
		if (parser.syntax !is null) cast(void) fp.dynarray.removeLast(parser.syntax.records, fp.dynarray.size(parser.syntax.records) - recordIndex);
		return false;
	}

	immutable entity = parser.description is null ? ecrs.registry.invalidEntity : declarationRef;
	immutable declStart = parser.tokens[start].start;
	immutable visibility = consumeVisibility(parser);
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.identifier)) return fail();
	immutable name = cast(uint) parser.pos++;
	skipBlank(parser);
	parser.where = Reading.colon;
	if (!currentIs(parser, doir.core.syntax.lexer.TokenKind.colon)) return fail();
	++parser.pos;
	skipBlank(parser);
	parser.where = Reading.type;
	const parsedType = type(parser, entity, declStart);
	if (parsedType.isNull) return parser.refused ? false : fail();
	immutable declared = parsedType.get;
	skipTrivia(parser);

	ParsedValue parsed;
	scope(exit) fp.dynarray.free(parsed.call.arguments);
	immutable value = assignmentValue(parser, entity, declared, declStart, parsed);
	if (parser.refused) return false;
	parser.where = value == Value.none ? Reading.afterType : Reading.afterValue;

	uint info = noToken;
	if (currentIs(parser, doir.core.syntax.lexer.TokenKind.sourceInfo)) {
		info = cast(uint) parser.pos++;
		skipTrivia(parser);
	}
	immutable terminatorKind = parser.tokens[parser.pos].kind;
	if (!isTerminatorKind(terminatorKind)) {
		note(parser, doir.core.syntax.lexer.TokenKind.newline);
		return fail();
	}
	immutable terminator = cast(uint) parser.pos;
	immutable spanEnd = lastEnd(parser, start);
	if (terminatorKind != doir.core.syntax.lexer.TokenKind.end && terminatorKind != doir.core.syntax.lexer.TokenKind.rightBrace) ++parser.pos;
	skipBlank(parser);

	if (parser.syntax !is null) fillRecord(parser, recordIndex, cast(uint) start, terminator, name, info, declStart, spanEnd);
	if (parser.description is null) return true;
	return describeAssignment(parser, entity, value, declared, parsed, visibility, info);
}

// One assignment; while skimming, a failed one is reported and skipped to the next terminator at its brace depth, or its block's end.
private void statement(ref Parser parser) {
	immutable start = parser.pos;
	parser.failed = false;
	parser.tooDeep = false;
	if (assignment(parser) || parser.refused) return;
	// A block that fails where a statement inside it already did adds what it expected there to that error rather than repeating it.
	immutable hasErrors = parser.syntax !is null && fp.dynarray.size(parser.syntax.errors) > 0;
	auto last = hasErrors ? fp.dynarray.back(parser.syntax.errors) : null;
	if (parser.tooDeep) error(parser, SyntaxError.Kind.nesting, parser.tokens[start].start, cast(uint) start);
	else if (last !is null && last.kind == SyntaxError.Kind.syntax && last.token == parser.furthestToken) last.expected |= parser.expected;
	else error(parser, SyntaxError.Kind.syntax, parser.furthest, parser.furthestToken, null, null, parser.expected);

	size_t depth = 0;
	for (;;) {
		immutable token = parser.tokens[parser.pos].kind;
		if (token == doir.core.syntax.lexer.TokenKind.end) break;
		if (token == doir.core.syntax.lexer.TokenKind.leftBrace) ++depth;
		else if (token == doir.core.syntax.lexer.TokenKind.rightBrace) {
			if (depth == 0) break;
			--depth;
		} else if ((token == doir.core.syntax.lexer.TokenKind.newline || token == doir.core.syntax.lexer.TokenKind.semicolon) && depth == 0) {
			++parser.pos;
			break;
		}
		++parser.pos;
	}
	if (parser.pos == start && parser.tokens[parser.pos].kind != doir.core.syntax.lexer.TokenKind.end) ++parser.pos;
	skipBlank(parser);
	assert(parser.pos > start || parser.tokens[parser.pos].kind == doir.core.syntax.lexer.TokenKind.end, "statement consumed nothing");
}


// --- entry points ------------------------------------------------------------

/// Lexes and parses `source` into `out_`, which must be empty: a record for every declaration that parses, in preorder, and the syntax errors in the rest, each failed declaration skipped to the next terminator at its brace depth so its siblings still parse.
/// Reads nothing but `source`.
/// `depth` is how many blocks enclose `source`, when it is one declaration cut from a file, so `doir.core.limits.maxNesting` counts them.
///
/// Returns false if allocation fails, leaving `out_` empty.
///
/// Params:
///   source = The DOIR source text.
///   out_ = Output buffer populated on success.
///   depth = The enclosing block nesting depth.
///   languageMode = Whether embedded `language` blocks are rejected or recorded.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import fp.dynarray;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("a : T = 1\nb : = 2\nc : T = 3\n", syntax));
/// assert(fp.dynarray.size(syntax.records) == 2);
/// assert(fp.dynarray.size(syntax.errors) == 1);
/// ---
bool skim(const(char)[] source, ref Syntax out_, uint depth = 0, LanguageMode languageMode = LanguageMode.reject) {
	assert(out_.tokens.isNull, "out_.tokens.isNull");
	assert(out_.records.isNull, "out_.records.isNull");
	assert(out_.errors.isNull, "out_.errors.isNull");

	out_.tokens = doir.core.syntax.lexer.lex(source);
	if (out_.tokens.isNull) return false;
	Parser parser;
	parser.source = source;
	parser.tokens = fp.dynarray.slice(out_.tokens);
	parser.syntax = &out_;
	parser.currentRecord = uint.max;
	parser.depth = depth;
	parser.languageMode = languageMode;
	skipBlank(parser);
	while (!parser.refused && parser.tokens[parser.pos].kind != doir.core.syntax.lexer.TokenKind.end) statement(parser);
	if (!parser.refused) return true;
	free(out_);
	return false;
}

/// Decodes one DOIR constant literal `text` (integer, negative integer, 128-bit integer, float, character, or string) into `outValue` (`V-Literal`, `IR-Build`).
///
/// Params:
///   text = Raw DOIR literal spelling.
///   strings = Interned string table receiving decoded string or wide-integer payloads.
///   outValue = Populated `ConstantVal` on success.
///
/// Returns: True when `text` decoded cleanly as a single constant literal.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.strings;
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.components.ast.ConstantVal value;
/// assert(parseLiteral("0x2A", strings, value));
/// assert(value.integerValue == 42);
/// ---
bool parseLiteral(const(char)[] text, ref doir.core.strings.Strings strings, ref doir.core.components.ast.ConstantVal outValue) {
	auto tokens = doir.core.syntax.lexer.lex(text);
	if (tokens.isNull) return false;
	scope(exit) fp.dynarray.free(tokens);
	Description dummy;
	scope(exit) free(dummy);
	Parser parser;
	parser.source = text;
	parser.tokens = fp.dynarray.slice(tokens);
	parser.description = &dummy;
	parser.strings = &strings;
	skipBlank(parser);
	const parsed = constant(parser);
	if (parsed.isNull || parser.refused) return false;
	skipBlank(parser);
	if (parser.tokens[parser.pos].kind != doir.core.syntax.lexer.TokenKind.end) return false;
	outValue = parsed.get.value;
	return true;
}

/// Records what `build` would write for record `r` of `syntax`, skimmed from `source`, into `out_`, which must be empty: its type, value, flags, parts and their spans, but not its `Name`, `Parent`, span or nested declarations, which the commit writes.
/// It reads no store and interns names in `strings`, which any thread may do at once, so workers can describe a commit's declarations while it writes the store.
///
/// Returns false if allocation fails, leaving `out_` partly recorded for the caller to free.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   recordIndex = Index into `syntax.records`.
///   strings = The interned string table.
///   out_ = Output buffer populated on success.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import doir.core.strings;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "f : (a: T) -> U\n";
/// assert(skim(source, syntax));
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// Description description;
/// scope(exit) free(description);
/// assert(describe(syntax, source, 0, strings, description));
/// assert(description.parts == 2);
/// assert(description.writes[0].kind == Write.Kind.inPlaceFunctionType); // the function type and its parameter
/// ---
bool describe(ref const Syntax syntax, const(char)[] source, size_t recordIndex, ref doir.core.strings.Strings strings, ref Description out_) {
	version(unittest) core.atomic.atomicOp!"+="(bc.platform.asShared(builds), 1);
	Parser parser;
	parser.source = source;
	parser.tokens = fp.dynarray.slice(syntax.tokens);
	parser.description = &out_;
	parser.strings = &strings;
	parser.record = &syntax.records[recordIndex];
	parser.pos = syntax.records[recordIndex].first;
	if (assignment(parser)) return true;
	assert(parser.refused, "skimmed record did not describe");
	return false;
}

// Calls `f` with `type` as the builders take it, a name or an entity, `parts` resolving a part.
private bool withRef(alias fixItem)(TypeRef type, const(ecrs.registry.EntityId)[] parts) {
	return type.part == ecrs.registry.invalidEntity ? fixItem(type.name) : fixItem(parts[type.part - firstPart]);
}

// Applies one recorded `Write` to `builder.store`, returning false on allocation refusal.
private bool applyWrite(ref const Description description, ref Builder builder, const(ecrs.registry.EntityId)[] parts, ref const Write write) @trusted {
	auto store = builder.store;
	ecrs.registry.EntityId resolve(ecrs.registry.EntityId named) {
		return named == declarationRef ? builder.declaration : parts[named - firstPart];
	}
	immutable target = resolve(write.target);
	final switch (write.kind) with (Write.Kind) {
		case span:
			// Set rather than written in place: a reused part keeps its span, and the commit's transaction must be able to restore it.
			return ecrs.context.setComponent!(doir.core.components.source.SourceSpan)(*store, target, doir.core.components.source.SourceSpan(write.from, write.count));
		case inPlaceFunctionType:
			return withRef!(typeRef => doir.core.builders.attachInPlaceFunctionType(*store, target, resolve(write.other), typeRef))(write.type, parts);
		case parameter:
			return withRef!(typeRef => doir.core.builders.attachParameter(*store, target, resolve(write.other), write.name, typeRef))(write.type, parts);
		case defaultValue:
			return doir.core.builders.setDefault(*store, target, write.value);
		case defaultName:
			return doir.core.builders.setDefault(*store, target, write.name);
		case returnType:
			return withRef!(typeRef => doir.core.builders.setReturnType(*store, target, typeRef))(write.type, parts);
		case functionType:
			return withRef!(typeRef => doir.core.builders.attachFunctionType(*store, target, typeRef))(write.type, parts);
		case valueless:
			return withRef!(typeRef => doir.core.builders.attachValueless(*store, target, typeRef))(write.type, parts);
		case constant:
			return withRef!(typeRef => doir.core.builders.attachConstant(*store, target, typeRef, write.value))(write.type, parts);
		case namespace:
			return doir.core.builders.attachNamespace(*store, target).block != ecrs.registry.invalidEntity;
		case aggregate:
			return withRef!(typeRef => doir.core.builders.attachAggregate(*store, target, typeRef).block != ecrs.registry.invalidEntity)(write.type, parts);
		case block:
			return withRef!(typeRef => doir.core.builders.attachBlock(*store, target, typeRef).block != ecrs.registry.invalidEntity)(write.type, parts);
		case call:
			return withRef!(typeRef => doir.core.builders.attachCall(*store, target, typeRef, write.name, fp.dynarray.slice(description.arguments)[write.from .. write.from + write.count]))(write.type, parts);
		case alias_:
			return ecrs.context.setComponent!(doir.core.components.ast.LookupAlias)(*store, target, doir.core.components.ast.LookupAlias(write.name));
		case reference:
			return withRef!(typeRef => doir.core.builders.attachReference(*store, target, typeRef, write.name))(write.type, parts);
		case flags:
			return doir.core.builders.addFlags(*store, target, write.flags);
		case languageBlock:
			return ecrs.context.setComponent!(doir.core.components.ast.LanguageBlock)(*store, target, doir.core.components.ast.LanguageBlock(write.name, write.type.name, write.from, write.from + write.count));
	}
}

/// Writes `description` into `builder.declaration` through `doir.core.builders`, making or reusing its parts as `build` does.
/// It must run where the store may be changed, and may not run on several threads at once.
///
/// Returns false if allocation fails, leaving the declaration and `builder.parts` partly built; the parts taken so far are still listed there.
///
/// Params:
///   description = The recorded declaration description.
///   builder = The block or declaration builder.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.core.strings;
/// static import doir.core.components.ast;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "x : T = 5\n";
/// assert(skim(source, syntax));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// Description description;
/// scope(exit) free(description);
/// assert(describe(syntax, source, 0, strings, description));
/// Builder secondSyntax = Builder(&store, &strings, ecrs.context.addEntity(store));
/// scope(exit) fp.dynarray.free(secondSyntax.parts);
/// assert(apply(description, secondSyntax));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(store, secondSyntax.declaration).integerValue == 5);
/// ---
bool apply(ref const Description description, ref Builder builder) @trusted {
	auto store = builder.store;
	foreach (i; 0 .. description.parts) {
		immutable reused = i < builder.reuse.length;
		immutable partEntity = reused ? builder.reuse[i] : ecrs.context.addEntity(*store);
		if (partEntity == ecrs.registry.invalidEntity) return false;
		if (fp.dynarray.pushBack(builder.parts, partEntity)) continue;
		if (!reused) cast(void) ecrs.context.removeEntity(*store, partEntity); // if refused, an orphan nothing reaches
		return false;
	}
	auto parts = fp.dynarray.slice(builder.parts);
	foreach (ref write; fp.dynarray.slice(description.writes)) {
		if (!applyWrite(description, builder, parts, write)) return false;
	}
	builder.annotation = description.annotation;
	builder.annotated = description.annotated;
	return true;
}

/// Writes record `r` of `syntax`, skimmed from `source`, into `builder.declaration` through `doir.core.builders`: `describe`, then `apply`.
/// Parts reuse `builder.reuse` in order before new entities are made; each gets its `SourceSpan`.
///
/// Returns false if allocation fails, leaving the declaration and `builder.parts` partly built; the parts taken so far are still listed there.
///
/// Params:
///   syntax = The skimmed syntax result.
///   source = The DOIR source text.
///   recordIndex = Index into `syntax.records`.
///   builder = The block or declaration builder.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// static import doir.core.strings;
/// static import doir.core.components.ast;
/// Syntax syntax;
/// scope(exit) free(syntax);
/// immutable source = "f : (a: T) -> U\n";
/// assert(skim(source, syntax));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// Builder secondSyntax = Builder(&store, &strings, ecrs.context.addEntity(store));
/// scope(exit) fp.dynarray.free(secondSyntax.parts);
/// assert(build(syntax, source, 0, secondSyntax));
/// assert(fp.dynarray.size(secondSyntax.parts) == 2); // the function type and its parameter
/// assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(store, secondSyntax.declaration).type == secondSyntax.parts[0]);
/// ---
bool build(ref const Syntax syntax, const(char)[] source, size_t recordIndex, ref Builder builder) {
	Description description;
	scope(exit) free(description);
	return describe(syntax, source, recordIndex, *builder.strings, description) && apply(description, builder);
}

/// The components `build` writes, which a rebuild removes first.
/// `Name` and `Parent` are among them, written by the builders on parts and by the commit on declarations.
alias ParsedComponents = imported!"std.meta".AliasSeq!(
	doir.core.components.ast.Name,
	doir.core.components.ast.Parent,
	doir.core.components.ast.Block,
	doir.core.components.ast.TypeOf,
	doir.core.components.ast.TypeDefinition,
	doir.core.components.ast.FunctionInputs,
	doir.core.components.ast.FunctionReturn,
	doir.core.components.ast.ConstantVal,
	doir.core.components.ast.Flags,
	doir.core.components.ast.LookupTypeOf,
	doir.core.components.ast.LookupFunctionReturn,
	doir.core.components.ast.LookupCall,
	doir.core.components.ast.LookupFunctionInputs,
	doir.core.components.ast.LookupAlias,
	doir.core.components.ast.LookupValue,
	doir.core.components.ast.LanguageBlock,
	doir.core.components.source.SourceAnnotation,
);

/// Removes every component the parse wrote on `e`, leaving what queries produced on it.
///
/// Returns false only inside a store transaction whose journal cannot grow, having removed some of them; the transaction's rollback restores them.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.Flags)(store, entity).flags = 1;
/// assert(removeParsed(store, entity));
/// assert(!ecrs.context.hasComponent!(doir.core.components.ast.Flags)(store, entity));
/// ---
bool removeParsed(ref ecrs.context.Context store, ecrs.registry.EntityId entity) {
	static foreach (C; ParsedComponents)
		if (ecrs.context.hasComponent!C(store, entity) && !ecrs.context.removeComponent!C(store, entity)) return false;
	return true;
}


version(unittest) {

	/// How many times `build` has run, for tests that a commit builds only what changed.
	package(doir) __gshared size_t builds;

	private struct Built {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		Syntax syntax;
		Builder builder;
	}

	// Skims `source`, which must hold one declaration, and builds it.
	private void buildOne(ref Built secondSyntax, const(char)[] source) {
		secondSyntax.store = ecrs.context.create();
		assert(skim(source, secondSyntax.syntax), "skim(source, b.syntax)");
		assert(fp.dynarray.size(secondSyntax.syntax.errors) == 0, "fp.dynarray.size(b.syntax.errors) == 0");

		secondSyntax.builder = Builder(&secondSyntax.store, &secondSyntax.strings, ecrs.context.addEntity(secondSyntax.store));
		assert(build(secondSyntax.syntax, source, 0, secondSyntax.builder), "build(b.syntax, source, 0, b.builder)");

	}

	private void release(ref Built secondSyntax) {
		fp.dynarray.free(secondSyntax.builder.parts);
		free(secondSyntax.syntax);
		doir.core.strings.free(secondSyntax.strings);
		ecrs.context.free(secondSyntax.store);
	}


	// Builds `source`'s one declaration under every allocation budget until one suffices; each smaller budget must fail cleanly.
	private void buildRationed(const(char)[] source) {
		Built whole;
		scope(exit) release(whole);
		buildOne(whole, source);
		for (size_t budget = 0;; ++budget) {
			Built secondSyntax;
			scope(exit) release(secondSyntax);
			secondSyntax.store = ecrs.context.create();
			assert(skim(source, secondSyntax.syntax), "skim(source, b.syntax)");

			secondSyntax.builder = Builder(&secondSyntax.store, &secondSyntax.strings, ecrs.context.addEntity(secondSyntax.store));
			auto allocator = fp.testing.limitAllocations(budget);
			immutable built = build(secondSyntax.syntax, source, 0, secondSyntax.builder);
			fp.testing.restoreAllocator(allocator);
			if (!built) continue;
			assert(fp.dynarray.size(secondSyntax.builder.parts) == fp.dynarray.size(whole.builder.parts), "fp.dynarray.size(b.builder.parts) == fp.dynarray.size(whole.b...");

			assert(secondSyntax.builder.annotated == whole.builder.annotated, "b.builder.annotated == whole.builder.annotated");

			return;
		}
	}
}

@system unittest { // skimming: records in preorder, hashes that ignore trivia, and recovery
	Syntax firstSyntax, secondSyntax;
	scope(exit) { free(firstSyntax); free(secondSyntax); }

	// Nested declarations follow their parent; a parent's hash ignores what is inside its block.
	assert(skim("ns : namespace = {\n\tx : T = 1\n\ty : T\n}\nz : T = 2\n", firstSyntax), "skim(\"ns : namespace = {\\n\\tx : T = 1\\n\\ty : T\\n}\\nz :...");

	assert(skim("ns : namespace = {\n\tx : T = 7 // seven\n\ty : T\n}\nz : T=2;\n", secondSyntax), "skim(\"ns : namespace = {\\n\\tx : T = 7 // seven\\n\\ty : T...");

	assert(fp.dynarray.size(firstSyntax.records) == 4, "fp.dynarray.size(a.records) == 4");
	assert(firstSyntax.records[0].end == 3, "a.records[0].end == 3");
	assert(firstSyntax.records[3].end == 4, "a.records[3].end == 4");

	assert(firstSyntax.records[0].hash == secondSyntax.records[0].hash, "a.records[0].hash == b.records[0].hash");
	assert(firstSyntax.records[1].hash != secondSyntax.records[1].hash, "a.records[1].hash != b.records[1].hash");

	assert(firstSyntax.records[2].hash == secondSyntax.records[2].hash, "a.records[2].hash == b.records[2].hash");
	assert(firstSyntax.records[3].hash == secondSyntax.records[3].hash, "a.records[3].hash == b.records[3].hash");

	assert(firstSyntax.records[2].name != unnamed, "a.records[2].name != unnamed");
	assert(firstSyntax.records[0].blockOpen != noBlock, "a.records[0].blockOpen != noBlock");


	// The span covers the declaration's text, and not its terminator.
	immutable source = "x : T = 5 ; # c\n_ : _ = std.return(x) <f:1:2>\n";
	Syntax thirdSyntax;
	scope(exit) free(thirdSyntax);
	assert(skim(source, thirdSyntax), "skim(source, c)");
	assert(fp.dynarray.size(thirdSyntax.records) == 2, "fp.dynarray.size(c.records) == 2");

	assert(source[thirdSyntax.records[0].spanStart .. thirdSyntax.records[0].spanEnd] == "x : T = 5", "first declaration span");
	assert(source[thirdSyntax.records[1].spanStart .. thirdSyntax.records[1].spanEnd] == "_ : _ = std.return(x) <f:1:2>", "second declaration span");

	assert(thirdSyntax.records[1].name == unnamed, "c.records[1].name == unnamed");


	// Newlines: one ends a declaration after its type or value, not before `=`, `->` or inside `(...)`.
	Syntax description;
	scope(exit) free(description);
	assert(skim("x : T\n= 5\nf : (a: T,\n\tb: U)\n\t-> V\ng : T = h\n(a)\n", description), "skim(\"x : T\\n= 5\\nf : (a: T,\\n\\tb: U)\\n\\t-> V\\ng : T ...");

	assert(fp.dynarray.size(description.records) == 3, "fp.dynarray.size(d.records) == 3");
	assert(fp.dynarray.size(description.errors) == 0, "fp.dynarray.size(d.errors) == 0");


	// A failed declaration is reported where the parse got furthest, and its siblings still parse.
	Syntax entity;
	scope(exit) free(entity);
	immutable broken = "a : T = 1\nblk : block = {\n\tb : = 2\n\tc : T = 3\n}\nd : T = (x: T\ne : T = 4\n";
	assert(skim(broken, entity), "skim(broken, e)");

	assert(fp.dynarray.size(entity.errors) == 2, "fp.dynarray.size(e.errors) == 2");
	assert(fp.dynarray.size(entity.records) == 4, "fp.dynarray.size(e.records) == 4");

	assert(entity.errors[0].kind == SyntaxError.Kind.syntax, "e.errors[0].kind == SyntaxError.Kind.syntax");
	assert(broken[entity.errors[0].at] == '=', "broken[e.errors[0].at] == '='");

	assert(entity.records[1].end == 3, "e.records[1].end == 3"); // blk keeps c

	// A block's last declaration is terminated by `}` without requiring a trailing `;` or newline, and hashes identically to one with `;`.
	Syntax fixItem;
	scope(exit) free(fixItem);
	assert(skim("g : block = { _ : _ = std.return(x) }\nh : block = { _ : _ = std.return(x); }\n", fixItem), "closing brace terminates last declaration in block");
	assert(fp.dynarray.size(fixItem.errors) == 0, "no errors for brace-terminated block declarations");
	assert(fp.dynarray.size(fixItem.records) == 4, "both blocks and their inner declarations parse");
	assert(fixItem.records[0].hash == fixItem.records[2].hash || fixItem.records[1].hash == fixItem.records[3].hash, "brace-terminated declaration hash matches semicolon-terminated");

	// Dotted declaration names are rejected while dotted paths in types/calls/refs succeed.
	Syntax dotted;
	scope(exit) free(dotted);
	assert(skim("a.b : T = 1\nc : a.b = d.e(f.g)\n", dotted), "dotted decl rejected, dotted paths accepted");
	assert(fp.dynarray.size(dotted.errors) == 1, "one error for dotted declaration name");
	assert(fp.dynarray.size(dotted.records) == 1, "valid path declaration still parses");

	// `language` blocks are skipped and reported; literals the reference cannot hold are reported.
	Syntax fourthSyntax;
	scope(exit) free(fourthSyntax);
	immutable foreign = "language \"c\" { int f() { return 0; } }\nbig : T = 0x100000000000000000000000000000000\ns : T = \"\\x100\"\nok : T = '\\u00e9'\n";
	assert(skim(foreign, fourthSyntax), "skim(foreign, g)");

	assert(fp.dynarray.size(fourthSyntax.errors) == 3, "fp.dynarray.size(g.errors) == 3");
	assert(fp.dynarray.size(fourthSyntax.records) == 3, "fp.dynarray.size(g.records) == 3");

	assert(fourthSyntax.errors[0].kind == SyntaxError.Kind.language, "g.errors[0].kind == SyntaxError.Kind.language");
	assert(fourthSyntax.errors[1].kind == SyntaxError.Kind.literal, "g.errors[1].kind == SyntaxError.Kind.literal");

	auto message = describe(fourthSyntax, foreign, fourthSyntax.errors[0]);
	scope(exit) fp.string.free(message);
	assert(fp.string.slice(message) == "I-Language: no frontend is registered for language \"c\"", "fp.string.slice(message) == \"I-Language: no frontend is regi...");

	auto literal = describe(fourthSyntax, foreign, fourthSyntax.errors[1]);
	scope(exit) fp.string.free(literal);
	auto literalFix = hint(fourthSyntax, foreign, fourthSyntax.errors[1]);
	scope(exit) fp.string.free(literalFix);
	assert(fp.string.slice(literal) == "V-Literal: an integer literal must fit in 128 bits", "fp.string.slice(literal) == \"V-Literal: an integer literal m...");
	assert(fp.string.slice(literalFix) == "write a value below 2^128", "fp.string.slice(literalFix) == \"write a value below 2^128\"");


	// A negative integer has one bit fewer for its magnitude, and says so.
	Syntax low;
	scope(exit) free(low);
	immutable belowRange = "small : i128 = -170141183460469231731687303715884105729\n";
	assert(skim(belowRange, low), "skim(belowRange, low)");
	assert(fp.dynarray.size(low.errors) == 1, "fp.dynarray.size(low.errors) == 1");
	assert(low.errors[0].kind == SyntaxError.Kind.literal, "low.errors[0].kind == SyntaxError.Kind.literal");

	auto lowFix = hint(low, belowRange, low.errors[0]);
	scope(exit) fp.string.free(lowFix);
	assert(fp.string.slice(lowFix) == "write a value at or above -2^127", "fp.string.slice(lowFix) == \"write a value at or above -2^127\"");


	// So are source annotations whose numbers do not fit, in a line or a column, at its start or its end (AT-Source).
	foreach (huge; ["x : T = 1 <a.doir:99999999999999999999:1>\n", "x : T = 1 <\"a\":1:2-99999999999999999999>\n"]) {
		Syntax annotated;
		scope(exit) free(annotated);
		assert(skim(huge, annotated), "skim(huge, annotated)");
		assert(fp.dynarray.size(annotated.errors) == 1, "fp.dynarray.size(annotated.errors) == 1");
		assert(annotated.errors[0].kind == SyntaxError.Kind.literal, "annotated.errors[0].kind == SyntaxError.Kind.literal");

		auto why = describe(annotated, huge, annotated.errors[0]), fix = hint(annotated, huge, annotated.errors[0]);
		scope(exit) { fp.string.free(why); fp.string.free(fix); }
		assert(fp.string.startsWith(why, "AT-Source:"), "fp.string.startsWith(why, \"AT-Source:\")");
		assert(fp.string.slice(fix) == "write the line and column where the declaration is in its file", "fp.string.slice(fix) == \"write the line and column where the...");

	}


	// Too deep a nesting is reported rather than overflowing the stack.
	fp.string.String deep;
	scope(exit) fp.string.free(deep);
	foreach (i; 0 .. doir.core.limits.maxNesting + 1) assert(fp.string.concatenate(deep, "x : T = {\n"), "build nested input");
	Syntax fifthSyntax;
	scope(exit) free(fifthSyntax);
	assert(skim(fp.string.slice(deep), fifthSyntax), "skim(fp.string.slice(deep), h)");
	assert(fp.dynarray.size(fifthSyntax.errors) >= 1, "fp.dynarray.size(h.errors) >= 1");
	assert(fifthSyntax.errors[0].kind == SyntaxError.Kind.nesting, "h.errors[0].kind == SyntaxError.Kind.nesting");

	foreach (syntaxError; fp.dynarray.slice(fifthSyntax.errors)) assert(syntaxError.kind != SyntaxError.Kind.syntax || fifthSyntax.tokens[syntaxError.token].kind == doir.core.syntax.lexer.TokenKind.end, "only nesting or EOF errors remain");
	auto nested = describe(fifthSyntax, fp.string.slice(deep), fifthSyntax.errors[0]);
	scope(exit) fp.string.free(nested);
	assert(fp.string.slice(nested) == "IL-Nest: blocks and function types nest too deeply", "fp.string.slice(nested) == \"IL-Nest: blocks and function typ...");


	// Every error has a hint; a missing closer names the bracket it would close.
	static bool hinted(ref Syntax syntax, const(char)[] source, size_t i, string expected) {
		auto fix = hint(syntax, source, syntax.errors[i]);
		scope(exit) fp.string.free(fix);
		return fp.string.slice(fix) == expected;
	}
	assert(opening(entity, entity.errors[0]) == fp.pointer.notFound, "opening(e, e.errors[0]) == fp.pointer.notFound");
	assert(hinted(entity, broken, 0, "insert a type or `_` here"), "hinted(e, broken, 0, \"insert a type or `_` here\")");

	assert(broken[opening(entity, entity.errors[1])] == '(', "broken[opening(e, e.errors[1])] == '('");
	assert(hinted(entity, broken, 1, "insert `)` here to close the `(` left open"), "hinted(e, broken, 1, \"insert `)` here to close the `(` left ...");

	assert(hinted(fourthSyntax, foreign, 0, "remove this block, or rewrite it in DOIR"), "hinted(g, foreign, 0, \"remove this block, or rewrite it in D...");
	assert(hinted(fourthSyntax, foreign, 1, "write a value below 2^128"), "hinted(g, foreign, 1, \"write a value below 2^128\")");

	assert(hinted(fourthSyntax, foreign, 2, "keep `\\x` and octal escapes at or below 0xFF, and `\\u` and `\\U` escapes to Unicode scalar values"), "hinted(g, foreign, 2, \"keep `\\\\x` and octal escapes at or ...");

	assert(hinted(fifthSyntax, fp.string.slice(deep), 0, "move some of these blocks or function types into declarations of their own; at most 256 may nest"), "hinted(h, fp.string.slice(deep), 0, \"move some of these bloc...");

	Syntax lexed;
	scope(exit) free(lexed);
	immutable lexical = "s : T = \"abc\nc : T = /* open";
	assert(skim(lexical, lexed), "skim(lexical, lexed)");
	assert(fp.dynarray.size(lexed.errors) == 2, "fp.dynarray.size(lexed.errors) == 2");

	Syntax cut;
	scope(exit) free(cut);
	immutable unclosed = "ns : namespace = {\n\tf : (x: T\n";
	assert(skim(unclosed, cut), "skim(unclosed, cut)");
	assert(fp.dynarray.size(cut.errors) == 1, "fp.dynarray.size(cut.errors) == 1");
	assert(unclosed[opening(cut, cut.errors[0])] == '(', "unclosed[opening(cut, cut.errors[0])] == '('");

	// A closed block counts whole: the `(` it leaves open is not what the file's end needs closed.
	Syntax inner;
	scope(exit) free(inner);
	immutable closedInside = "ns : namespace = {\n\tf : T = {\n\t\tx : T = g(\n\t}\n";
	assert(skim(closedInside, inner), "skim(closedInside, inner)");
	assert(fp.dynarray.size(inner.errors) == 2, "fp.dynarray.size(inner.errors) == 2");

	assert(opening(inner, inner.errors[1]) == 17, "opening(inner, inner.errors[1]) == 17");

	assert(hinted(lexed, lexical, 0, "close the string with `\"`, and check that its escapes are valid"), "hinted(lexed, lexical, 0, \"close the string with `\\\"`, and...");
	assert(hinted(lexed, lexical, 1, "close the comment with `*/`"), "hinted(lexed, lexical, 1, \"close the comment with `*/`\")");

	static immutable string[2][3] unclosedTokens = [["c : T = 'ab'\n", "close the character with `'`; it holds exactly one character or escape"], ["x : T <\"f.doir\"\n", "finish the source annotation, as in `<\"file.doir\":1:1>`"], ["language \"c\" { x\n", "close the block with `}` or the matching run of quotes"]];
	foreach (token; unclosedTokens) {
		Syntax open;
		scope(exit) free(open);
		assert(skim(token[0], open), "skim(token[0], open)");
		assert(fp.dynarray.size(open.errors) >= 1, "fp.dynarray.size(open.errors) >= 1");
		assert(hinted(open, token[0], 0, token[1]), "hinted(open, token[0], 0, token[1])");

	}

	// Hints naming exact tokens produce spaced fixes; open-ended or literal hints offer none.
	static bool fixed(string source, string expected) {
		Syntax syntax;
		scope(exit) free(syntax);
		cast(void) skim(source, syntax);
		const offered = fixes(syntax, source, syntax.errors[0]);
		if (offered.length != 1) return false;
		const fixItem = offered.items[0];
		immutable from = syntax.errors[0].at + fixItem.from, to = syntax.errors[0].at + fixItem.to;
		auto applied = fp.string.joined(source[0 .. from], fixItem.spaceBefore ? " " : "", fixItem.text, fixItem.spaceAfter ? " " : "", source[to .. $]).get(fp.string.String.init);
		scope(exit) fp.string.free(applied);
		return fp.string.slice(applied) == expected;
	}
	assert(fixed("stack : namespace {\n}\n", "stack : namespace = {\n}\n"), "fixed(\"stack : namespace {\\n}\\n\", \"stack : namespace = {...");
	assert(fixed("x = 5\n", "x : _ = 5\n"), "fixed(\"x = 5\\n\", \"x : _ = 5\\n\")");
	assert(fixed("x : = 5\n", "x : _ = 5\n"), "fixed(\"x : = 5\\n\", \"x : _ = 5\\n\")");

	assert(fixed("f : (a: T b: T)\n", "f : (a: T, b: T)\n"), "fixed(\"f : (a: T b: T)\\n\", \"f : (a: T, b: T)\\n\")");
	assert(fixed("f : (a: T\n", "f : (a: T\n)"), "fixed(\"f : (a: T\\n\", \"f : (a: T\\n)\")");
	assert(fixed("g : T = f(a b)\n", "g : T = f(a, b)\n"), "fixed(\"g : T = f(a b)\\n\", \"g : T = f(a, b)\\n\")");

	assert(fixed("allocate_t : type = (T: type) - > T\n", "allocate_t : type = (T: type) -> T\n"), "fixed(\"allocate_t : type = (T: type) - > T\\n\", \"allocate_...");

	// Two declarations on one line are parted by `;` or by a line break indented as the formatter would.
	static bool parted(string source, string withSemicolon, string withLineBreak) {
		Syntax syntax;
		scope(exit) free(syntax);
		cast(void) skim(source, syntax);
		const offered = fixes(syntax, source, syntax.errors[0]);
		if (offered.length != 2) return false;
		foreach (i, expected; [withSemicolon, withLineBreak]) {
			const fixItem = offered.items[i];
			immutable from = syntax.errors[0].at + fixItem.from, to = syntax.errors[0].at + fixItem.to;
			auto applied = fp.string.joined(source[0 .. from], fixItem.spaceBefore ? " " : "", fixItem.text, fixItem.spaceAfter ? " " : "", source[to .. $]).get(fp.string.String.init);
			scope(exit) fp.string.free(applied);
			if (fp.string.slice(applied) != expected) return false;
		}
		return offered.items[1].title == "Insert a line break";
	}
	assert(parted("true_constant : std.u1 = 1false_constant : std.u1 = 0\n", "true_constant : std.u1 = 1; false_constant : std.u1 = 0\n", "true_constant : std.u1 = 1\nfalse_constant : std.u1 = 0\n"), "a value run into the next name");
	assert(parted("a : T = x  b : T = 0\n", "a : T = x; b : T = 0\n", "a : T = x\nb : T = 0\n"), "a named value and spaces before the next declaration");
	assert(parted("a : T b : T = 0\n", "a : T; b : T = 0\n", "a : T\nb : T = 0\n"), "a declaration without a value");
	assert(parted("a : T = 1 export b : T = 0\n", "a : T = 1; export b : T = 0\n", "a : T = 1\nexport b : T = 0\n"), "an exported declaration");
	assert(parted("n : namespace = {\n\ta : T = 1 b : T = 0\n}\n", "n : namespace = {\n\ta : T = 1; b : T = 0\n}\n", "n : namespace = {\n\ta : T = 1\n\tb : T = 0\n}\n"), "a line break in a block is indented");
	{
		Syntax missing;
		scope(exit) free(missing);
		immutable valued = "a : T 5\n";
		cast(void) skim(valued, missing);
		auto said = hint(missing, valued, missing.errors[0]);
		scope(exit) fp.string.free(said);
		assert(fp.string.slice(said) == "insert `=` here", "a value with no `:` after it still misses its `=`");
	}

	// A stray `;` is removed with the spaces before it on its line, unless they indent it.
	assert(fixed("x : std.u64 = 5;;\n", "x : std.u64 = 5;\n"), "a doubled `;` loses its second");
	assert(fixed("x : T = 5; \t;\ny : T = 6\n", "x : T = 5;\ny : T = 6\n"), "a spaced second `;` goes with its spaces");
	assert(fixed("x : T = 5\n\t;\n", "x : T = 5\n\t\n"), "an indented stray `;` keeps its indent");
	assert(fixed(";x : T = 5\n", "x : T = 5\n"), "a `;` opening the file goes");
	assert(fixed("b : block = { x : T = 5;; }\n", "b : block = { x : T = 5; }\n"), "a doubled `;` in a block loses its second");
	{
		Syntax doubled;
		scope(exit) free(doubled);
		immutable tripled = "x : T = 5;;;\n";
		assert(skim(tripled, doubled), "skim(tripled, doubled)");
		assert(fp.dynarray.size(doubled.errors) == 2, "each extra `;` is its own error");
		foreach (i; 0 .. 2) {
			auto said = hint(doubled, tripled, doubled.errors[i]);
			scope(exit) fp.string.free(said);
			assert(fp.string.slice(said) == "remove this extra `;`", "a stray `;` is hinted away");
			const offered = fixes(doubled, tripled, doubled.errors[i]);
			assert(offered.length == 1, "a stray `;` offers one fix");
			assert(offered.items[0].title == "Remove `;`", "the fix says it removes the `;`");
			assert(offered.items[0].text.length == 0, "the fix writes nothing in its place");
		}
	}

	assert(fixes(lexed, lexical, lexed.errors[0]).length == 0, "fixes(lexed, lexical, lexed.errors[0]).length == 0");
	assert(fixes(fourthSyntax, foreign, fourthSyntax.errors[1]).length == 0, "fixes(g, foreign, g.errors[1]).length == 0");
	assert(fixes(fifthSyntax, fp.string.slice(deep), fifthSyntax.errors[0]).length == 0, "fixes(h, fp.string.slice(deep), h.errors[0]).length == 0");

	static immutable string[4] choosings = ["f : (a: )\n", "x : T = \n", "x : T = 1 $\n", "g : T = f(1 2)\n"];
	foreach (choosing; choosings) {
		Syntax syntax;
		scope(exit) free(syntax);
		cast(void) skim(choosing, syntax);
		assert(fp.dynarray.size(syntax.errors), "fp.dynarray.size(syntax.errors)");
		assert(fixes(syntax, choosing, syntax.errors[0]).length == 0, "fixes(syntax, choosing, syntax.errors[0]).length == 0");

	}
	// A list of expected tokens offers each it spells in backquotes, in order, and none of the kinds it names in words.
	Syntax start;
	scope(exit) free(start);
	immutable stray = "( x\n";
	cast(void) skim(stray, start);
	auto many = start.errors[0];
	many.expected = 1u << doir.core.syntax.lexer.TokenKind.identifier | 1u << doir.core.syntax.lexer.TokenKind.equals | 1u << doir.core.syntax.lexer.TokenKind.comma;
	const offered = fixes(start, stray, many);
	assert(offered.length == 2, "offered.length == 2");
	assert(offered.items[0].text == "=", "offered.items[0].text == \"=\"");
	assert(offered.items[1].text == ",", "offered.items[1].text == \",\"");
	assert(offered.items[0].from == 0, "offered.items[0].from == 0");
	assert(!offered.items[0].spaceBefore, "!offered.items[0].spaceBefore");
	assert(offered.items[0].spaceAfter, "offered.items[0].spaceAfter");

}

@system unittest { // expected-token listings and context-shaped error explanations
	static bool hinted(ref Syntax syntax, const(char)[] source, size_t i, string expected) {
		auto fix = hint(syntax, source, syntax.errors[i]);
		scope(exit) fp.string.free(fix);
		return fp.string.slice(fix) == expected;
	}
	// The kinds a parse expected are listed in order, the five constant kinds as one, and every kind a rule expects has a name.
	static bool listed(uint expected, string listing) {
		auto fix = expectedHint(expected);
		scope(exit) fp.string.free(fix);
		return fp.string.slice(fix) == listing;
	}
	assert(listed(1u << doir.core.syntax.lexer.TokenKind.string_, "insert a string here"), "listed(1u << doir.core.syntax.lexer.TokenKind.string_, \"inse...");
	assert(listed(constantKinds | 1u << doir.core.syntax.lexer.TokenKind.identifier, "insert a name or a constant here"), "listed(constantKinds | 1u << doir.core.syntax.lexer.TokenKind...");

	assert(listed(1u << doir.core.syntax.lexer.TokenKind.newline | 1u << doir.core.syntax.lexer.TokenKind.keyword | 1u << doir.core.syntax.lexer.TokenKind.colon | 1u << doir.core.syntax.lexer.TokenKind.equals, "insert a line break, `:` or `=` here"), "listed(1u << doir.core.syntax.lexer.TokenKind.newline | 1u <<..."); // a keyword only when nothing else fits
	assert(listed(1u << doir.core.syntax.lexer.TokenKind.keyword, "insert a keyword here"), "listed(1u << doir.core.syntax.lexer.TokenKind.keyword, \"inse...");
	assert(listed(1u << doir.core.syntax.lexer.TokenKind.sourceInfo | 1u << doir.core.syntax.lexer.TokenKind.end, "insert a source annotation here"), "listed(1u << doir.core.syntax.lexer.TokenKind.sourceInfo | 1u...");

	assert(listed(1u << doir.core.syntax.lexer.TokenKind.comma | 1u << doir.core.syntax.lexer.TokenKind.leftParen | 1u << doir.core.syntax.lexer.TokenKind.rightParen | 1u << doir.core.syntax.lexer.TokenKind.leftBrace | 1u << doir.core.syntax.lexer.TokenKind.rightBrace, "insert `,`, `(`, `)`, `{` or `}` here"), "listed(1u << doir.core.syntax.lexer.TokenKind.comma | 1u << d...");

	assert(listed(1u << doir.core.syntax.lexer.TokenKind.arrow | 1u << doir.core.syntax.lexer.TokenKind.sourceInfo | 1u << doir.core.syntax.lexer.TokenKind.languageBody, "insert `->` or a braced block here"), "listed(1u << doir.core.syntax.lexer.TokenKind.arrow | 1u << d...");


	// What the parse was reading shapes the message, picks one fix where it is plain, and explains with the declaration's own text.
	static immutable string[4][8] contexts = [
		["stack : namespace {\n}\n", "syntax error, unexpected '{' after the declared type", "insert `=` here", "`stack : namespace = {`"],
		["x : T 5\n", "syntax error, unexpected '5' after the declared type", "insert `=` here", "`x : T = 5`"],
		["x = 5\n", "syntax error, unexpected '=' after the declaration's name", "insert `: _` here", "`count : _ = 5`"],
		["x : T =\n", "syntax error, the file ends where the value after `=` should be", "insert a value here, such as `0`, a name or a block in braces", "leave out the `=`"],
		["f : (a: T b: T)\n", "syntax error, unexpected 'b' after a parameter", "insert `,` here", "`(a: std.u8, b: std.u8)`"],
		["y : T = add(1, b)\n", "syntax error, unexpected '1' in a call's arguments", "replace this constant with the name of a declaration that holds it", "declare it first"],
		["ns : namespace = {\n", "syntax error, the file ends inside a block", "insert `}` here to close the `{` left open", "Every `{` needs a matching `}`"],
		["f : (T: type) - > T\n", "syntax error, the arrow `->` is split by a space", "remove the space between `-` and `>`", "`->` written together"],
	];
	foreach (context; contexts) {
		Syntax k;
		scope(exit) free(k);
		assert(skim(context[0], k), "skim(context[0], k)");
		assert(fp.dynarray.size(k.errors) == 1, "fp.dynarray.size(k.errors) == 1");

		auto said = describe(k, context[0], k.errors[0]);
		auto note = explain(k, context[0], k.errors[0]);
		scope(exit) { fp.string.free(said); fp.string.free(note); }
		assert(fp.string.slice(said) == context[1], "fp.string.slice(said) == context[1]");
		assert(hinted(k, context[0], 0, context[2]), "hinted(k, context[0], 0, context[2])");
		assert(fp.string.contains(fp.string.slice(note), context[3], 0), "fp.string.contains(fp.string.slice(note), context[3], 0)");

		assert((opening(k, k.errors[0]) == fp.pointer.notFound) == (context[2][$ - 9 .. $] != "left open"), "(opening(k, k.errors[0]) == fp.pointer.notFound) == (context[..."); // a pointed fix outranks closing the bracket
	}
	assert(listed(1u << doir.core.syntax.lexer.TokenKind.end, "remove everything from here to the end of the file"), "listed(1u << doir.core.syntax.lexer.TokenKind.end, \"remove e...");
	assert(listed(1u << doir.core.syntax.lexer.TokenKind.end | 1u << doir.core.syntax.lexer.TokenKind.newline, "insert a line break here"), "listed(1u << doir.core.syntax.lexer.TokenKind.end | 1u << doi...");

	for (size_t budget = 0;; ++budget) {
		auto allocator = fp.testing.limitAllocations(budget);
		auto fix = expectedHint(1u << doir.core.syntax.lexer.TokenKind.comma | 1u << doir.core.syntax.lexer.TokenKind.rightParen);
		fp.testing.restoreAllocator(allocator);
		scope(exit) fp.string.free(fix);
		if (!fix.isNull) {
			assert(fp.string.slice(fix) == "insert `,` or `)` here", "fp.string.slice(fix) == \"insert `,` or `)` here\"");

			break;
		}
	}

	// Nesting, an inexact constant and a missing return type each explain themselves.
	static bool explained(const(char)[] source, string part) {
		Syntax extraSyntax;
		scope(exit) free(extraSyntax);
		assert(skim(source, extraSyntax), "skim(source, x)");
		assert(fp.dynarray.size(extraSyntax.errors) >= 1, "fp.dynarray.size(x.errors) >= 1");

		auto note = explain(extraSyntax, source, extraSyntax.errors[0]);
		scope(exit) fp.string.free(note);
		return fp.string.contains(fp.string.slice(note), part, 0);
	}
	fp.string.String deep;
	scope(exit) fp.string.free(deep);
	foreach (_; 0 .. doir.core.limits.maxNesting + 1) assert(fp.string.concatenate(deep, "n : namespace = {\n"), "build deep input");
	foreach (_; 0 .. doir.core.limits.maxNesting + 1) assert(fp.string.concatenate(deep, "}\n"), "close deep input");
	assert(explained(fp.string.slice(deep), "keeps the nesting shallow"), "nesting explanation");
	assert(explained("big : u64 = 9999999999999999999999999999999999999999\n", "stores every constant exactly"), "overflow explanation");
	assert(explained("f : (a: T) ->\n", "After `->` comes the type the function returns"), "explained(\"f : (a: T) ->\\n\", \"After `->` comes the type t...");


	// A stray `}` at the root is skipped.
	Syntax i;
	scope(exit) free(i);
	assert(skim("}\nx : T\n", i), "skim(\"}\\nx : T\\n\", i)");
	assert(fp.dynarray.size(i.errors) == 1, "fp.dynarray.size(i.errors) == 1");
	assert(fp.dynarray.size(i.records) == 1, "fp.dynarray.size(i.records) == 1");


	// Lists that stop partway do not parse: `deduced` without `type`, `=` without a default, and a trailing comma.
	Syntax j;
	scope(exit) free(j);
	assert(skim("a : (x: deduced y) -> T\nb : (x: T = ) -> T\nc : (x: T, ) -> T\nd : T = f(x, )\nok : T\n", j), "skim(\"a : (x: deduced y) -> T\\nb : (x: T = ) -> T\\nc : (x:...");

	assert(fp.dynarray.size(j.errors) == 4, "fp.dynarray.size(j.errors) == 4");
	assert(fp.dynarray.size(j.records) == 1, "fp.dynarray.size(j.records) == 1");


	// Recovery skips a failed declaration's braces whole.
	Syntax k;
	scope(exit) free(k);
	assert(skim("x : = { y }\nz : T\n", k), "skim(\"x : = { y }\\nz : T\\n\", k)");
	assert(fp.dynarray.size(k.errors) == 1, "fp.dynarray.size(k.errors) == 1");
	assert(fp.dynarray.size(k.records) == 1, "fp.dynarray.size(k.records) == 1");


	// A refused allocation at any step fails the skim and leaves the syntax empty; budgets cover every step.
	immutable everything = "w : f64 = 2.50000000000000000000000000000000000000000000000000000000000000000000\nlanguage \"c\" { x }\nblk : block = {\n\tb : = 2\n\ts : p = \"a\\tb\"\n\tc : T = tail f(x, y) <\"g.doir\":1:2>\n}\nf : (a: T, b: deduced type) -> (c: U) -> V\nbig : u64 = 9999999999999999999999999999999999999999\n";
	Syntax whole;
	scope(exit) free(whole);
	assert(skim(everything, whole), "skim(everything, whole)");
	assert(fp.dynarray.size(whole.errors) == 3, "fp.dynarray.size(whole.errors) == 3");

	for (size_t budget = 0;; ++budget) {
		Syntax rationed;
		scope(exit) free(rationed);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable skimmed = skim(everything, rationed);
		fp.testing.restoreAllocator(allocator);
		if (skimmed) {
			assert(fp.dynarray.size(rationed.records) == fp.dynarray.size(whole.records), "fp.dynarray.size(rationed.records) == fp.dynarray.size(whole....");
			assert(fp.dynarray.size(rationed.errors) == fp.dynarray.size(whole.errors), "fp.dynarray.size(rationed.errors) == fp.dynarray.size(whole.e...");

			break;
		}
		assert(rationed.tokens.isNull, "rationed.tokens.isNull");
		assert(rationed.records.isNull, "rationed.records.isNull");
		assert(rationed.errors.isNull, "rationed.errors.isNull");

	}
}

@system unittest { // building: each declaration form writes its builder components
	{
		// An unclosed block after a line break leaves the declaration valueless, and building it agrees with the skim.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		immutable source = "n : e\n= {";
		secondSyntax.store = ecrs.context.create();
		assert(skim(source, secondSyntax.syntax), "skim(source, b.syntax)");
		assert(fp.dynarray.size(secondSyntax.syntax.records) == 1, "fp.dynarray.size(b.syntax.records) == 1");
		assert(fp.dynarray.size(secondSyntax.syntax.errors) == 1, "fp.dynarray.size(b.syntax.errors) == 1");

		secondSyntax.builder = Builder(&secondSyntax.store, &secondSyntax.strings, ecrs.context.addEntity(secondSyntax.store));
		assert(build(secondSyntax.syntax, source, 0, secondSyntax.builder), "build(b.syntax, source, 0, b.builder)");

		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Block)(secondSyntax.store, secondSyntax.builder.declaration), "!ecrs.context.hasComponent!(doir.core.components.ast.Block)(b...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "internal six : std.u8 = 0o6\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).integerValue == 6, "0o6 octal literal");
		assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(secondSyntax.store, secondSyntax.builder.declaration).flags == (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.Internal), "internal visibility flag");
	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "n : std.u64 = 1_000_000\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).integerValue == 1_000_000, "underscore separator integer");
	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "f : f64 = 1_0.2_5e1\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).floatValue == 102.5, "underscore separator float");
	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "export six : std.u8 = 6\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).integerValue == 6, "ecrs.context.getComponent!(doir.core.components.ast.ConstantV...");

		assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(secondSyntax.store, secondSyntax.builder.declaration).flags == (doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.Export), "ecrs.context.getComponent!(doir.core.components.ast.Flags)(b....");

		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(secondSyntax.store, secondSyntax.builder.declaration).name) == "std.u8", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

	}
	{
		// Negative constants keep their sign, as a two's-complement integer or a negative float.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "negative : i32 = -42\n");
		const value = ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration);
		assert(value.kind == doir.core.components.ast.ConstantVal.Kind.negativeInteger, "value.kind == doir.core.components.ast.ConstantVal.Kind.negat...");
		assert(value.integerValue == ulong.max - 41, "value.integerValue == ulong.max - 41");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "negative : f64 = -1.5\n");
		const value = ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration);
		assert(value.kind == doir.core.components.ast.ConstantVal.Kind.float_, "value.kind == doir.core.components.ast.ConstantVal.Kind.float_");
		assert(value.floatValue == -1.5, "value.floatValue == -1.5");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "s : p = \"a\\tb\\u00e9\" <\"gen.doir\":3-4:5>\n");
		auto bytes = ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).bytesValue;
		assert(doir.core.strings.text(secondSyntax.strings, bytes) == "a\tb\xC3\xA9", "doir.core.strings.text(b.strings, bytes) == \"a\\tb\\xC3\\xA9\"");

		assert(secondSyntax.builder.annotated, "b.builder.annotated");
		assert(secondSyntax.builder.annotation.file == "gen.doir", "b.builder.annotation.file == \"gen.doir\"");

		assert(secondSyntax.builder.annotation.start == diagnose.LineColumn(3, 5), "b.builder.annotation.start == diagnose.LineColumn(3, 5)");
		assert(secondSyntax.builder.annotation.end == diagnose.LineColumn(4, 5), "b.builder.annotation.end == diagnose.LineColumn(4, 5)");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "r : p = \"\"\"raw \\n\"\"\" ; c : u = 'x'\n");
		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).bytesValue) == "raw \\n", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, `e : p = "\a\b\f\n\r\v\"\?\\\%"` ~ "\n");
		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).bytesValue) == "\a\b\f\n\r\v\"?\\%", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

	}
	{
		// A float, and an unquoted source annotation.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "h : f32 = 1.5 <f.doir:7:2>\n");
		const value = ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration);
		assert(value.kind == doir.core.components.ast.ConstantVal.Kind.float_, "value.kind == doir.core.components.ast.ConstantVal.Kind.float_");
		assert(value.floatValue == 1.5, "value.floatValue == 1.5");

		assert(secondSyntax.builder.annotation.file == "f.doir", "b.builder.annotation.file == \"f.doir\"");
		assert(secondSyntax.builder.annotation.start == diagnose.LineColumn(7, 2), "b.builder.annotation.start == diagnose.LineColumn(7, 2)");

	}
	{
		// A float longer than the stack buffer.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "w : f64 = 2.50000000000000000000000000000000000000000000000000000000000000000000\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).floatValue == 2.5, "ecrs.context.getComponent!(doir.core.components.ast.ConstantV...");

	}
	{
		// V-Literal: a float too large for a double rounds to the nearest, an infinity, rather than failing.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "i : f64 = -1e999\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, secondSyntax.builder.declaration).floatValue == -double.infinity, "ecrs.context.getComponent!(doir.core.components.ast.ConstantV...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "sum : std.u8 = tail std.add(a, %\"b c\")\n");
		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupCall)(secondSyntax.store, secondSyntax.builder.declaration).name) == "std.add", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

		auto callArguments = ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionInputs)(secondSyntax.store, secondSyntax.builder.declaration).names;
		assert(fp.dynarray.size(callArguments) == 2, "fp.dynarray.size(args) == 2");
		assert(doir.core.strings.text(secondSyntax.strings, callArguments[1]) == "b c", "doir.core.strings.text(b.strings, args[1]) == \"b c\"");

		assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(secondSyntax.store, secondSyntax.builder.declaration).flags == doir.core.components.ast.Flags.Tail, "ecrs.context.getComponent!(doir.core.components.ast.Flags)(b....");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "color : alias = vec3\n");
		assert(ecrs.context.hasComponent!(doir.core.components.ast.LookupAlias)(secondSyntax.store, secondSyntax.builder.declaration), "ecrs.context.hasComponent!(doir.core.components.ast.LookupAli...");

		assert(!ecrs.context.hasComponent!(doir.core.components.ast.LookupTypeOf)(secondSyntax.store, secondSyntax.builder.declaration), "!ecrs.context.hasComponent!(doir.core.components.ast.LookupTy...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "x : T = y\n");
		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupValue)(secondSyntax.store, secondSyntax.builder.declaration).name) == "y", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

	}
	{
		// A named function type: the declaration is the function type; a deduced parameter, a default, and a function-typed parameter.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "id_t : type = (T: deduced type, v: T = 0, f: (x: T) -> T, _: u8 = z) -> T\n");
		immutable entity = secondSyntax.builder.declaration;
		auto inputs = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(secondSyntax.store, secondSyntax.builder.declaration).related;
		assert(fp.dynarray.size(inputs) == 4, "fp.dynarray.size(inputs) == 4");

		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(secondSyntax.store, inputs[0]).name) == doir.core.components.ast.deducedTypeName, "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

		assert(ecrs.context.getComponent!(doir.core.components.ast.ConstantVal)(secondSyntax.store, inputs[1]).integerValue == 0, "ecrs.context.getComponent!(doir.core.components.ast.ConstantV...");

		immutable functionType = ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(secondSyntax.store, inputs[2]).type;
		assert(ecrs.context.getComponent!(doir.core.components.ast.Parent)(secondSyntax.store, functionType).parent == entity, "ecrs.context.getComponent!(doir.core.components.ast.Parent)(b...");

		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Name)(secondSyntax.store, inputs[3]), "!ecrs.context.hasComponent!(doir.core.components.ast.Name)(b....");

		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupValue)(secondSyntax.store, inputs[3]).name) == "z", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

		assert(doir.core.strings.text(secondSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupFunctionReturn)(secondSyntax.store, secondSyntax.builder.declaration).name) == "T", "doir.core.strings.text(b.strings, ecrs.context.getComponent!(...");

		// Parts come parents first: the parameters, and the function type before its own parameter.
		assert(fp.dynarray.size(secondSyntax.builder.parts) == 6, "fp.dynarray.size(b.builder.parts) == 6");
		assert(secondSyntax.builder.parts[3] == functionType, "b.builder.parts[3] == functionType");

		auto span = ecrs.context.getComponent!(doir.core.components.source.SourceSpan)(secondSyntax.store, inputs[1]);
		assert(!secondSyntax.syntax.tokens.isNull, "!b.syntax.tokens.isNull");

		immutable source = "id_t : type = (T: deduced type, v: T = 0, f: (x: T) -> T, _: u8 = z) -> T\n";
		assert(source[span.offset .. span.offset + span.length] == "v: T = 0", "source[span.offset .. span.offset + span.length] == \"v: T = 0\"");
	}
	{
		// Per-parameter `comptime` stage stamps `Flags.AlwaysComptime` without reserving `comptime` as a type name.
		Built ctSyntax;
		scope(exit) release(ctSyntax);
		buildOne(ctSyntax, "ct_t : type = (n: comptime std.u64, c: comptime) -> std.u64\n");
		auto inputs = ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(ctSyntax.store, ctSyntax.builder.declaration).related;
		assert(fp.dynarray.size(inputs) == 2, "two parameters parsed");
		const flags0 = ecrs.context.findComponent!(doir.core.components.ast.Flags)(ctSyntax.store, inputs[0]);
		assert(flags0 !is null, "first param has Flags component");
		assert((flags0.flags & doir.core.components.ast.Flags.AlwaysComptime) != 0, "first param has AlwaysComptime");
		assert(doir.core.strings.text(ctSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(ctSyntax.store, inputs[0]).name) == "std.u64", "first param type is std.u64");
		const flags1 = ecrs.context.findComponent!(doir.core.components.ast.Flags)(ctSyntax.store, inputs[1]);
		immutable flags1Bits = flags1 is null ? 0 : flags1.flags;
		assert((flags1Bits & doir.core.components.ast.Flags.AlwaysComptime) == 0, "type named comptime stays non-stage");
		assert(doir.core.strings.text(ctSyntax.strings, ecrs.context.getComponent!(doir.core.components.ast.LookupTypeOf)(ctSyntax.store, inputs[1]).name) == "comptime", "second param type is comptime");
	}
	{
		// A function with its type in place, and its body skipped: nested declarations build from their own records.
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "f : (a: T) -> U = {\n\t_ : _ = std.return(a)\n}\n");
		immutable entity = secondSyntax.builder.declaration;
		assert(ecrs.context.hasComponent!(doir.core.components.ast.Block)(secondSyntax.store, entity), "ecrs.context.hasComponent!(doir.core.components.ast.Block)(b....");

		assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(secondSyntax.store, secondSyntax.builder.declaration).related) == 0, "fp.dynarray.size(ecrs.context.getComponent!(doir.core.compone...");

		assert(ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(secondSyntax.store, secondSyntax.builder.declaration).type == secondSyntax.builder.parts[0], "ecrs.context.getComponent!(doir.core.components.ast.TypeOf)(b...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "vec : type = {\n\tx : f32\n}\n");
		assert(ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(secondSyntax.store, secondSyntax.builder.declaration), "ecrs.context.hasComponent!(doir.core.components.ast.TypeDefin...");

	}
	{
		Built secondSyntax;
		scope(exit) release(secondSyntax);
		buildOne(secondSyntax, "m : namespace = {\n}\n");
		assert(ecrs.context.getComponent!(doir.core.components.ast.Flags)(secondSyntax.store, secondSyntax.builder.declaration).flags == doir.core.components.ast.Flags.Namespace, "ecrs.context.getComponent!(doir.core.components.ast.Flags)(b....");

		assert(removeParsed(secondSyntax.store, secondSyntax.builder.declaration), "removeParsed(b.store, b.builder.declaration)");

		assert(!ecrs.context.hasComponent!(doir.core.components.ast.Flags)(secondSyntax.store, secondSyntax.builder.declaration), "!ecrs.context.hasComponent!(doir.core.components.ast.Flags)(b...");

	}

	// A refused allocation at any step of any form fails the build, rather than asserting or writing through a missing component.
	foreach (source; [
		"export six : std.u8 = 6\n",
		"negative : i32 = -42\n",
		"s : p = \"a\\tb\\u00e9\" <\"gen.doir\":3-4:5>\n",
		"r : p = \"\"\"raw\"\"\"\n",
		"w : f64 = 2.50000000000000000000000000000000000000000000000000000000000000000000\n",
		"sum : std.u8 = tail std.add(a, %\"b c\")\n",
		"color : alias = vec3\n",
		"x : T = y\n",
		"id_t : type = (T: deduced type, v: T = 0, f: (x: T) -> T, _: u8 = z) -> T\n",
		"f : (a: T) -> U = {\n\t_ : _ = std.return(a)\n}\n",
		"curried : (a: T) -> (b: U) -> V\n",
		"vec : type = {\n}\n",
		"m : namespace = {\n}\n",
	]) buildRationed(source);
}
