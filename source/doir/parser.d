/// Full `DOIR` (`P-Full`) `.doir` parser built directly on `libparse` (`parse.peg`, `parse.grammar`, `parse.vm`, `parse.cst`, `parse.fixit`, `parse.editor`).
/// Compiles `doir.peg` once into a shared immutable `CompiledGrammar` + `FixitTable`, parses `.doir` sources into lossless ECRS CSTs, computes trivia-insensitive `SyntaxHash`es, and lowers CST nodes into `doir.core.syntax.parser.Description` writes replayed through `doir.core.builders`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// ParsedSyntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("x : std.u8 = 5\nns : namespace = {\n\ty : T\n}\n", syntax));
/// assert(fp.dynarray.size(syntax.records) == 3);
/// assert(syntax.records[1].end == 3);
/// assert(fp.dynarray.size(syntax.errors) == 0);
/// ---
module doir.parser;

static import bc.spinlock;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.limits;
static import doir.core.strings;
static import doir.core.syntax.literals;
static import doir.core.syntax.parser;
static import doir.core.wide_numbers;
static import ecrs.context;
static import ecrs.registry;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import parse.cst;
static import parse.fixit;
static import parse.grammar;
static import parse.peg;
static import parse.vm;
static import std.typecons;

version(unittest) {
	static import bc.platform;
	static import core.atomic;
}

@nogc nothrow:


// --- public constants and types ----------------------------------------------

/// Sentinel for `ParsedRecord.blockOpenByte` / `blockCloseByte` when a declaration has no block value.
enum uint noBlock = uint.max;

/// Sentinel for `ParsedRecord.nameStart` when a declaration is unnamed (`_` or `language` block).
enum uint noName = uint.max;

/// Sentinel for `ParsedError.ownerRecord` when a syntax error belongs directly to the root block.
enum uint rootOwner = uint.max;

/// Seed for trivia-insensitive declaration `SyntaxHash` calculation.
enum ulong hashStart = doir.core.syntax.parser.hashStart;

/// Placeholder mixed into a parent block's `SyntaxHash` for each direct child declaration.
enum ulong childPlaceholderHash = 0x9e3779b97f4a7c15UL;

/// Controls whether a `language "name" { ... }` block is rejected as a diagnostic or recorded as a `LanguageBlock`.
public alias LanguageMode = doir.core.syntax.parser.LanguageMode;

/// Compiled singleton DOIR `libparse` grammar, rule-id table, and compiled `@fixit` table.
struct DoirGrammar {
	parse.grammar.CompiledGrammar compiled; /// Immutable `libparse` bytecode grammar; safe to share across worker threads.
	parse.fixit.FixitTable fixits; /// Compiled declarative `@fixit` table for DOIR diagnostics and quick-fixes.
	parse.grammar.RuleId program = parse.grammar.invalidRule; /// `program` rule id.
	parse.grammar.RuleId assignment = parse.grammar.invalidRule; /// `assignment` rule id.
	parse.grammar.RuleId declAssignment = parse.grammar.invalidRule; /// `decl_assignment` rule id.
	parse.grammar.RuleId changeLanguage = parse.grammar.invalidRule; /// `change_language` rule id.
	parse.grammar.RuleId exported = parse.grammar.invalidRule; /// `exported` rule id.
	parse.grammar.RuleId assignmentValue = parse.grammar.invalidRule; /// `assignment_value` rule id.
	parse.grammar.RuleId modifiedCall = parse.grammar.invalidRule; /// `modified_call` rule id.
	parse.grammar.RuleId identOrCall = parse.grammar.invalidRule; /// `ident_or_call` rule id.
	parse.grammar.RuleId callArgs = parse.grammar.invalidRule; /// `call_args` rule id.
	parse.grammar.RuleId callModifier = parse.grammar.invalidRule; /// `call_modifier` rule id.
	parse.grammar.RuleId deducibleType = parse.grammar.invalidRule; /// `deducible_type` rule id.
	parse.grammar.RuleId deducedMarker = parse.grammar.invalidRule; /// `deduced_marker` rule id.
	parse.grammar.RuleId parameter = parse.grammar.invalidRule; /// `parameter` rule id.
	parse.grammar.RuleId defaultAssign = parse.grammar.invalidRule; /// `default_assign` rule id.
	parse.grammar.RuleId functionType = parse.grammar.invalidRule; /// `FunctionType` rule id.
	parse.grammar.RuleId returnType = parse.grammar.invalidRule; /// `return_type` rule id.
	parse.grammar.RuleId typeRule = parse.grammar.invalidRule; /// `Type` rule id.
	parse.grammar.RuleId blockRule = parse.grammar.invalidRule; /// `Block` rule id.
	parse.grammar.RuleId blockOpen = parse.grammar.invalidRule; /// `block_open` rule id.
	parse.grammar.RuleId blockClose = parse.grammar.invalidRule; /// `block_close` rule id.
	parse.grammar.RuleId matchingBraces = parse.grammar.invalidRule; /// `matching_braces` rule id.
	parse.grammar.RuleId terminator = parse.grammar.invalidRule; /// `Terminator` rule id.
	parse.grammar.RuleId identifier = parse.grammar.invalidRule; /// `Identifier` rule id.
	parse.grammar.RuleId sourceInfo = parse.grammar.invalidRule; /// `SourceInfo` rule id.
	parse.grammar.RuleId constant = parse.grammar.invalidRule; /// `Constant` rule id.
	parse.grammar.RuleId numberConstant = parse.grammar.invalidRule; /// `NumberConstant` rule id.
	parse.grammar.RuleId stringLiteral = parse.grammar.invalidRule; /// `StringLiteral` rule id.
	parse.grammar.RuleId rawString = parse.grammar.invalidRule; /// `RawString` rule id.
	parse.grammar.RuleId charLiteral = parse.grammar.invalidRule; /// `CharLiteral` rule id.
	parse.grammar.RuleId longComment = parse.grammar.invalidRule; /// `LongComment` rule id.
	parse.grammar.RuleId lineComment = parse.grammar.invalidRule; /// `LineComment` rule id.
	parse.grammar.RuleId blank = parse.grammar.invalidRule; /// `_` trivia rule id.
	parse.grammar.RuleId wsc = parse.grammar.invalidRule; /// `wsc` trivia rule id.
	parse.grammar.RuleId badTopStmt = parse.grammar.invalidRule; /// `bad_top_stmt` recovery rule id.
	parse.grammar.RuleId badBlockStmt = parse.grammar.invalidRule; /// `bad_block_stmt` recovery rule id.
	bool hasFixits = false; /// True when `fixits` compiled cleanly.
	bool ready = false; /// True when `compiled` is ready for use.
}

/// One declaration or `language` block extracted from a `libparse` CST in preorder.
struct ParsedRecord {
	ecrs.registry.EntityId cstNode = ecrs.registry.invalidEntity; /// Backing CST entity inside `ParsedSyntax.tree.store`.
	uint spanStart = 0; /// Inclusive start byte offset in source.
	uint spanEnd = 0; /// Exclusive end byte offset in source (excluding trailing terminator and trivia).
	uint nameStart = noName; /// Inclusive start byte of declaration identifier, or `noName` when unnamed.
	uint nameEnd = 0; /// Exclusive end byte of declaration identifier.
	uint blockOpenByte = noBlock; /// Byte offset of `{` when value is a `Block`, else `noBlock`.
	uint blockCloseByte = noBlock; /// Byte offset of `}` when value is a `Block`, else `noBlock`.
	uint blockOpenToken = noBlock; /// `DocumentTokens` index of `{` when value is a `Block`, else `noBlock`.
	uint blockCloseToken = noBlock; /// `DocumentTokens` index of `}` when value is a `Block`, else `noBlock`.
	uint terminatorByte = 0; /// Byte offset of terminating `;`/newline, or `source.length` for EOF.
	uint firstToken = 0; /// First `DocumentTokens` index covered by this declaration.
	uint tokenCount = 0; /// Number of `DocumentTokens` entries covered by this declaration.
	uint end = 0; /// Preorder end record index (after all nested records inside `Block`).
	ulong hash = 0; /// Trivia-insensitive declaration hash (nested declarations replaced by `childPlaceholderHash`).
	bool isLanguageBlock = false; /// True for recorded `language "name" { ... }` blocks.
}

/// One syntax, literal, nesting, or language-block error extracted from a `libparse` CST.
struct ParsedError {
	uint at = 0; /// Byte offset of the error in the parsed text.
	uint opening = doir.core.components.source.noOpening; /// Opening `{` or `(` byte offset for unclosed delimiters, else `noOpening`.
	uint ownerRecord = rootOwner; /// Innermost `ParsedRecord` index whose block holds this error, or `rootOwner`.
	fp.string.String message; /// Human-readable diagnostic headline; owned.
	fp.string.String hint; /// Short repair hint shown as the primary annotation; owned.
	fp.string.String note; /// Brief beginner-friendly explanation; owned.
	doir.core.components.source.SyntaxFixes fixes; /// Inline quick-fixes translated from `libparse` `QuickFix`es.
	bool syntaxOrNesting = true; /// True for grammar/nesting errors reported by `doir --syntax` (`parse_diff.py`).
}

/// Result of skimming one `.doir` source slice through `libparse`.
/// Release with `scope(exit) free(syntax)`.
struct ParsedSyntax {
	parse.cst.SyntaxTree tree; /// Owned `libparse` ECRS CST (`store`, `root`, `DocumentTokens`, `DocumentSource`, `DocumentDiagnostics`).
	fp.dynarray.DynamicArray!ParsedRecord records; /// Preorder declarations and recorded language blocks; owned.
	fp.dynarray.DynamicArray!ParsedError errors; /// Syntax, literal, nesting, and language errors; owned.
	bool hasUnterminated = false; /// True when the slice ended inside an unterminated comment, string, or raw string.
}


// --- cached compiled DOIR grammar --------------------------------------------

private __gshared bc.spinlock.SpinLock grammarLock;
private __gshared DoirGrammar cachedGrammar;

private enum string canonicalDoirPeg = import("doir.peg");

private enum string doirLibparseOverlay = q"PEG
program <- _ (assignment / bad_top_stmt)* !.

@inline
assignment <- (change_language / decl_assignment) ~stmt_err(recover_stmt)

@top
@symbol
decl_assignment <- (exported _)? Identifier ^stmt_err _ ':' _ Type wsc (_ '=' ^stmt_err _ assignment_value)? (SourceInfo wsc)? Terminator _

@token
@semantic(keyword)
exported <- 'export' !UnicodeIdentifierContinue

@top
@symbol
change_language <- 'language' !UnicodeIdentifierContinue ^stmt_err _ '"' StringChar* '"' _ matching_braces _

@braces
matching_braces <- '{' enforested_content* '}'

@inline
enforested_content <- matching_braces / ![{}] .

@inline
assignment_value <- Block wsc / FunctionType wsc / Constant wsc / modified_call / ident_or_call

@inline
modified_call <- call_modifier _ Identifier _ call_args wsc

@inline
ident_or_call <- Identifier (wsc_call_args / wsc)

@inline
wsc_call_args <- _ call_args wsc

@parens
call_args <- '(' ^stmt_err _ (Identifier _ (',' _ Identifier _)*)? ')'

@token
@semantic(keyword)
call_modifier <- ('flatten' / 'inline' / 'tail') !UnicodeIdentifierContinue

@inline
deducible_type <- (deduced_marker _) / (Type _ default_assign?)

@token
@semantic(keyword)
deduced_marker <- 'deduced' !UnicodeIdentifierContinue _ 'type' !UnicodeIdentifierContinue

default_assign <- '=' ^stmt_err _ (Constant / Identifier) _

parameter <- Identifier _ ':' ^stmt_err _ deducible_type

@parens
FunctionType <- '(' ^stmt_err _ (parameter (',' _ parameter)*)? ')' return_type?

return_type <- _ '->' ^stmt_err _ Type

@inline
Type <- FunctionType / Identifier

@braces
Block <- (block_open ^block_err _ (assignment / bad_block_stmt)* block_close) ~block_err('')

@token
block_open <- '{'

@token
block_close <- '}'

@inline
recover_comment <- '/*' (!'*/' .)* '*/'?

recover_brace <- '{' (recover_brace / recover_comment / LineComment / RawString / StringLiteral / CharLiteral / ![{}] .)* '}'

@inline
recover_atom <- recover_brace / recover_comment / LineComment / RawString / StringLiteral / CharLiteral / !(';' / '\n' / '\r' / '}') .

@inline
recover_stmt <- recover_atom* (';' / '\r\n' / '\n' / '\r')? _

@inline
recover_top_stmt <- ((recover_brace / recover_comment / LineComment / RawString / StringLiteral / CharLiteral / !(';' / '\n' / '\r') .)+ (';' / '\r\n' / '\n' / '\r')? / (';' / '\r\n' / '\n' / '\r')) _

@inline
recover_block_stmt <- (recover_atom+ (';' / '\r\n' / '\n' / '\r')? / (';' / '\r\n' / '\n' / '\r')) _

bad_top_stmt <- &. ((^stmt_err !'') ~stmt_err(recover_top_stmt))

bad_block_stmt <- !'}' &. ((^stmt_err !'') ~stmt_err(recover_block_stmt))

@token
Terminator <- (';' / '\r\n' / '\n' / '\r') / !.

@token
@semantic(identifier)
Identifier <- '%' '"' StringChar* '"' / !Keywords ([%] / UnicodeIdentifierStart) IdentContinue*

@inline
Keywords <- ('deduced' / 'export' / 'flatten' / 'inline' / 'language' / 'tail') !UnicodeIdentifierContinue

@token
@semantic(punctuation)
SourceInfo <- ('<"' (!'"' .)* '":' / '<' (!':' .)* ':') IntegerConstant ('-' IntegerConstant)? ':' IntegerConstant ('-' IntegerConstant)? '>'

@inline
Constant <- NumberConstant / RawString / StringLiteral / CharLiteral

@token
@semantic(number)
NumberConstant <- '-'? (HexNumber / BinNumber / DotFloat / DecOrOctNumber)

@inline
HexNumber <- '0x' (HexDigit+ ('.' HexDigit* HexExponent? / HexExponent)? / '.' HexDigit+ HexExponent?)

@inline
BinNumber <- '0b' [01]+

@inline
DotFloat <- '.' [0-9]+ DecExponent?

@inline
DecOrOctNumber <- '0' (!([0-9.] / [eE]) / [0-9]* ('.' [0-9]* DecExponent? / DecExponent) / [0-7]*) / [1-9][0-9]* ('.' [0-9]* DecExponent? / DecExponent)?

@token
@semantic(string)
RawString <- '"""' '"'* (!'"""' .)* '"""' '"'*

@token
@semantic(string)
StringLiteral <- '"' StringChar* '"'

@token
@semantic(string)
CharLiteral <- '\'' StringChar '\''

@inline
HexDigit <- [a-fA-F0-9]

@inline
HexExponent <- [pP] [-+]? [0-9]+

@inline
DecExponent <- [eE] [-+]? [0-9]+

@inline
StringChar <- (!["\n\r\\] .) / ('\\' ['"?\\%abfnrtv]) / ('\\' [0-7]+) / ('\\x' HexDigit+) / ('\\u' HexDigit HexDigit HexDigit HexDigit) / ('\\U' HexDigit HexDigit HexDigit HexDigit HexDigit HexDigit HexDigit HexDigit)

@trivia
_ <- ([ \t\n\v\f\r\x85\xA0\u2028\u2029\u0020\u3000\u1680\u2000-\u2006\u2008-\u200A\u205F\u00A0\u2007\u202F] / LongComment / LineComment)*

@trivia
wsc <- ([ \t\v\f\x85\xA0\u2028\u2029\u0020\u3000\u1680\u2000-\u2006\u2008-\u200A\u205F\u00A0\u2007\u202F] / LongComment / LineComment)*

@trivia
@semantic(comment)
LongComment <- '/*' ^stmt_err (!'*/' .)* '*/'

@trivia
@semantic(comment)
LineComment <- ('//' / '#') (!('\n' / '\r') .)*

@fixit(D001) {
	tier:    fingerprint
	bad:     "$name:Identifier = $value:Constant"
	good:    "$name : _ = $value"
	message: "expected `:` after declaration name"
	title:   "Insert `: _`"
	sample:  name = "x", value = "1"
}

@fixit(D002) {
	tier:    fingerprint
	bad:     "$name:Identifier : = $value:Constant"
	good:    "$name : _ = $value"
	message: "expected a type after `:`"
	title:   "Insert `_`"
	sample:  name = "x", value = "1"
}
PEG";

/// Returns the shared lazily-compiled `DoirGrammar`, or null if compilation was refused by the allocator.
/// Safe to call from multiple worker threads concurrently.
///
/// Returns: Pointer to the shared immutable `DoirGrammar`, or null on refusal.
///
/// Examples:
/// ---
/// const grammar = doirGrammar();
/// assert(grammar !is null);
/// assert(grammar.ready);
/// ---
const(DoirGrammar)* doirGrammar() @trusted {
	bc.spinlock.lockForReading(grammarLock);
	if (cachedGrammar.ready) {
		bc.spinlock.unlockForReading(grammarLock);
		return &cachedGrammar;
	}
	bc.spinlock.unlockForReading(grammarLock);

	bc.spinlock.lockForWriting(grammarLock);
	scope(exit) bc.spinlock.unlockForWriting(grammarLock);
	if (cachedGrammar.ready) return &cachedGrammar;

	if (!buildDoirGrammar(cachedGrammar)) return null;
	return &cachedGrammar;
}

/// Pre-compiles the shared `DoirGrammar` before allocation-limited regions so subsequent parses perform zero grammar compilation.
///
/// Returns: True when the grammar is ready.
///
/// Examples:
/// ---
/// assert(warmDoirGrammar());
/// ---
bool warmDoirGrammar() {
	return doirGrammar() !is null;
}

private bool buildIdentContinueClass(ref parse.grammar.Grammar grammar) @trusted {
	immutable uniCont = parse.grammar.findRule(grammar, "UnicodeIdentifierContinue");
	if (uniCont == parse.grammar.invalidRule) return false;
	immutable bodyId = grammar.rules[uniCont].bodyExpr;
	if (bodyId == parse.grammar.invalidExpr) return false;
	const node = grammar.expressions[bodyId];
	if (node.kind != parse.grammar.ExprKind.charClass) return false;

	const span = grammar.charClasses[node.first];
	immutable rangeStart = span.start;
	immutable rangeCount = span.count;
	fp.dynarray.DynamicArray!(uint[2]) ranges;
	scope(exit) fp.dynarray.free(ranges);
	if (!fp.dynarray.reserve(ranges, rangeCount + 1)) return false;
	bool insertedDot = false;
	foreach (i; 0 .. rangeCount) {
		immutable pair = grammar.charRanges[rangeStart + i];
		if (!insertedDot && pair[0] > '.') {
			if (!fp.dynarray.pushBack(ranges, [cast(uint) '.', cast(uint) '.'])) return false;
			insertedDot = true;
		}
		if (!fp.dynarray.pushBack(ranges, pair)) return false;
	}
	if (!insertedDot && !fp.dynarray.pushBack(ranges, [cast(uint) '.', cast(uint) '.'])) return false;

	immutable ruleId = parse.grammar.addRule(grammar, "IdentContinue");
	if (ruleId == parse.grammar.invalidRule) return false;
	immutable exprId = parse.grammar.exprCharClass(grammar, fp.dynarray.slice(ranges), parse.grammar.NegationMode.positive);
	if (exprId == parse.grammar.invalidExpr) return false;
	parse.grammar.setRuleBody(grammar, ruleId, exprId);
	parse.grammar.setRuleRole(grammar, ruleId, parse.grammar.RuleRole.inlined);
	return true;
}

private void cacheRuleIds(ref DoirGrammar output, ref const parse.grammar.Grammar grammar) {
	output.program = parse.grammar.findRule(grammar, "program");
	output.assignment = parse.grammar.findRule(grammar, "assignment");
	output.declAssignment = parse.grammar.findRule(grammar, "decl_assignment");
	output.changeLanguage = parse.grammar.findRule(grammar, "change_language");
	output.exported = parse.grammar.findRule(grammar, "exported");
	output.assignmentValue = parse.grammar.findRule(grammar, "assignment_value");
	output.modifiedCall = parse.grammar.findRule(grammar, "modified_call");
	output.identOrCall = parse.grammar.findRule(grammar, "ident_or_call");
	output.callArgs = parse.grammar.findRule(grammar, "call_args");
	output.callModifier = parse.grammar.findRule(grammar, "call_modifier");
	output.deducibleType = parse.grammar.findRule(grammar, "deducible_type");
	output.deducedMarker = parse.grammar.findRule(grammar, "deduced_marker");
	output.parameter = parse.grammar.findRule(grammar, "parameter");
	output.defaultAssign = parse.grammar.findRule(grammar, "default_assign");
	output.functionType = parse.grammar.findRule(grammar, "FunctionType");
	output.returnType = parse.grammar.findRule(grammar, "return_type");
	output.typeRule = parse.grammar.findRule(grammar, "Type");
	output.blockRule = parse.grammar.findRule(grammar, "Block");
	output.blockOpen = parse.grammar.findRule(grammar, "block_open");
	output.blockClose = parse.grammar.findRule(grammar, "block_close");
	output.matchingBraces = parse.grammar.findRule(grammar, "matching_braces");
	output.terminator = parse.grammar.findRule(grammar, "Terminator");
	output.identifier = parse.grammar.findRule(grammar, "Identifier");
	output.sourceInfo = parse.grammar.findRule(grammar, "SourceInfo");
	output.constant = parse.grammar.findRule(grammar, "Constant");
	output.numberConstant = parse.grammar.findRule(grammar, "NumberConstant");
	output.stringLiteral = parse.grammar.findRule(grammar, "StringLiteral");
	output.rawString = parse.grammar.findRule(grammar, "RawString");
	output.charLiteral = parse.grammar.findRule(grammar, "CharLiteral");
	output.longComment = parse.grammar.findRule(grammar, "LongComment");
	output.lineComment = parse.grammar.findRule(grammar, "LineComment");
	output.blank = parse.grammar.findRule(grammar, "_");
	output.wsc = parse.grammar.findRule(grammar, "wsc");
	output.badTopStmt = parse.grammar.findRule(grammar, "bad_top_stmt");
	output.badBlockStmt = parse.grammar.findRule(grammar, "bad_block_stmt");
}

private parse.grammar.LexicalMatch matchDoirRawString(const(char)[] source, size_t offset, void* userData) {
	cast(void) userData;
	if (offset + 6 > source.length) return parse.grammar.LexicalMatch.init;
	size_t quotes = 0;
	while (offset + quotes < source.length && source[offset + quotes] == '\"') ++quotes;
	if (quotes < 3) return parse.grammar.LexicalMatch.init;
	size_t cursor = offset + quotes;
	while (cursor < source.length) {
		if (source[cursor] != '\"') {
			++cursor;
			continue;
		}
		size_t run = 0;
		while (cursor + run < source.length && source[cursor + run] == '\"') ++run;
		if (run >= quotes) return parse.grammar.LexicalMatch(cursor + run, parse.grammar.invalidToken, true);
		cursor += run;
	}
	return parse.grammar.LexicalMatch.init;
}

private bool buildDoirGrammar(ref DoirGrammar output) @trusted {
	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);

	auto baseLoaded = parse.peg.parsePegInto(grammar, canonicalDoirPeg);
	scope(exit) parse.peg.free(baseLoaded);
	if (!baseLoaded.ok) return false;
	if (!buildIdentContinueClass(grammar)) return false;

	auto overlayLoaded = parse.peg.parsePegInto(grammar, doirLibparseOverlay);
	scope(exit) parse.peg.free(overlayLoaded);
	if (!overlayLoaded.ok) return false;

	immutable rawHook = parse.grammar.registerLexicalHook(grammar, "raw_string", &matchDoirRawString);
	if (rawHook == parse.grammar.noHook || !parse.grammar.bindRuleToHook(grammar, "RawString", rawHook)) return false;
	parse.grammar.setRuleRole(grammar, parse.grammar.findRule(grammar, "UnicodeIdentifierStart"), parse.grammar.RuleRole.inlined);
	parse.grammar.setRuleRole(grammar, parse.grammar.findRule(grammar, "UnicodeIdentifierContinue"), parse.grammar.RuleRole.inlined);
	parse.grammar.setTriviaRule(grammar, parse.grammar.findRule(grammar, "_"));
	parse.grammar.setStartRule(grammar, parse.grammar.findRule(grammar, "program"));

	cacheRuleIds(output, grammar);
	output.compiled = parse.grammar.compileGrammar(grammar);
	if (!output.compiled.ok) return false;
	if (fp.dynarray.size(grammar.fixits.examples) > 0) {
		output.fixits = parse.fixit.compileFixits(output.compiled, grammar.fixits);
		output.hasFixits = output.fixits.ok;
	}
	output.ready = true;
	return true;
}


// --- lifecycle ---------------------------------------------------------------

/// Releases all owned CST storage, records, and diagnostics inside `syntax`.
///
/// Params:
///   syntax = Parsed syntax structure to free.
///
/// Examples:
/// ---
/// ParsedSyntax syntax;
/// free(syntax);
/// assert(syntax.records.isNull);
/// ---
void free(ref ParsedSyntax syntax) {
	parse.cst.free(syntax.tree);
	fp.dynarray.free(syntax.records);
	foreach (ref item; fp.dynarray.slice(syntax.errors)) {
		fp.string.free(item.message);
		fp.string.free(item.hint);
		fp.string.free(item.note);
	}
	fp.dynarray.free(syntax.errors);
	syntax = ParsedSyntax.init;
}


// --- skimming via libparse ---------------------------------------------------

/// Parses `source` via `libparse` into an ECRS CST, collecting preorder `ParsedRecord`s, `SyntaxHash`es, and `ParsedError`s.
/// Returns false only on allocation refusal (leaving `syntax` empty).
///
/// Params:
///   source = UTF-8 DOIR source slice to parse.
///   syntax = Output `ParsedSyntax` (freed first if non-empty).
///   baseDepth = Enclosing block nesting depth for `IL-Nest` checks (`0` at file root).
///   languageMode = Whether `language "name" { ... }` blocks are rejected or recorded.
///
/// Returns: True on success (even with syntax errors recorded), or false on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// ParsedSyntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("a : T = 1\nb : = 2\nc : T = 3\n", syntax));
/// assert(fp.dynarray.size(syntax.records) == 2);
/// assert(fp.dynarray.size(syntax.errors) == 1);
/// ---
bool skim(const(char)[] source, ref ParsedSyntax syntax, uint baseDepth = 0, LanguageMode languageMode = LanguageMode.reject) @trusted {
	free(syntax);
	const grammar = doirGrammar();
	if (grammar is null) return false;

	parse.vm.ParseOptions options;
	immutable scaled = source.length * 2048;
	options.maxSteps = scaled > parse.vm.defaultMaxSteps ? scaled : parse.vm.defaultMaxSteps;
	options.storageMode = parse.cst.CstStorageMode.compact;
	options.repair = parse.vm.RepairPolicy.disabled;
	if (grammar.hasFixits) options.advisor = parse.fixit.advisorFor(grammar.fixits);

	auto parsed = parse.vm.parseDocument(grammar.compiled, source, options);
	if (parsed.allocationFailed || parsed.tree.root == ecrs.registry.invalidEntity) {
		parse.vm.free(parsed);
		return false;
	}
	syntax.tree = parsed.tree;
	parsed.tree = parse.cst.SyntaxTree.init;

	SkimCollector collector = SkimCollector(grammar, &syntax, source, baseDepth, languageMode);
	if (!collectBlockChildren(collector, syntax.tree.root, baseDepth) || !collectParseDiagnostics(collector)) {
		free(syntax);
		return false;
	}
	sortErrorsByOffset(syntax.errors);
	syntax.hasUnterminated = detectUnterminatedTail(syntax, source);
	return true;
}

private void sortErrorsByOffset(ref fp.dynarray.DynamicArray!ParsedError errors) {
	auto slice = fp.dynarray.slice(errors);
	ParsedError swapped;
	foreach (i; 1 .. slice.length) {
		for (size_t j = i; j > 0 && slice[j - 1].at > slice[j].at; --j) {
			swapped = slice[j];
			slice[j] = slice[j - 1];
			slice[j - 1] = swapped;
		}
	}
}

private ulong hashRawTokenSlice(ulong seed, const(char)[] slice) {
	ulong value = seed;
	size_t index = 0;
	while (index < slice.length) {
		immutable character = slice[index];
		if (character == ';' || character == '\n' || character == '\r' || character == ' ' || character == '\t') {
			++index;
			continue;
		}
		if (character == '-' && index + 1 < slice.length && slice[index + 1] == '>') {
			value = fp.algorithms.combine(value, parse.grammar.invalidRule);
			value = fp.algorithms.combine(value, fp.algorithms.hashBytes(cast(const(ubyte)[]) slice[index .. index + 2]));
			index += 2;
			continue;
		}
		if (character == ':' || character == '=' || character == '(' || character == ')' || character == ',' || character == '{' || character == '}') {
			value = fp.algorithms.combine(value, parse.grammar.invalidRule);
			value = fp.algorithms.combine(value, fp.algorithms.hashBytes(cast(const(ubyte)[]) slice[index .. index + 1]));
			++index;
			continue;
		}
		immutable start = index;
		++index;
		while (index < slice.length) {
			immutable next = slice[index];
			if (next == ';' || next == '\n' || next == '\r' || next == ' ' || next == '\t'
				|| next == ':' || next == '=' || next == '(' || next == ')' || next == ',' || next == '{' || next == '}'
				|| (next == '-' && index + 1 < slice.length && slice[index + 1] == '>'))
				break;
			++index;
		}
		value = fp.algorithms.combine(value, parse.grammar.invalidRule);
		value = fp.algorithms.combine(value, fp.algorithms.hashBytes(cast(const(ubyte)[]) slice[start .. index]));
	}
	return value;
}

/// Mixes into `seed` the significant tokens of `syntax` covering `[firstToken, endToken)`, replacing direct child declarations with `childPlaceholderHash`.
///
/// Params:
///   seed = Running FNV hash seed (`hashStart` at the start of a declaration).
///   syntax = Parsed syntax holding `DocumentTokens` and `records`.
///   source = Source text `syntax` was parsed from.
///   firstToken = Inclusive first `DocumentTokens` index.
///   endToken = Exclusive end `DocumentTokens` index.
///   firstChild = First direct child record index inside this span, or `uint.max` for none.
///
/// Returns: Updated 64-bit hash.
///
/// Examples:
/// ---
/// ParsedSyntax first, second;
/// scope(exit) { free(first); free(second); }
/// assert(skim("ns : namespace = {\n\tx : T = 1\n}\n", first));
/// assert(skim("ns : namespace = {\n\tx : T = 9 // changed\n}\n", second));
/// assert(first.records[0].hash == second.records[0].hash);
/// ---
ulong hashTokensRange(ulong seed, ref const ParsedSyntax syntax, const(char)[] source, size_t firstToken, size_t endToken, size_t firstChild = uint.max) @trusted {
	const grammar = doirGrammar();
	const tokens = parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
	const records = fp.dynarray.slice(syntax.records);
	ulong value = seed;
	size_t child = firstChild;
	size_t index = firstToken;
	while (index < endToken && index < tokens.length) {
		if (child < records.length && index == records[child].firstToken) {
			value = fp.algorithms.combine(value, childPlaceholderHash);
			index = records[child].firstToken + records[child].tokenCount;
			child = records[child].end;
			continue;
		}
		const token = &tokens[index++];
		if (token.kind == parse.cst.NodeKind.trivia || token.byteLength == 0) continue;
		if (grammar !is null && token.ruleId == grammar.terminator) continue;
		const slice = source[token.startByte .. token.startByte + token.byteLength];
		if (token.ruleId == parse.grammar.invalidRule) {
			value = hashRawTokenSlice(value, slice);
			continue;
		}
		value = fp.algorithms.combine(value, token.ruleId);
		value = fp.algorithms.combine(value, fp.algorithms.hashBytes(cast(const(ubyte)[]) slice));
	}
	return value;
}

/// Mixes all significant tokens of `syntax` (for chunked large-block hashing) into `seed`, replacing top-level records with `childPlaceholderHash`.
///
/// Params:
///   seed = Running hash seed.
///   syntax = Parsed piece syntax.
///   source = Source text of the piece.
///
/// Returns: Updated 64-bit hash.
///
/// Examples:
/// ---
/// ParsedSyntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("x : T = 1\n", syntax));
/// assert(hashAllTokens(hashStart, syntax, "x : T = 1\n") != hashStart);
/// ---
ulong hashAllTokens(ulong seed, ref const ParsedSyntax syntax, const(char)[] source) @trusted {
	const tokens = parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
	immutable firstChild = fp.dynarray.size(syntax.records) > 0 ? 0 : uint.max;
	return hashTokensRange(seed, syntax, source, 0, tokens.length, firstChild);
}


// --- CST-to-Description lowering ---------------------------------------------

/// Describes `syntax.records[recordIndex]` into `description` (`doir.core.syntax.parser.Write` sequence) without touching any target ECRS store.
/// Safe to run on worker threads sharing `strings`.
///
/// Params:
///   syntax = Parsed syntax holding the `libparse` CST.
///   source = Source text `syntax` was parsed from.
///   recordIndex = Index into `syntax.records`.
///   strings = Interned string table for identifiers and decoded literals.
///   description = Output write sequence; caller releases via `doir.core.syntax.parser.free`.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.core.syntax.parser;
/// ParsedSyntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("x : std.u8 = 42\n", syntax));
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.syntax.parser.Description description;
/// scope(exit) doir.core.syntax.parser.free(description);
/// assert(describe(syntax, "x : std.u8 = 42\n", 0, strings, description));
/// assert(description.parts == 0);
/// ---
bool describe(ref const ParsedSyntax syntax, const(char)[] source, size_t recordIndex, ref doir.core.strings.Strings strings, ref doir.core.syntax.parser.Description description) @trusted {
	assert(recordIndex < fp.dynarray.size(syntax.records), "record index out of bounds in doir.parser.describe");
	version(unittest) core.atomic.atomicOp!"+="(bc.platform.asShared(doir.core.syntax.parser.builds), 1);
	const grammar = doirGrammar();
	if (grammar is null) return false;
	const rec = &syntax.records[recordIndex];
	Describer context = Describer(grammar, &syntax.tree.store, syntax.tree.root, source, &strings, &description, parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root));
	if (rec.isLanguageBlock) return describeLanguageBlock(context, rec.cstNode);
	return describeDeclAssignment(context, rec.cstNode, *rec);
}

/// Builds `syntax.records[recordIndex]` directly into `builder`'s ECRS store via `describe` + `doir.core.syntax.parser.apply`.
///
/// Params:
///   syntax = Parsed syntax holding the `libparse` CST.
///   source = Source text `syntax` was parsed from.
///   recordIndex = Index into `syntax.records`.
///   builder = Target entity builder.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import doir.core.syntax.parser;
/// static import ecrs.context;
/// static import fp.dynarray;
/// ParsedSyntax syntax;
/// scope(exit) free(syntax);
/// assert(skim("x : T = 7\n", syntax));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable decl = ecrs.context.addEntity(store);
/// auto builder = doir.core.syntax.parser.Builder(&store, &strings, decl);
/// scope(exit) fp.dynarray.free(builder.parts);
/// assert(build(syntax, "x : T = 7\n", 0, builder));
/// ---
bool build(ref const ParsedSyntax syntax, const(char)[] source, size_t recordIndex, ref doir.core.syntax.parser.Builder builder) @trusted {
	doir.core.syntax.parser.Description description;
	scope(exit) doir.core.syntax.parser.free(description);
	if (!describe(syntax, source, recordIndex, *builder.strings, description)) return false;
	return doir.core.syntax.parser.apply(description, builder);
}


// --- skim collector helpers --------------------------------------------------

private struct SkimCollector {
	const(DoirGrammar)* grammar;
	ParsedSyntax* syntax;
	const(char)[] source;
	uint baseDepth;
	LanguageMode languageMode;
}

private struct TrimmedSpan {
	uint spanEnd;
	uint termByte;
}

private struct TokenRange {
	uint startByte;
	uint endByte;
	bool found;
}

private struct RefinedError {
	const(char)[] message;
	const(char)[] hint;
	const(char)[] note;
}

private struct DescribedType {
	doir.core.syntax.parser.TypeRef typeRef;
	const(char)[] identText;
	bool ok;
}

private struct DecodedConstant {
	doir.core.components.ast.ConstantVal value;
	bool ok;
}

private bool pushError(ref SkimCollector collector, uint at, uint opening, uint ownerRecord, const(char)[] message, const(char)[] hint, const(char)[] note, bool syntaxOrNesting, doir.core.components.source.SyntaxFixes fixes = doir.core.components.source.SyntaxFixes.init) @trusted {
	ParsedError parsedError;
	parsedError.at = at;
	parsedError.opening = opening;
	parsedError.ownerRecord = ownerRecord;
	parsedError.fixes = fixes;
	parsedError.syntaxOrNesting = syntaxOrNesting;
	auto clonedMessage = fp.string.clone(message);
	auto clonedHint = fp.string.clone(hint);
	auto clonedNote = fp.string.clone(note);
	if (clonedMessage.isNull || clonedHint.isNull || clonedNote.isNull) {
		if (!clonedMessage.isNull) fp.string.free(clonedMessage.get);
		if (!clonedHint.isNull) fp.string.free(clonedHint.get);
		if (!clonedNote.isNull) fp.string.free(clonedNote.get);
		return false;
	}
	parsedError.message = clonedMessage.get;
	parsedError.hint = clonedHint.get;
	parsedError.note = clonedNote.get;
	return fp.dynarray.pushBack(collector.syntax.errors, parsedError);
}

private bool nodeHasError(ref const ecrs.context.Context store, ecrs.registry.EntityId node) {
	immutable info = parse.cst.syntaxNodeOf(store, node);
	return (info.flags & (parse.cst.NodeFlag.hasError | parse.cst.NodeFlag.recovered)) != 0
		|| info.kind == parse.cst.NodeKind.error || info.kind == parse.cst.NodeKind.missing;
}

private ecrs.registry.EntityId findChildRule(ref const ecrs.context.Context store, ecrs.registry.EntityId parent, parse.grammar.RuleId ruleId) {
	foreach (child; parse.cst.childrenOf(store, parent))
		if (parse.cst.syntaxNodeOf(store, child).ruleId == ruleId) return child;
	return ecrs.registry.invalidEntity;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private bool collectBlockChildren(ref SkimCollector collector, ecrs.registry.EntityId container, uint blockDepth) @trusted {
	if (blockDepth > doir.core.limits.maxNesting + 2) return true;
	const store = &collector.syntax.tree.store;
	foreach (child; parse.cst.childrenOf(*store, container)) {
		immutable node = parse.cst.syntaxNodeOf(*store, child);
		if (node.ruleId == collector.grammar.changeLanguage) {
			if (!nodeHasError(*store, child) && !collectLanguageBlock(collector, child)) return false;
		} else if (node.ruleId == collector.grammar.declAssignment) {
			if (!collectDeclAssignment(collector, child, blockDepth)) return false;
		}
	}
	return true;
}

private TrimmedSpan trimAssignmentEnd(ref const SkimCollector collector, ref const parse.cst.SyntaxNode declNode) @trusted {
	const tokens = parse.cst.documentTokensOf(collector.syntax.tree.store, collector.syntax.tree.root);
	immutable firstTok = declNode.firstToken;
	immutable endTok = declNode.firstToken + declNode.tokenCount;
	uint termByte = cast(uint) collector.source.length;
	size_t limit = endTok;
	for (size_t i = endTok; i > firstTok; --i) {
		const token = &tokens[i - 1];
		if (token.kind == parse.cst.NodeKind.trivia) continue;
		if (token.ruleId == collector.grammar.terminator) {
			termByte = token.startByte;
			limit = i - 1;
			break;
		}
		break;
	}
	while (limit > firstTok) {
		const token = &tokens[limit - 1];
		if (token.kind != parse.cst.NodeKind.trivia && token.byteLength > 0)
			return TrimmedSpan(token.startByte + token.byteLength, termByte);
		--limit;
	}
	return TrimmedSpan(cast(uint) declNode.startByte, termByte);
}

private TokenRange findFirstTokenByRule(ref const SkimCollector collector, ref const parse.cst.SyntaxNode node, parse.grammar.RuleId ruleId) @trusted {
	const tokens = parse.cst.documentTokensOf(collector.syntax.tree.store, collector.syntax.tree.root);
	immutable endTok = node.firstToken + node.tokenCount;
	foreach (i; node.firstToken .. endTok) {
		if (tokens[i].ruleId == ruleId)
			return TokenRange(tokens[i].startByte, tokens[i].startByte + tokens[i].byteLength, true);
	}
	return TokenRange.init;
}

private bool checkAssignmentLiterals(ref SkimCollector collector, ref const parse.cst.SyntaxNode declNode, uint ownerRecord, uint funcTypeDepth, ecrs.registry.EntityId declEntity) @trusted {
	const tokens = parse.cst.documentTokensOf(collector.syntax.tree.store, collector.syntax.tree.root);
	immutable endTok = declNode.firstToken + declNode.tokenCount;
	immutable blockChild = findChildRule(collector.syntax.tree.store, declEntity, collector.grammar.blockRule);
	uint skipFirst = uint.max;
	uint skipEnd = 0;
	if (blockChild != ecrs.registry.invalidEntity) {
		immutable bNode = parse.cst.syntaxNodeOf(collector.syntax.tree.store, blockChild);
		skipFirst = bNode.firstToken;
		skipEnd = bNode.firstToken + bNode.tokenCount;
	}
	foreach (i; declNode.firstToken .. endTok) {
		if (i >= skipFirst && i < skipEnd) continue;
		const token = &tokens[i];
		const slice = collector.source[token.startByte .. token.startByte + token.byteLength];
		if (token.ruleId == collector.grammar.sourceInfo) {
			if (readSourceAnnotation(slice).overflow) {
				if (!pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
					"AT-Source: a source annotation's lines and columns must fit in 64 bits",
					"write the line and column where the declaration is in its file",
					"DOIR source annotations hold 64-bit line and column numbers.", false))
					return false;
			}
		} else if (token.ruleId == collector.grammar.numberConstant && !isFloatSpelling(slice)) {
			if (!checkIntegerOverflow(collector, token.startByte, slice, ownerRecord)) return false;
		} else if (token.ruleId == collector.grammar.stringLiteral && slice.length >= 2) {
			immutable problem = doir.core.syntax.literals.decodeString(slice[1 .. $ - 1], null).error;
			if (problem !is null) {
				if (!pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
					problem, "keep `\\x` and octal escapes at or below 0xFF, and `\\u` and `\\U` escapes to Unicode scalar values",
					"String escapes must fit in a byte or a valid Unicode scalar value.", false))
					return false;
			}
		} else if (token.ruleId == collector.grammar.charLiteral && slice.length >= 2) {
			size_t pos = 1;
			immutable decoded = doir.core.syntax.literals.stringChar(slice, pos);
			if (decoded.overflow) {
				if (!pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
					"V-Literal: a character literal must be a Unicode scalar value",
					"use a code point up to U+10FFFF, outside the surrogates U+D800 to U+DFFF",
					"Character literals represent a single Unicode scalar value.", false))
					return false;
			}
		}
	}
	return checkFunctionTypeNesting(collector, declEntity, funcTypeDepth, ownerRecord);
}

// bounded: depth is capped at `doir.core.limits.maxNesting`
private bool checkFunctionTypeNesting(ref SkimCollector collector, ecrs.registry.EntityId node, uint depth, uint ownerRecord) @trusted {
	if (depth > doir.core.limits.maxNesting) {
		immutable info = parse.cst.syntaxNodeOf(collector.syntax.tree.store, node);
		return pushError(collector, cast(uint) info.startByte, doir.core.components.source.noOpening, ownerRecord,
			"IL-Nest: blocks and function types are nested deeper than the compiler allows",
			"extract an inner function type or block to a named declaration",
			"DOIR guarantees at least 256 levels of nesting (IL-Nest).", true);
	}
	foreach (child; parse.cst.childrenOf(collector.syntax.tree.store, node)) {
		immutable info = parse.cst.syntaxNodeOf(collector.syntax.tree.store, child);
		if (info.ruleId == collector.grammar.blockRule) continue;
		immutable nextDepth = info.ruleId == collector.grammar.functionType ? depth + 1 : depth;
		if (!checkFunctionTypeNesting(collector, child, nextDepth, ownerRecord)) return false;
	}
	return true;
}

private bool checkIntegerOverflow(ref SkimCollector collector, uint startByte, const(char)[] spelled, uint ownerRecord) @trusted {
	if (!doir.core.syntax.literals.integerValue(spelled).overflow) return true;
	doir.core.wide_numbers.U128 wideMag;
	bool wideNeg;
	bool wideOverflow;
	wideNeg = false;
	wideOverflow = false;
	doir.core.wide_numbers.parseInteger128(spelled, wideMag, wideNeg, wideOverflow);
	if (!wideOverflow) return true;
	immutable neg = spelled.length > 0 && spelled[0] == '-';
	return pushError(collector, startByte, doir.core.components.source.noOpening, ownerRecord,
		"V-Literal: an integer literal must fit in 128 bits",
		neg ? "write a value at or above -2^127" : "write a value below 2^128",
		"Integer literals are decoded up to 128 bits.", false);
}

private bool blockHasOwnUnclosedError(ref const SkimCollector collector, ecrs.registry.EntityId blockEntity) {
	immutable bNode = parse.cst.syntaxNodeOf(collector.syntax.tree.store, blockEntity);
	if (bNode.byteLength == 0 || bNode.tokenCount == 0) return true;
	const tokens = parse.cst.documentTokensOf(collector.syntax.tree.store, collector.syntax.tree.root);
	immutable bEnd = bNode.firstToken + bNode.tokenCount;
	const lastTok = &tokens[bEnd - 1];
	return lastTok.ruleId != collector.grammar.blockClose || lastTok.kind != parse.cst.NodeKind.token || (lastTok.startByte + lastTok.byteLength) != (bNode.startByte + bNode.byteLength);
}

private struct BlockBraces {
	uint openByte = noBlock;
	uint closeByte = noBlock;
	uint openToken = noBlock;
	uint closeToken = noBlock;
}

private BlockBraces findBlockBraces(ref const SkimCollector collector, ref const parse.cst.SyntaxNode bNode) {
	BlockBraces result;
	result.openByte = cast(uint) bNode.startByte;
	result.closeByte = cast(uint) (bNode.startByte + bNode.byteLength - 1);
	const tokens = parse.cst.documentTokensOf(collector.syntax.tree.store, collector.syntax.tree.root);
	immutable bEnd = bNode.firstToken + bNode.tokenCount;
	foreach (tokIdx; bNode.firstToken .. bEnd) {
		if (tokens[tokIdx].ruleId == collector.grammar.blockOpen && tokens[tokIdx].kind == parse.cst.NodeKind.token) {
			result.openToken = cast(uint) tokIdx;
			result.openByte = tokens[tokIdx].startByte;
			break;
		}
	}
	for (size_t tokIdx = bEnd; tokIdx > bNode.firstToken; --tokIdx) {
		if (tokens[tokIdx - 1].ruleId == collector.grammar.blockClose && tokens[tokIdx - 1].kind == parse.cst.NodeKind.token) {
			result.closeToken = cast(uint) (tokIdx - 1);
			result.closeByte = tokens[tokIdx - 1].startByte;
			break;
		}
	}
	return result;
}

private bool collectDeclAssignment(ref SkimCollector collector, ecrs.registry.EntityId declEntity, uint blockDepth) @trusted {
	const store = &collector.syntax.tree.store;
	immutable blockEntity = findChildRule(*store, declEntity, collector.grammar.blockRule);
	if (blockEntity == ecrs.registry.invalidEntity) {
		if (nodeHasError(*store, declEntity)) return true;
	} else {
		// Skip declarations whose header failed or whose block stayed unclosed; errors inside a closed block keep the enclosing declaration alive.
		if (blockHasOwnUnclosedError(collector, blockEntity)) return true;
		if (headerHasError(collector, declEntity, blockEntity)) return true;
	}

	immutable declNode = parse.cst.syntaxNodeOf(*store, declEntity);
	immutable trimmed = trimAssignmentEnd(collector, declNode);
	immutable nameRange = findFirstTokenByRule(collector, declNode, collector.grammar.identifier);
	if (!nameRange.found) return true;
	immutable isUnnamed = collector.source[nameRange.startByte .. nameRange.endByte] == "_";

	immutable recIndex = cast(uint) fp.dynarray.size(collector.syntax.records);
	if (!fp.dynarray.pushBack(collector.syntax.records, ParsedRecord.init)) return false;

	BlockBraces braces;
	if (blockEntity != ecrs.registry.invalidEntity) {
		if (blockDepth >= doir.core.limits.maxNesting) {
			cast(void) fp.dynarray.removeLast(collector.syntax.records);
			immutable bNode = parse.cst.syntaxNodeOf(*store, blockEntity);
			return pushError(collector, cast(uint) bNode.startByte, doir.core.components.source.noOpening,
				ownerRecordForDepth(collector, recIndex),
				"IL-Nest: blocks and function types are nested deeper than the compiler allows",
				"extract an inner block to a named declaration",
				"DOIR guarantees at least 256 levels of nesting (IL-Nest).", true);
		}
		immutable bNode = parse.cst.syntaxNodeOf(*store, blockEntity);
		braces = findBlockBraces(collector, bNode);
		collector.syntax.records[recIndex].blockOpenByte = braces.openByte;
		collector.syntax.records[recIndex].blockCloseByte = braces.closeByte;
		if (!collectBlockChildren(collector, blockEntity, blockDepth + 1)) return false;
	}

	auto rec = &collector.syntax.records[recIndex];
	rec.cstNode = declEntity;
	rec.spanStart = cast(uint) declNode.startByte;
	rec.spanEnd = trimmed.spanEnd;
	rec.nameStart = isUnnamed ? noName : nameRange.startByte;
	rec.nameEnd = isUnnamed ? 0 : nameRange.endByte;
	rec.blockOpenByte = braces.openByte;
	rec.blockCloseByte = braces.closeByte;
	rec.blockOpenToken = braces.openToken;
	rec.blockCloseToken = braces.closeToken;
	rec.terminatorByte = trimmed.termByte;
	rec.firstToken = declNode.firstToken;
	rec.tokenCount = declNode.tokenCount;
	rec.end = cast(uint) fp.dynarray.size(collector.syntax.records);
	immutable firstChild = recIndex + 1 < rec.end ? recIndex + 1 : uint.max;
	rec.hash = hashTokensRange(hashStart, *collector.syntax, collector.source, rec.firstToken, rec.firstToken + rec.tokenCount, firstChild);

	immutable parentOwner = ownerRecordForDepth(collector, recIndex);
	return checkAssignmentLiterals(collector, declNode, parentOwner, blockDepth, declEntity);
}

private uint ownerRecordForDepth(ref const SkimCollector collector, uint beforeIndex) {
	const records = fp.dynarray.slice(collector.syntax.records);
	if (beforeIndex == 0 || records.length == 0) return rootOwner;
	for (size_t i = beforeIndex; i > 0; --i) {
		if (records[i - 1].blockOpenByte != noBlock && records[i - 1].end == 0)
			return cast(uint) (i - 1);
	}
	return rootOwner;
}

private bool headerHasError(ref const SkimCollector collector, ecrs.registry.EntityId declEntity, ecrs.registry.EntityId blockEntity) {
	const store = &collector.syntax.tree.store;
	const tokens = parse.cst.documentTokensOf(*store, collector.syntax.tree.root);
	immutable declNode = parse.cst.syntaxNodeOf(*store, declEntity);
	immutable blockNode = parse.cst.syntaxNodeOf(*store, blockEntity);
	immutable declEnd = declNode.firstToken + declNode.tokenCount;
	immutable blockEnd = blockNode.firstToken + blockNode.tokenCount;
	foreach (i; declNode.firstToken .. declEnd) {
		if (i >= blockNode.firstToken && i < blockEnd) continue;
		if (tokens[i].kind == parse.cst.NodeKind.error || tokens[i].kind == parse.cst.NodeKind.missing)
			return true;
	}
	return false;
}

private bool collectLanguageBlock(ref SkimCollector collector, ecrs.registry.EntityId langEntity) @trusted {
	const store = &collector.syntax.tree.store;
	immutable node = parse.cst.syntaxNodeOf(*store, langEntity);
	if (collector.languageMode == LanguageMode.reject) {
		immutable owner = ownerRecordForDepth(collector, cast(uint) fp.dynarray.size(collector.syntax.records));
		return pushError(collector, cast(uint) node.startByte, doir.core.components.source.noOpening, owner,
			"I-Language: embedded language blocks require a registered frontend",
			"register a frontend for this language with `compiler.levels.bind_frontend` or `bind_peg_frontend`",
			"Foreign-language blocks are expanded by registered frontends under the full profile.", false);
	}
	immutable braces = findChildRule(*store, langEntity, collector.grammar.matchingBraces);
	if (braces == ecrs.registry.invalidEntity) return true;
	immutable bNode = parse.cst.syntaxNodeOf(*store, braces);
	immutable recIndex = cast(uint) fp.dynarray.size(collector.syntax.records);
	if (!fp.dynarray.pushBack(collector.syntax.records, ParsedRecord.init)) return false;
	auto rec = &collector.syntax.records[recIndex];
	rec.cstNode = langEntity;
	rec.spanStart = cast(uint) node.startByte;
	rec.spanEnd = cast(uint) (bNode.startByte + bNode.byteLength);
	rec.nameStart = noName;
	rec.terminatorByte = rec.spanEnd;
	rec.firstToken = node.firstToken;
	rec.tokenCount = node.tokenCount;
	rec.end = recIndex + 1;
	rec.isLanguageBlock = true;
	rec.hash = hashTokensRange(hashStart, *collector.syntax, collector.source, rec.firstToken, rec.firstToken + rec.tokenCount, uint.max);
	return true;
}

private uint findOwnerRecordForByte(ref const ParsedSyntax syntax, uint byteOffset) {
	const records = fp.dynarray.slice(syntax.records);
	uint owner = rootOwner;
	foreach (i, ref rec; records) {
		if (rec.blockOpenByte != noBlock && rec.blockOpenByte < byteOffset && byteOffset <= rec.blockCloseByte)
			owner = cast(uint) i;
	}
	return owner;
}

private uint findUnclosedOpening(ref const SkimCollector collector, uint errorByte, const(char)[] expected) {
	if (expected != ")" && expected != "}") return doir.core.components.source.noOpening;
	immutable openChar = expected[0] == ')' ? '(' : '{';
	immutable closeChar = expected[0];
	size_t depth = 0;
	for (size_t i = errorByte; i > 0; --i) {
		immutable character = collector.source[i - 1];
		if (character == closeChar) ++depth;
		else if (character == openChar) {
			if (depth == 0) return cast(uint) (i - 1);
			--depth;
		}
	}
	return doir.core.components.source.noOpening;
}

private bool precededByByte(const(char)[] source, uint at, char target) {
	size_t cursor = at <= source.length ? at : source.length;
	while (cursor > 0 && (source[cursor - 1] == ' ' || source[cursor - 1] == '\t' || source[cursor - 1] == '\n' || source[cursor - 1] == '\r'))
		--cursor;
	return cursor > 0 && source[cursor - 1] == target;
}

private bool hasUnclosedParenBefore(const(char)[] source, uint at) {
	size_t depth = 0;
	for (size_t i = at <= source.length ? at : source.length; i > 0; --i) {
		immutable character = source[i - 1];
		if (character == ')') ++depth;
		else if (character == '(') {
			if (depth == 0) return true;
			--depth;
		} else if (character == '\n' || character == ';') break;
	}
	return false;
}

private bool isAsciiIdentStart(char character) {
	return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') || character == '_' || cast(ubyte) character >= 0x80;
}

private RefinedError refineErrorText(ref const SkimCollector collector, uint at, const(char)[] rawMessage, const(char)[] expected) {
	RefinedError refined;
	refined.message = rawMessage.length > 0 ? rawMessage : "unexpected syntax";
	refined.note = "Check the declaration syntax (`name : Type = value`).";
	if (at < collector.source.length && collector.source[at] == '{') {
		refined.message = "syntax error, unexpected '{'";
		refined.hint = "insert `=` here";
		refined.note = "A block in braces is a value, and a declaration's value comes after `=`.";
		return refined;
	}
	if (at < collector.source.length && collector.source[at] == '=' && (expected == "Type" || fp.string.contains(rawMessage, "type") || precededByByte(collector.source, at, ':'))) {
		refined.message = "syntax error, unexpected '=' where the declared type should be";
		refined.hint = "insert a type or `_` here";
		refined.note = "Every declaration names its type between `:` and `=`. Write `_` there to have the compiler work the type out, as in `count : _ = 5`.";
		return refined;
	}
	if (at >= collector.source.length && expected != ")" && expected != "}" && precededByByte(collector.source, at, '=')) {
		refined.message = "syntax error, the file ends where the value after `=` should be";
		refined.hint = "write a value after `=`, or remove `=`";
		refined.note = "A declaration with `=` takes a constant, identifier, call, block, or function type as its value.";
		return refined;
	}
	if (expected == ":") {
		refined.message = "syntax error, expected `:` after declaration name";
		refined.hint = "insert `:` and a type here";
		return refined;
	}
	if (expected == ")") {
		refined.hint = "insert `)` here to close the `(` left open";
		return refined;
	}
	if (expected == "}") {
		refined.hint = "insert `}` here to close the `{` left open";
		return refined;
	}
	refined.hint = expected.length > 0 ? expected : "check the syntax at this position";
	return refined;
}

private doir.core.components.source.SyntaxFixes convertQuickFixes(ref const parse.cst.DiagnosticInfo info, uint errorAt) @trusted {
	doir.core.components.source.SyntaxFixes result;
	const rawFixes = fp.dynarray.slice(info.fixes);
	foreach (ref fix; rawFixes) {
		if (result.length >= result.items.length) break;
		const edits = fp.dynarray.slice(fix.edits);
		if (edits.length != 1) continue;
		const edit = &edits[0];
		if (edit.endByte < edit.startByte) continue;
		const repl = fp.string.slice(edit.replacement);
		string staticText = null;
		if (repl == "_") staticText = "_";
		else if (repl == " : _") staticText = " : _";
		else if (repl == ":") staticText = ":";
		else if (repl == "=") staticText = "=";
		else if (repl == ",") staticText = ",";
		else if (repl == ")") staticText = ")";
		else if (repl == "}") staticText = "}";
		else if (repl == ";") staticText = ";";
		else continue;
		result.items[result.length++] = doir.core.components.source.SyntaxFix(
			cast(int) edit.startByte - cast(int) errorAt,
			cast(int) edit.endByte - cast(int) errorAt,
			staticText,
			false, false,
			null,
		);
	}
	return result;
}

private void inferFallbackFixes(const(char)[] source, uint at, const(char)[] expected, ref doir.core.components.source.SyntaxFixes fixes) {
	if (fixes.length > 0) return;
	immutable needsSpace = at > 0 && at <= source.length && source[at - 1] != ' ' && source[at - 1] != '\t';
	if (at < source.length && source[at] == '{') {
		fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, "=", needsSpace, true, null);
		return;
	}
	if (at < source.length && source[at] == '=') {
		if (precededByByte(source, at, ':'))
			fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, "_", needsSpace, true, null);
		else
			fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, ": _", needsSpace, true, null);
		return;
	}
	if (at < source.length && source[at] == ':') {
		fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, "=", needsSpace, true, null);
		return;
	}
	if (at < source.length && source[at] == '-') {
		size_t gapEnd = at + 1;
		while (gapEnd < source.length && (source[gapEnd] == ' ' || source[gapEnd] == '\t')) ++gapEnd;
		if (gapEnd > at + 1 && gapEnd < source.length && source[gapEnd] == '>') {
			fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(1, cast(int) (gapEnd - at), "", false, false, "Remove space in `->`");
			return;
		}
	}
	if (at < source.length && isAsciiIdentStart(source[at]) && hasUnclosedParenBefore(source, at)) {
		size_t prevEnd = at;
		while (prevEnd > 0 && (source[prevEnd - 1] == ' ' || source[prevEnd - 1] == '\t')) --prevEnd;
		if (prevEnd > 0 && prevEnd < at && source[prevEnd - 1] != ',' && source[prevEnd - 1] != '(' && source[prevEnd - 1] != ':' && source[prevEnd - 1] != '=') {
			immutable rel = cast(int) prevEnd - cast(int) at;
			fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(rel, rel, ",", false, false, null);
			return;
		}
	}
	if (expected == ")")
		fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, ")", false, false, null);
	else if (expected == "}")
		fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 0, "}", false, false, null);
	else if (at < source.length && source[at] == ';')
		fixes.items[fixes.length++] = doir.core.components.source.SyntaxFix(0, 1, "", false, false, "Remove `;`");
}

private fp.string.String buildBlockEqualsNote(const(char)[] source, uint at) {
	if (at >= source.length || source[at] != '{') return fp.string.String.init;
	size_t lineStart = at;
	while (lineStart > 0 && source[lineStart - 1] != '\n' && source[lineStart - 1] != ';') --lineStart;
	const written = fp.string.trimEnd(fp.string.trimStart(source[lineStart .. at]));
	if (written.length == 0) return fp.string.String.init;
	return fp.string.joined("A block in braces is a value, and a declaration's value comes after `=`: write `", written, " = {`.").get(fp.string.String.init);
}

private bool collectParseDiagnostics(ref SkimCollector collector) @trusted {
	const store = &collector.syntax.tree.store;
	const diagEntities = parse.cst.diagnosticsOf(*store, collector.syntax.tree.root);
	bool hadEofError = false;
	foreach (entity; diagEntities) {
		const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(*store, entity);
		if (info is null) continue;
		immutable at = cast(uint) (info.startByte <= collector.source.length ? info.startByte : collector.source.length);
		if (at == collector.source.length && hadEofError) continue;
		if (at == collector.source.length) hadEofError = true;
		const rawMessage = fp.string.slice(info.message);
		const expected = fp.string.slice(info.expected);
		const refined = refineErrorText(collector, at, rawMessage, expected);
		immutable opening = findUnclosedOpening(collector, at, expected);
		immutable owner = findOwnerRecordForByte(*collector.syntax, at);
		auto fixes = convertQuickFixes(*info, at);
		inferFallbackFixes(collector.source, at, expected, fixes);
		auto customNote = buildBlockEqualsNote(collector.source, at);
		scope(exit) fp.string.free(customNote);
		const noteText = !customNote.isNull ? fp.string.slice(customNote) : refined.note;
		fp.string.String prefixedMessage;
		scope(exit) fp.string.free(prefixedMessage);
		const(char)[] messageText = refined.message;
		if (!fp.string.startsWith(messageText, "syntax error")) {
			auto joined = fp.string.joined("syntax error, ", messageText);
			if (joined.isNull) return false;
			prefixedMessage = joined.get;
			joined.nullify();
			messageText = fp.string.slice(prefixedMessage);
		}
		if (!pushError(collector, at, opening, owner, messageText, refined.hint, noteText, true, fixes)) return false;
	}
	return true;
}

private bool detectUnterminatedTail(ref const ParsedSyntax syntax, const(char)[] source) {
	if (fp.dynarray.size(syntax.errors) == 0) return false;
	const lastError = &syntax.errors[fp.dynarray.size(syntax.errors) - 1];
	if (lastError.at >= source.length) return true;
	const tail = source[lastError.at .. $];
	return fp.string.startsWith(tail, "/*") || fp.string.startsWith(tail, `"""`) || fp.string.startsWith(tail, `"`) || fp.string.startsWith(tail, "'");
}


// --- CST-to-Description lowering helpers -------------------------------------

private struct Describer {
	const(DoirGrammar)* grammar;
	const(ecrs.context.Context)* store;
	ecrs.registry.EntityId root;
	const(char)[] source;
	doir.core.strings.Strings* strings;
	doir.core.syntax.parser.Description* description;
	const(parse.cst.TokenEntry)[] tokens;
}

private bool pushSpan(ref Describer context, ecrs.registry.EntityId target, uint parentStart, uint start, uint end) {
	auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.span, target: target);
	write.from = start - parentStart;
	write.count = end - start;
	return fp.dynarray.pushBack(context.description.writes, write);
}

private uint trimmedNodeEnd(ref const Describer context, ref const parse.cst.SyntaxNode node) {
	immutable firstTok = node.firstToken;
	immutable endTok = node.firstToken + node.tokenCount;
	for (size_t i = endTok; i > firstTok; --i) {
		const token = &context.tokens[i - 1];
		if (token.kind != parse.cst.NodeKind.trivia && token.byteLength > 0)
			return token.startByte + token.byteLength;
	}
	return cast(uint) node.startByte;
}

private bool describeLanguageBlock(ref Describer context, ecrs.registry.EntityId langEntity) @trusted {
	immutable node = parse.cst.syntaxNodeOf(*context.store, langEntity);
	const raw = context.source[node.startByte .. node.startByte + node.byteLength];
	immutable firstQuote = fp.string.find(raw, `"`);
	if (firstQuote == fp.pointer.notFound) return false;
	size_t closeQuote = firstQuote + 1;
	while (closeQuote < raw.length && raw[closeQuote] != '"')
		closeQuote += raw[closeQuote] == '\\' ? 2 : 1;
	if (closeQuote >= raw.length) return false;

	fp.string.String decodedName;
	scope(exit) fp.string.free(decodedName);
	if (doir.core.syntax.literals.decodeString(raw[firstQuote + 1 .. closeQuote], &decodedName).refused) return false;
	immutable langId = doir.core.strings.intern(*context.strings, fp.string.slice(decodedName));
	if (langId == doir.core.strings.refused) return false;

	immutable braces = findChildRule(*context.store, langEntity, context.grammar.matchingBraces);
	if (braces == ecrs.registry.invalidEntity) return false;
	immutable bNode = parse.cst.syntaxNodeOf(*context.store, braces);
	const bRaw = context.source[bNode.startByte .. bNode.startByte + bNode.byteLength];
	immutable hasBraces = bRaw.length >= 2 && bRaw[0] == '{' && bRaw[$ - 1] == '}';
	const bodyInner = hasBraces ? bRaw[1 .. $ - 1] : bRaw;
	immutable bodyStart = cast(uint) bNode.startByte + (hasBraces ? 1u : 0u);
	immutable bodyId = doir.core.strings.intern(*context.strings, bodyInner);
	if (bodyId == doir.core.strings.refused) return false;

	auto write = doir.core.syntax.parser.Write(
		kind: doir.core.syntax.parser.Write.Kind.languageBlock,
		target: doir.core.syntax.parser.declarationRef,
		type: doir.core.syntax.parser.TypeRef(bodyId),
		name: langId,
	);
	write.from = bodyStart;
	write.count = cast(uint) bodyInner.length;
	return fp.dynarray.pushBack(context.description.writes, write);
}

private uint findDirectSeparatorToken(ref const Describer context, ecrs.registry.EntityId parent, char separator, uint afterToken = 0) {
	immutable node = parse.cst.syntaxNodeOf(*context.store, parent);
	immutable endTok = node.firstToken + node.tokenCount;
	const children = parse.cst.childrenOf(*context.store, parent);
	size_t childCursor = 0;
	for (uint i = afterToken > node.firstToken ? afterToken : node.firstToken; i < endTok; ++i) {
		while (childCursor < children.length) {
			immutable cNode = parse.cst.syntaxNodeOf(*context.store, children[childCursor]);
			if (cNode.firstToken + cNode.tokenCount > i) break;
			++childCursor;
		}
		if (childCursor < children.length) {
			immutable cNode = parse.cst.syntaxNodeOf(*context.store, children[childCursor]);
			if (i >= cNode.firstToken && i < cNode.firstToken + cNode.tokenCount) {
				i = cNode.firstToken + cNode.tokenCount - 1;
				continue;
			}
		}
		const token = &context.tokens[i];
		if (token.kind == parse.cst.NodeKind.token && token.ruleId == parse.grammar.invalidRule && token.byteLength == 1 && context.source[token.startByte] == separator)
			return i;
	}
	return uint.max;
}

private bool describeDeclAssignment(ref Describer context, ecrs.registry.EntityId declEntity, ref const ParsedRecord rec) @trusted {
	immutable entity = doir.core.syntax.parser.declarationRef;
	immutable declNode = parse.cst.syntaxNodeOf(*context.store, declEntity);
	immutable colonTok = findDirectSeparatorToken(context, declEntity, ':');
	if (colonTok == uint.max) return false;
	immutable eqTok = findDirectSeparatorToken(context, declEntity, '=', colonTok + 1);
	bool exported = false;
	foreach (i; declNode.firstToken .. colonTok)
		if (context.tokens[i].ruleId == context.grammar.exported) exported = true;

	immutable typeEndTok = eqTok == uint.max ? declNode.firstToken + declNode.tokenCount : eqTok;
	const declared = describeTypeRange(context, declEntity, colonTok + 1, typeEndTok, entity, rec.spanStart);
	if (!declared.ok) return false;

	if (eqTok == uint.max) {
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.valueless, target: entity, type: declared.typeRef)))
			return false;
	} else if (!describeAssignmentValueRange(context, declEntity, eqTok + 1, declNode.firstToken + declNode.tokenCount, entity, rec.spanStart, declared.typeRef, declared.identText)) {
		return false;
	}

	if (exported) {
		auto flagWrite = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.flags, target: entity);
		flagWrite.flags = doir.core.components.ast.Flags.Export;
		if (!fp.dynarray.pushBack(context.description.writes, flagWrite)) return false;
	}
	return attachSourceInfoAnnotation(context, declEntity);
}

private bool attachSourceInfoAnnotation(ref Describer context, ecrs.registry.EntityId declEntity) @trusted {
	immutable declNode = parse.cst.syntaxNodeOf(*context.store, declEntity);
	immutable blockEntity = findChildRule(*context.store, declEntity, context.grammar.blockRule);
	uint skipFirst = uint.max, skipEnd = 0;
	if (blockEntity != ecrs.registry.invalidEntity) {
		immutable bNode = parse.cst.syntaxNodeOf(*context.store, blockEntity);
		skipFirst = bNode.firstToken;
		skipEnd = bNode.firstToken + bNode.tokenCount;
	}
	immutable endTok = declNode.firstToken + declNode.tokenCount;
	foreach (i; declNode.firstToken .. endTok) {
		if (i >= skipFirst && i < skipEnd) continue;
		if (context.tokens[i].ruleId != context.grammar.sourceInfo) continue;
		const slice = context.source[context.tokens[i].startByte .. context.tokens[i].startByte + context.tokens[i].byteLength];
		const read = readSourceAnnotation(slice);
		immutable fileId = doir.core.strings.intern(*context.strings, read.file);
		if (fileId == doir.core.strings.refused) return false;
		context.description.annotation = diagnose.LineColumnRange(
			doir.core.strings.text(*context.strings, fileId),
			diagnose.LineColumn(cast(size_t) read.values[0], cast(size_t) read.values[2]),
			diagnose.LineColumn(cast(size_t) read.values[1], cast(size_t) read.values[3]),
		);
		context.description.annotated = true;
		break;
	}
	return true;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private DescribedType describeTypeRange(ref Describer context, ecrs.registry.EntityId parent, uint firstTok, uint endTok, ecrs.registry.EntityId owner, uint ownerStart, size_t depth = 0) @trusted {
	DescribedType output;
	if (depth > doir.core.limits.maxNesting + 2) return output;
	foreach (child; parse.cst.childrenOf(*context.store, parent)) {
		immutable cNode = parse.cst.syntaxNodeOf(*context.store, child);
		if (cNode.ruleId != context.grammar.functionType || cNode.firstToken < firstTok || cNode.firstToken >= endTok) continue;
		immutable partEntity = cast(ecrs.registry.EntityId) (doir.core.syntax.parser.firstPart + context.description.parts++);
		immutable typeWord = doir.core.strings.intern(*context.strings, "type");
		if (typeWord == doir.core.strings.refused) return output;
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.inPlaceFunctionType, target: partEntity, type: doir.core.syntax.parser.TypeRef(typeWord), other: owner)))
			return output;
		if (!describeFunctionTypeBody(context, child, partEntity, cast(uint) cNode.startByte, depth + 1)) return output;
		if (!pushSpan(context, partEntity, ownerStart, cast(uint) cNode.startByte, trimmedNodeEnd(context, cNode))) return output;
		output.typeRef = doir.core.syntax.parser.TypeRef(doir.core.strings.unnamed, partEntity);
		output.ok = true;
		return output;
	}
	foreach (i; firstTok .. endTok) {
		if (context.tokens[i].ruleId != context.grammar.identifier) continue;
		const raw = context.source[context.tokens[i].startByte .. context.tokens[i].startByte + context.tokens[i].byteLength];
		immutable nameId = doir.core.syntax.parser.internSpelling(raw, *context.strings);
		if (nameId == doir.core.strings.refused) return output;
		output.typeRef = doir.core.syntax.parser.TypeRef(nameId);
		output.identText = raw;
		output.ok = true;
		return output;
	}
	return output;
}

private const(char)[] sliceTokenInNode(ref const Describer context, ref const parse.cst.SyntaxNode node, parse.grammar.RuleId ruleId) {
	immutable endTok = node.firstToken + node.tokenCount;
	foreach (i; node.firstToken .. endTok)
		if (context.tokens[i].ruleId == ruleId)
			return context.source[context.tokens[i].startByte .. context.tokens[i].startByte + context.tokens[i].byteLength];
	return null;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private bool describeFunctionTypeBody(ref Describer context, ecrs.registry.EntityId ftEntity, ecrs.registry.EntityId targetFnType, uint ftStart, size_t depth) @trusted {
	foreach (child; parse.cst.childrenOf(*context.store, ftEntity)) {
		immutable cNode = parse.cst.syntaxNodeOf(*context.store, child);
		if (cNode.ruleId == context.grammar.parameter) {
			if (!describeParameter(context, child, targetFnType, ftStart, depth)) return false;
		} else if (cNode.ruleId == context.grammar.returnType) {
			const returned = describeTypeRange(context, child, cNode.firstToken, cNode.firstToken + cNode.tokenCount, targetFnType, ftStart, depth + 1);
			if (!returned.ok) return false;
			if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.returnType, target: targetFnType, type: returned.typeRef)))
				return false;
		}
	}
	return true;
}

private bool describeParameter(ref Describer context, ecrs.registry.EntityId paramEntity, ecrs.registry.EntityId fnTypeEntity, uint ftStart, size_t depth) @trusted {
	immutable pNode = parse.cst.syntaxNodeOf(*context.store, paramEntity);
	const rawName = sliceTokenInNode(context, pNode, context.grammar.identifier);
	if (rawName.length == 0) return false;
	immutable nameId = rawName == "_" ? doir.core.strings.unnamed : doir.core.syntax.parser.internSpelling(rawName, *context.strings);
	if (rawName != "_" && nameId == doir.core.strings.refused) return false;

	immutable colonTok = findDirectSeparatorToken(context, paramEntity, ':');
	if (colonTok == uint.max) return false;
	immutable partEntity = cast(ecrs.registry.EntityId) (doir.core.syntax.parser.firstPart + context.description.parts++);
	immutable endTok = pNode.firstToken + pNode.tokenCount;
	foreach (i; colonTok + 1 .. endTok) {
		if (context.tokens[i].ruleId != context.grammar.deducedMarker) continue;
		immutable dedName = doir.core.strings.intern(*context.strings, doir.core.components.ast.deducedTypeName);
		if (dedName == doir.core.strings.refused) return false;
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.parameter, target: partEntity, type: doir.core.syntax.parser.TypeRef(dedName), name: nameId, other: fnTypeEntity)))
			return false;
		return pushSpan(context, partEntity, ftStart, cast(uint) pNode.startByte, trimmedNodeEnd(context, pNode));
	}

	immutable defEntity = findChildRule(*context.store, paramEntity, context.grammar.defaultAssign);
	immutable typeEndTok = defEntity == ecrs.registry.invalidEntity ? endTok : parse.cst.syntaxNodeOf(*context.store, defEntity).firstToken;
	const pType = describeTypeRange(context, paramEntity, colonTok + 1, typeEndTok, partEntity, cast(uint) pNode.startByte, depth + 1);
	if (!pType.ok) return false;
	if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.parameter, target: partEntity, type: pType.typeRef, name: nameId, other: fnTypeEntity)))
		return false;

	if (defEntity != ecrs.registry.invalidEntity && !describeParameterDefault(context, defEntity, partEntity)) return false;
	return pushSpan(context, partEntity, ftStart, cast(uint) pNode.startByte, trimmedNodeEnd(context, pNode));
}

private bool describeParameterDefault(ref Describer context, ecrs.registry.EntityId defEntity, ecrs.registry.EntityId partEntity) @trusted {
	immutable dNode = parse.cst.syntaxNodeOf(*context.store, defEntity);
	immutable endTok = dNode.firstToken + dNode.tokenCount;
	foreach (i; dNode.firstToken .. endTok) {
		const token = &context.tokens[i];
		const slice = context.source[token.startByte .. token.startByte + token.byteLength];
		if (token.ruleId == context.grammar.identifier) {
			immutable refId = doir.core.syntax.parser.internSpelling(slice, *context.strings);
			if (refId == doir.core.strings.refused) return false;
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.defaultName, target: partEntity, name: refId));
		}
		if (isConstantTokenRule(*context.grammar, token.ruleId)) {
			immutable decoded = decodeConstantToken(context, token.ruleId, slice);
			if (!decoded.ok) return false;
			auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.defaultValue, target: partEntity);
			write.value = decoded.value;
			return fp.dynarray.pushBack(context.description.writes, write);
		}
	}
	return false;
}

private struct SourceAnnotationText {
	const(char)[] file;
	ulong[4] values;
	bool overflow;
}

private size_t scanAnnotationIntegerEnd(const(char)[] text, size_t start) {
	if (start >= text.length) return start;
	size_t index = start;
	if (text[index] == '0' && index + 1 < text.length && (text[index + 1] == 'x' || text[index + 1] == 'X')) {
		index += 2;
		while (index < text.length && ((text[index] >= '0' && text[index] <= '9') || (text[index] >= 'a' && text[index] <= 'f') || (text[index] >= 'A' && text[index] <= 'F')))
			++index;
		return index;
	}
	if (text[index] == '0' && index + 1 < text.length && (text[index + 1] == 'b' || text[index + 1] == 'B')) {
		index += 2;
		while (index < text.length && (text[index] == '0' || text[index] == '1')) ++index;
		return index;
	}
	while (index < text.length && text[index] >= '0' && text[index] <= '9') ++index;
	return index;
}

private SourceAnnotationText readSourceAnnotation(const(char)[] inputText) {
	SourceAnnotationText read;
	size_t index = 0;
	immutable quotedFile = inputText.length >= 2 && inputText[1] == '"';
	immutable quote = quotedFile ? fp.string.find(inputText, `"`, 2) : fp.pointer.notFound;
	if (quote != fp.pointer.notFound && quote + 1 < inputText.length && inputText[quote + 1] == ':') {
		read.file = inputText[2 .. quote];
		index = quote + 2;
	} else {
		immutable colon = fp.string.find(inputText, ":", 1);
		if (colon == fp.pointer.notFound) return read;
		read.file = inputText[1 .. colon];
		index = colon + 1;
	}
	foreach (part; 0 .. 2) {
		immutable firstEnd = scanAnnotationIntegerEnd(inputText, index);
		immutable firstParsed = doir.core.syntax.literals.integerValue(inputText[index .. firstEnd]);
		read.values[part * 2] = firstParsed.value;
		read.overflow |= firstParsed.overflow;
		index = firstEnd;
		read.values[part * 2 + 1] = read.values[part * 2];
		if (index < inputText.length && inputText[index] == '-') {
			immutable secondEnd = scanAnnotationIntegerEnd(inputText, index + 1);
			if (secondEnd > index + 1) {
				immutable secondParsed = doir.core.syntax.literals.integerValue(inputText[index + 1 .. secondEnd]);
				read.values[part * 2 + 1] = secondParsed.value;
				read.overflow |= secondParsed.overflow;
				index = secondEnd;
			}
		}
		if (index < inputText.length) ++index;
	}
	return read;
}

private bool isConstantTokenRule(ref const DoirGrammar grammar, parse.grammar.RuleId ruleId) {
	return ruleId == grammar.numberConstant || ruleId == grammar.stringLiteral || ruleId == grammar.rawString || ruleId == grammar.charLiteral;
}

private bool isFloatSpelling(const(char)[] spelled) {
	if (spelled.length >= 2 && spelled[0] == '-') spelled = spelled[1 .. $];
	if (spelled.length >= 2 && spelled[0] == '0' && (spelled[1] == 'x' || spelled[1] == 'X')) {
		foreach (character; spelled[2 .. $])
			if (character == '.' || character == 'p' || character == 'P') return true;
		return false;
	}
	foreach (character; spelled)
		if (character == '.' || character == 'e' || character == 'E') return true;
	return false;
}

private DecodedConstant decodeConstantToken(ref Describer context, parse.grammar.RuleId ruleId, const(char)[] spelled) @trusted {
	DecodedConstant output;
	if (ruleId == context.grammar.numberConstant) {
		if (isFloatSpelling(spelled)) {
			immutable parsed = fp.string.numbers.parseFloat(spelled);
			if (parsed.isNull) return output;
			immutable rawId = doir.core.strings.intern(*context.strings, spelled);
			if (rawId == doir.core.strings.refused) return output;
			output.value = doir.core.components.ast.floatConstant(parsed.get.value, rawId);
			output.ok = true;
			return output;
		}
		immutable neg = spelled.length > 0 && spelled[0] == '-';
		immutable parsedInt = doir.core.syntax.literals.integerValue(spelled);
		if (!parsedInt.overflow) {
			immutable isNeg = neg && parsedInt.value != 0;
			output.value = isNeg ? doir.core.components.ast.negativeIntegerConstant(parsedInt.value) : doir.core.components.ast.integerConstant(parsedInt.value);
			output.ok = true;
			return output;
		}
		doir.core.wide_numbers.U128 wideMag;
		bool wideNeg;
		bool wideOverflow;
		wideNeg = false;
		wideOverflow = false;
		doir.core.wide_numbers.parseInteger128(spelled, wideMag, wideNeg, wideOverflow);
		if (wideOverflow) {
			output.value = doir.core.components.ast.integerConstant(0);
			output.ok = true;
			return output;
		}
		immutable encoded = doir.core.wide_numbers.u128ToBytes(wideNeg ? doir.core.wide_numbers.negU128(wideMag) : wideMag);
		immutable wideId = doir.core.strings.intern(*context.strings, cast(const(char)[]) encoded[]);
		if (wideId == doir.core.strings.refused) return output;
		output.value = wideNeg ? doir.core.components.ast.wideNegativeIntegerConstant(wideId) : doir.core.components.ast.wideIntegerConstant(wideId);
		output.ok = true;
		return output;
	}
	if (ruleId == context.grammar.rawString) {
		immutable id = doir.core.strings.intern(*context.strings, doir.core.syntax.literals.rawContent(spelled));
		if (id == doir.core.strings.refused) return output;
		output.value = doir.core.components.ast.bytesConstant(id);
		output.ok = true;
		return output;
	}
	if (ruleId == context.grammar.stringLiteral && spelled.length >= 2) {
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (doir.core.syntax.literals.decodeString(spelled[1 .. $ - 1], &decoded).refused) return output;
		immutable id = doir.core.strings.intern(*context.strings, fp.string.slice(decoded));
		if (id == doir.core.strings.refused) return output;
		output.value = doir.core.components.ast.bytesConstant(id);
		output.ok = true;
		return output;
	}
	if (ruleId == context.grammar.charLiteral && spelled.length >= 2) {
		size_t pos = 1;
		immutable decoded = doir.core.syntax.literals.stringChar(spelled, pos);
		output.value = doir.core.components.ast.integerConstant(decoded.value);
		output.ok = true;
		return output;
	}
	return output;
}

private bool describeAssignmentValueRange(ref Describer context, ecrs.registry.EntityId declEntity, uint firstTok, uint endTok, ecrs.registry.EntityId entity, uint declStart, doir.core.syntax.parser.TypeRef declaredType, const(char)[] declaredTypeText) @trusted {
	foreach (child; parse.cst.childrenOf(*context.store, declEntity)) {
		immutable cNode = parse.cst.syntaxNodeOf(*context.store, child);
		if (cNode.firstToken < firstTok || cNode.firstToken >= endTok) continue;
		if (cNode.ruleId == context.grammar.blockRule) {
			if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "namespace")
				return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.namespace, target: entity));
			if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "type")
				return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.aggregate, target: entity, type: declaredType));
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.block, target: entity, type: declaredType));
		}
		if (cNode.ruleId == context.grammar.functionType) {
			if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.functionType, target: entity, type: declaredType)))
				return false;
			return describeFunctionTypeBody(context, child, entity, declStart, 1);
		}
		if (cNode.ruleId == context.grammar.callArgs)
			return describeCallRange(context, firstTok, cNode.firstToken, child, entity, declaredType);
	}
	foreach (i; firstTok .. endTok) {
		const token = &context.tokens[i];
		if (token.ruleId == context.grammar.identifier) {
			const targetText = context.source[token.startByte .. token.startByte + token.byteLength];
			immutable targetId = doir.core.syntax.parser.internSpelling(targetText, *context.strings);
			if (targetId == doir.core.strings.refused) return false;
			if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "alias")
				return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.alias_, target: entity, name: targetId));
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.reference, target: entity, type: declaredType, name: targetId));
		}
		if (isConstantTokenRule(*context.grammar, token.ruleId)) {
			immutable decoded = decodeConstantToken(context, token.ruleId, context.source[token.startByte .. token.startByte + token.byteLength]);
			if (!decoded.ok) return false;
			auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.constant, target: entity, type: declaredType);
			write.value = decoded.value;
			return fp.dynarray.pushBack(context.description.writes, write);
		}
	}
	return false;
}

private bool describeCallRange(ref Describer context, uint firstTok, uint argsFirstTok, ecrs.registry.EntityId argsEntity, ecrs.registry.EntityId entity, doir.core.syntax.parser.TypeRef declaredType) @trusted {
	uint callFlags = 0;
	const(char)[] calleeText = null;
	foreach (i; firstTok .. argsFirstTok) {
		const token = &context.tokens[i];
		const slice = context.source[token.startByte .. token.startByte + token.byteLength];
		if (token.ruleId == context.grammar.callModifier) {
			if (slice == "flatten") callFlags = doir.core.components.ast.Flags.Flatten;
			else if (slice == "inline") callFlags = doir.core.components.ast.Flags.Inline;
			else if (slice == "tail") callFlags = doir.core.components.ast.Flags.Tail;
		} else if (token.ruleId == context.grammar.identifier && calleeText.length == 0) {
			calleeText = slice;
		}
	}
	immutable calleeId = doir.core.syntax.parser.internSpelling(calleeText, *context.strings);
	if (calleeId == doir.core.strings.refused) return false;

	immutable fromArg = cast(uint) fp.dynarray.size(context.description.arguments);
	immutable aNode = parse.cst.syntaxNodeOf(*context.store, argsEntity);
	immutable endTok = aNode.firstToken + aNode.tokenCount;
	foreach (i; aNode.firstToken .. endTok) {
		if (context.tokens[i].ruleId != context.grammar.identifier) continue;
		immutable argId = doir.core.syntax.parser.internSpelling(context.source[context.tokens[i].startByte .. context.tokens[i].startByte + context.tokens[i].byteLength], *context.strings);
		if (argId == doir.core.strings.refused || !fp.dynarray.pushBack(context.description.arguments, argId)) return false;
	}
	auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.call, target: entity, type: declaredType, name: calleeId);
	write.from = fromArg;
	write.count = cast(uint) (fp.dynarray.size(context.description.arguments) - fromArg);
	if (!fp.dynarray.pushBack(context.description.writes, write)) return false;
	if (callFlags != 0) {
		auto flagWrite = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.flags, target: entity);
		flagWrite.flags = callFlags;
		if (!fp.dynarray.pushBack(context.description.writes, flagWrite)) return false;
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// libparse DOIR grammar compiles, uses fast trivia, parses valid programs with exact AST parity, and recovers cleanly from syntax errors.
	const grammar = doirGrammar();
	assert(grammar !is null, "DOIR libparse grammar compiles");
	assert(grammar.ready, "DOIR libparse grammar is ready");
	assert(grammar.compiled.rules[grammar.blank].fastTriviaIndex != parse.grammar.noTarget, "`_` uses OpCode.skipTriviaFast");
	assert(grammar.compiled.rules[grammar.wsc].fastTriviaIndex != parse.grammar.noTarget, "`wsc` uses OpCode.skipTriviaFast");

	static immutable sample =
		"export pi : f64 = 3.14 <\"m.doir\":1:1-18>\n" ~
		"f : (T: deduced type, a: T = 0, cb: (x: T) -> T) -> T = {\n" ~
		"\tr : _ = inline id(a)\n" ~
		"\t_ : _ = tail std.return(r)\n" ~
		"}\n" ~
		"raw : bytes = \"\"\"\"hello \"\"\" world\"\"\"\"\n";
	ParsedSyntax syntax;
	scope(exit) free(syntax);
	assert(skim(sample, syntax), "sample skims cleanly");
	assert(fp.dynarray.size(syntax.errors) == 0, "sample has zero syntax errors");
	assert(fp.dynarray.size(syntax.records) == 5, "sample has 5 preorder records");
	assert(syntax.records[1].end == 4, "f encloses its 2 body declarations");
	assert(syntax.records[1].blockOpenByte != noBlock, "f records blockOpenByte");

	// Error recovery isolates broken declarations per block.
	static immutable broken = "a : namespace = {\n\tx : = 1\n}\nb : namespace = {\n\ty : = 2\n}\nz : = 3\n";
	ParsedSyntax badSyntax;
	scope(exit) free(badSyntax);
	assert(skim(broken, badSyntax), "broken input skims with recovery");
	assert(fp.dynarray.size(badSyntax.records) == 2, "valid enclosing namespaces a and b survive recovery");
	assert(fp.dynarray.size(badSyntax.errors) == 3, "three isolated errors recovered");
	assert(badSyntax.errors[0].ownerRecord == 0, "first error owned by a");
	assert(badSyntax.errors[1].ownerRecord == 1, "second error owned by b");
	assert(badSyntax.errors[2].ownerRecord == rootOwner, "third error owned by root");
}
