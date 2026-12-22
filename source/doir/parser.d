/// Full `DOIR` (`P-Full`) `.doir` parser built directly on `libparse` (`parse.grammar`, `parse.vm`, `parse.cst`, `parse.fixit`, `parse.editor`).
/// Constructs the canonical DOIR grammar directly via `parse.grammar` (using `doir.core.syntax.tables`) once into a shared immutable `CompiledGrammar` + `FixitTable`, parses `.doir` sources into lossless ECRS CSTs, computes trivia-insensitive `SyntaxHash`es, and lowers CST nodes into `doir.core.syntax.parser.Description` writes replayed through `doir.core.builders`.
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

static import bc.platform;
static import bc.spinlock;
static import core.atomic;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.limits;
static import doir.core.strings;
static import doir.core.syntax.literals;
static import doir.core.syntax.parser;
static import doir.core.syntax.tables;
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
static import parse.vm;
static import std.typecons;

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
	parse.grammar.RuleId internalVis = parse.grammar.invalidRule; /// `internal_vis` rule id.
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
	parse.grammar.RuleId path = parse.grammar.invalidRule; /// `Path` rule id.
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
	const(parse.cst.TokenEntry)[] tokens; /// Non-owning cached slice of `tree`'s `DocumentTokens` (valid until `free`).
	fp.dynarray.DynamicArray!ParsedRecord records; /// Preorder declarations and recorded language blocks; owned.
	fp.dynarray.DynamicArray!ParsedError errors; /// Syntax, literal, nesting, and language errors; owned.
	bool hasUnterminated = false; /// True when the slice ended inside an unterminated comment, string, or raw string.
}


// --- cached compiled DOIR grammar --------------------------------------------

private __gshared bc.spinlock.SpinLock grammarLock;
private __gshared DoirGrammar cachedGrammar;
private __gshared bool cachedGrammarReady = false;
private __gshared bc.spinlock.SpinLock fixitsLock;
private __gshared parse.fixit.FixitTable cachedFixits;
private __gshared bool cachedFixitsReady = false;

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
	if (core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(bc.platform.asShared(cachedGrammarReady)))
		return &cachedGrammar;

	bc.spinlock.lockForWriting(grammarLock);
	scope(exit) bc.spinlock.unlockForWriting(grammarLock);
	if (cachedGrammar.ready) return &cachedGrammar;

	if (!buildDoirGrammar(cachedGrammar)) return null;
	core.atomic.atomicStore!(core.atomic.MemoryOrder.rel)(bc.platform.asShared(cachedGrammarReady), true);
	return &cachedGrammar;
}

private const(parse.fixit.FixitTable)* doirFixits() @trusted {
	if (core.atomic.atomicLoad!(core.atomic.MemoryOrder.acq)(bc.platform.asShared(cachedFixitsReady)))
		return cachedFixits.ok ? &cachedFixits : null;
	if (doirGrammar() is null) return null;

	bc.spinlock.lockForWriting(fixitsLock);
	scope(exit) bc.spinlock.unlockForWriting(fixitsLock);
	if (cachedFixitsReady)
		return cachedFixits.ok ? &cachedFixits : null;

	parse.grammar.FixitSet set;
	scope(exit) parse.grammar.free(set);
	if (!addDoirFixitExamples(set)) return null;
	// Tier-1 fingerprint compilation only reads `cachedGrammar.compiled` and never mutates its bytecode.
	cachedFixits = parse.fixit.compileFixits(cachedGrammar.compiled, set);
	if (!cachedFixits.ok) {
		parse.fixit.free(cachedFixits);
		return null;
	}
	core.atomic.atomicStore!(core.atomic.MemoryOrder.rel)(bc.platform.asShared(cachedFixitsReady), true);
	return &cachedFixits;
}

private bool lazyMatchDoirFingerprint(void* userData, const(char)[] source, ref const parse.vm.FailureContext context, ref parse.cst.DiagnosticInfo diagnostic) @trusted {
	cast(void) userData;
	const table = doirFixits();
	if (table is null) return false;
	auto advisor = parse.fixit.advisorFor(*table);
	return advisor.matchFingerprint !is null && advisor.matchFingerprint(advisor.userData, source, context, diagnostic);
}

// wrapper: public pre-warming entry point for allocation-limited callers
/// Pre-compiles the shared `DoirGrammar` and fix-it table before allocation-limited regions so subsequent parses perform zero grammar compilation.
///
/// Returns: True when the grammar and fix-its are ready.
///
/// Examples:
/// ---
/// assert(warmDoirGrammar());
/// ---
bool warmDoirGrammar() {
	return doirGrammar() !is null && doirFixits() !is null;
}

private struct DoirRules {
	parse.grammar.RuleId program = parse.grammar.invalidRule;
	parse.grammar.RuleId assignment = parse.grammar.invalidRule;
	parse.grammar.RuleId declAssignment = parse.grammar.invalidRule;
	parse.grammar.RuleId changeLanguage = parse.grammar.invalidRule;
	parse.grammar.RuleId exported = parse.grammar.invalidRule;
	parse.grammar.RuleId internalVis = parse.grammar.invalidRule;
	parse.grammar.RuleId matchingBraces = parse.grammar.invalidRule;
	parse.grammar.RuleId enforestedContent = parse.grammar.invalidRule;
	parse.grammar.RuleId assignmentValue = parse.grammar.invalidRule;
	parse.grammar.RuleId modifiedCall = parse.grammar.invalidRule;
	parse.grammar.RuleId identOrCall = parse.grammar.invalidRule;
	parse.grammar.RuleId callArgs = parse.grammar.invalidRule;
	parse.grammar.RuleId callModifier = parse.grammar.invalidRule;
	parse.grammar.RuleId deducibleType = parse.grammar.invalidRule;
	parse.grammar.RuleId deducedMarker = parse.grammar.invalidRule;
	parse.grammar.RuleId defaultAssign = parse.grammar.invalidRule;
	parse.grammar.RuleId parameter = parse.grammar.invalidRule;
	parse.grammar.RuleId functionType = parse.grammar.invalidRule;
	parse.grammar.RuleId returnType = parse.grammar.invalidRule;
	parse.grammar.RuleId typeRule = parse.grammar.invalidRule;
	parse.grammar.RuleId blockRule = parse.grammar.invalidRule;
	parse.grammar.RuleId blockOpen = parse.grammar.invalidRule;
	parse.grammar.RuleId blockClose = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverComment = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverBrace = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverAtom = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverStmt = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverTopStmt = parse.grammar.invalidRule;
	parse.grammar.RuleId recoverBlockStmt = parse.grammar.invalidRule;
	parse.grammar.RuleId badTopStmt = parse.grammar.invalidRule;
	parse.grammar.RuleId badBlockStmt = parse.grammar.invalidRule;
	parse.grammar.RuleId terminator = parse.grammar.invalidRule;
	parse.grammar.RuleId unicodeIdentStart = parse.grammar.invalidRule;
	parse.grammar.RuleId unicodeIdentCont = parse.grammar.invalidRule;
	parse.grammar.RuleId identSegment = parse.grammar.invalidRule;
	parse.grammar.RuleId identifier = parse.grammar.invalidRule;
	parse.grammar.RuleId path = parse.grammar.invalidRule;
	parse.grammar.RuleId keywords = parse.grammar.invalidRule;
	parse.grammar.RuleId sourceInfo = parse.grammar.invalidRule;
	parse.grammar.RuleId decDigits = parse.grammar.invalidRule;
	parse.grammar.RuleId hexDigits = parse.grammar.invalidRule;
	parse.grammar.RuleId octDigits = parse.grammar.invalidRule;
	parse.grammar.RuleId binDigits = parse.grammar.invalidRule;
	parse.grammar.RuleId integerConstant = parse.grammar.invalidRule;
	parse.grammar.RuleId constant = parse.grammar.invalidRule;
	parse.grammar.RuleId numberConstant = parse.grammar.invalidRule;
	parse.grammar.RuleId hexNumber = parse.grammar.invalidRule;
	parse.grammar.RuleId binNumber = parse.grammar.invalidRule;
	parse.grammar.RuleId octNumber = parse.grammar.invalidRule;
	parse.grammar.RuleId dotFloat = parse.grammar.invalidRule;
	parse.grammar.RuleId decNumber = parse.grammar.invalidRule;
	parse.grammar.RuleId rawString = parse.grammar.invalidRule;
	parse.grammar.RuleId stringLiteral = parse.grammar.invalidRule;
	parse.grammar.RuleId charLiteral = parse.grammar.invalidRule;
	parse.grammar.RuleId hexDigit = parse.grammar.invalidRule;
	parse.grammar.RuleId hexExponent = parse.grammar.invalidRule;
	parse.grammar.RuleId decExponent = parse.grammar.invalidRule;
	parse.grammar.RuleId stringChar = parse.grammar.invalidRule;
	parse.grammar.RuleId blank = parse.grammar.invalidRule;
	parse.grammar.RuleId wsc = parse.grammar.invalidRule;
	parse.grammar.RuleId longComment = parse.grammar.invalidRule;
	parse.grammar.RuleId lineComment = parse.grammar.invalidRule;
	parse.grammar.LabelId stmtErr = parse.grammar.invalidLabel;
	parse.grammar.LabelId blockErr = parse.grammar.invalidLabel;
}

private parse.grammar.RuleId declareRule(ref parse.grammar.Grammar grammar, const(char)[] name, parse.grammar.RuleRole role = parse.grammar.RuleRole.syntax, parse.grammar.SemanticKind semantic = parse.grammar.SemanticKind.none, parse.grammar.DelimiterKind delimiter = parse.grammar.DelimiterKind.none, parse.grammar.TopLevelPolicy topLevel = parse.grammar.TopLevelPolicy.normal) {
	immutable ruleId = parse.grammar.addRule(grammar, name);
	if (ruleId == parse.grammar.invalidRule) return parse.grammar.invalidRule;
	if (role != parse.grammar.RuleRole.syntax) parse.grammar.setRuleRole(grammar, ruleId, role);
	if (semantic != parse.grammar.SemanticKind.none) parse.grammar.setRuleSemantic(grammar, ruleId, semantic);
	if (delimiter != parse.grammar.DelimiterKind.none) parse.grammar.setRuleDelimiter(grammar, ruleId, delimiter);
	if (topLevel != parse.grammar.TopLevelPolicy.normal) parse.grammar.setRuleTopLevel(grammar, ruleId, topLevel);
	return ruleId;
}

private parse.grammar.ExprId buildSeq(ref parse.grammar.Grammar grammar, scope const(parse.grammar.ExprId)[] items...) {
	foreach (item; items)
		if (item == parse.grammar.invalidExpr) return parse.grammar.invalidExpr;
	return parse.grammar.exprSequence(grammar, items);
}

private parse.grammar.ExprId buildAlt(ref parse.grammar.Grammar grammar, scope const(parse.grammar.ExprId)[] items...) {
	foreach (item; items)
		if (item == parse.grammar.invalidExpr) return parse.grammar.invalidExpr;
	return parse.grammar.exprChoice(grammar, items);
}

private parse.grammar.ExprId buildStar(ref parse.grammar.Grammar grammar, parse.grammar.ExprId item) {
	return item == parse.grammar.invalidExpr ? parse.grammar.invalidExpr : parse.grammar.exprZeroOrMore(grammar, item);
}

private parse.grammar.ExprId buildPlus(ref parse.grammar.Grammar grammar, parse.grammar.ExprId item) {
	return item == parse.grammar.invalidExpr ? parse.grammar.invalidExpr : parse.grammar.exprOneOrMore(grammar, item);
}

private parse.grammar.ExprId buildOpt(ref parse.grammar.Grammar grammar, parse.grammar.ExprId item) {
	return item == parse.grammar.invalidExpr ? parse.grammar.invalidExpr : parse.grammar.exprOptional(grammar, item);
}

private parse.grammar.ExprId buildNot(ref parse.grammar.Grammar grammar, parse.grammar.ExprId item) {
	return item == parse.grammar.invalidExpr ? parse.grammar.invalidExpr : parse.grammar.exprNot(grammar, item);
}

private parse.grammar.ExprId buildAnd(ref parse.grammar.Grammar grammar, parse.grammar.ExprId item) {
	return item == parse.grammar.invalidExpr ? parse.grammar.invalidExpr : parse.grammar.exprAnd(grammar, item);
}

private parse.grammar.ExprId buildRecover(ref parse.grammar.Grammar grammar, parse.grammar.ExprId bodyExpr, parse.grammar.LabelId label, parse.grammar.ExprId recoveryExpr) {
	if (bodyExpr == parse.grammar.invalidExpr || recoveryExpr == parse.grammar.invalidExpr) return parse.grammar.invalidExpr;
	return parse.grammar.exprRecover(grammar, bodyExpr, label, recoveryExpr);
}

private bool bindRule(ref parse.grammar.Grammar grammar, parse.grammar.RuleId ruleId, parse.grammar.ExprId bodyExpr) {
	if (ruleId == parse.grammar.invalidRule || bodyExpr == parse.grammar.invalidExpr) return false;
	parse.grammar.setRuleBody(grammar, ruleId, bodyExpr);
	return true;
}

private bool declareDoirRules(ref parse.grammar.Grammar grammar, ref DoirRules rules) {
	alias Role = parse.grammar.RuleRole;
	alias Sema = parse.grammar.SemanticKind;
	alias Delim = parse.grammar.DelimiterKind;
	alias Top = parse.grammar.TopLevelPolicy;

	rules.stmtErr = parse.grammar.internLabel(grammar, "stmt_err");
	rules.blockErr = parse.grammar.internLabel(grammar, "block_err");
	if (rules.stmtErr == parse.grammar.invalidLabel || rules.blockErr == parse.grammar.invalidLabel)
		return false;

	rules.program = declareRule(grammar, "program");
	rules.assignment = declareRule(grammar, "assignment", Role.inlined);
	rules.declAssignment = declareRule(grammar, "decl_assignment", Role.symbol, Sema.none, Delim.none, Top.topLevelItem);
	rules.changeLanguage = declareRule(grammar, "change_language", Role.symbol, Sema.none, Delim.none, Top.topLevelItem);
	rules.exported = declareRule(grammar, "exported", Role.token, Sema.keyword);
	rules.internalVis = declareRule(grammar, "internal_vis", Role.token, Sema.keyword);
	rules.matchingBraces = declareRule(grammar, "matching_braces", Role.syntax, Sema.none, Delim.braces);
	rules.enforestedContent = declareRule(grammar, "enforested_content", Role.inlined);
	rules.assignmentValue = declareRule(grammar, "assignment_value", Role.inlined);
	rules.modifiedCall = declareRule(grammar, "modified_call", Role.inlined);
	rules.identOrCall = declareRule(grammar, "ident_or_call", Role.inlined);
	rules.callArgs = declareRule(grammar, "call_args", Role.inlined);
	rules.callModifier = declareRule(grammar, "call_modifier", Role.token, Sema.keyword);
	rules.deducibleType = declareRule(grammar, "deducible_type", Role.inlined);
	rules.deducedMarker = declareRule(grammar, "deduced_marker", Role.token, Sema.keyword);
	rules.defaultAssign = declareRule(grammar, "default_assign", Role.inlined);
	rules.parameter = declareRule(grammar, "parameter", Role.inlined);
	rules.functionType = declareRule(grammar, "FunctionType", Role.inlined);
	rules.returnType = declareRule(grammar, "return_type", Role.inlined);
	rules.typeRule = declareRule(grammar, "Type", Role.inlined);
	rules.blockRule = declareRule(grammar, "Block", Role.syntax, Sema.none, Delim.braces);
	rules.blockOpen = declareRule(grammar, "block_open", Role.token);
	rules.blockClose = declareRule(grammar, "block_close", Role.token);
	rules.recoverComment = declareRule(grammar, "recover_comment");
	rules.recoverBrace = declareRule(grammar, "recover_brace");
	rules.recoverAtom = declareRule(grammar, "recover_atom", Role.inlined);
	rules.recoverStmt = declareRule(grammar, "recover_stmt", Role.inlined);
	rules.recoverTopStmt = declareRule(grammar, "recover_top_stmt", Role.inlined);
	rules.recoverBlockStmt = declareRule(grammar, "recover_block_stmt", Role.inlined);
	rules.badTopStmt = declareRule(grammar, "bad_top_stmt");
	rules.badBlockStmt = declareRule(grammar, "bad_block_stmt");
	return declareLexicalDoirRules(grammar, rules);
}

private bool declareLexicalDoirRules(ref parse.grammar.Grammar grammar, ref DoirRules rules) {
	alias Role = parse.grammar.RuleRole;
	alias Sema = parse.grammar.SemanticKind;
	rules.terminator = declareRule(grammar, "Terminator", Role.token);
	rules.unicodeIdentStart = declareRule(grammar, "UnicodeIdentifierStart", Role.inlined);
	rules.unicodeIdentCont = declareRule(grammar, "UnicodeIdentifierContinue", Role.inlined);
	rules.identSegment = declareRule(grammar, "IdentSegment", Role.inlined);
	rules.identifier = declareRule(grammar, "Identifier", Role.token, Sema.identifier);
	rules.path = declareRule(grammar, "Path", Role.token, Sema.identifier);
	rules.keywords = declareRule(grammar, "Keywords", Role.inlined);
	rules.sourceInfo = declareRule(grammar, "SourceInfo", Role.token, Sema.punctuation);
	rules.decDigits = declareRule(grammar, "DecDigits", Role.inlined);
	rules.hexDigits = declareRule(grammar, "HexDigits", Role.inlined);
	rules.octDigits = declareRule(grammar, "OctDigits", Role.inlined);
	rules.binDigits = declareRule(grammar, "BinDigits", Role.inlined);
	rules.integerConstant = declareRule(grammar, "IntegerConstant", Role.inlined);
	rules.constant = declareRule(grammar, "Constant", Role.inlined);
	rules.numberConstant = declareRule(grammar, "NumberConstant", Role.token, Sema.number);
	rules.hexNumber = declareRule(grammar, "HexNumber", Role.inlined);
	rules.binNumber = declareRule(grammar, "BinNumber", Role.inlined);
	rules.octNumber = declareRule(grammar, "OctNumber", Role.inlined);
	rules.dotFloat = declareRule(grammar, "DotFloat", Role.inlined);
	rules.decNumber = declareRule(grammar, "DecNumber", Role.inlined);
	rules.rawString = declareRule(grammar, "RawString", Role.token, Sema.string_);
	rules.stringLiteral = declareRule(grammar, "StringLiteral", Role.token, Sema.string_);
	rules.charLiteral = declareRule(grammar, "CharLiteral", Role.token, Sema.string_);
	rules.hexDigit = declareRule(grammar, "HexDigit", Role.inlined);
	rules.hexExponent = declareRule(grammar, "HexExponent", Role.inlined);
	rules.decExponent = declareRule(grammar, "DecExponent", Role.inlined);
	rules.stringChar = declareRule(grammar, "StringChar", Role.inlined);
	rules.blank = declareRule(grammar, "_", Role.trivia);
	rules.wsc = declareRule(grammar, "wsc", Role.trivia);
	rules.longComment = declareRule(grammar, "LongComment", Role.trivia, Sema.comment);
	rules.lineComment = declareRule(grammar, "LineComment", Role.trivia, Sema.comment);
	return rules.lineComment != parse.grammar.invalidRule;
}

private bool buildUnicodeCharClasses(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias Pos = parse.grammar.NegationMode.positive;
	return bindRule(grammar, rules.unicodeIdentStart, parse.grammar.exprCharClass(grammar, doir.core.syntax.tables.identifierStart[], Pos))
		&& bindRule(grammar, rules.unicodeIdentCont, parse.grammar.exprCharClass(grammar, doir.core.syntax.tables.identifierContinue[], Pos));
}

private bool buildTriviaAndKeywordRules(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias Pos = parse.grammar.NegationMode.positive;

	static immutable uint[2][2] nlRanges = [[0x0A, 0x0A], [0x0D, 0x0D]];
	uint[2][doir.core.syntax.tables.whitespace.length + 2] blankWsRanges;
	blankWsRanges[0 .. doir.core.syntax.tables.whitespace.length] = doir.core.syntax.tables.whitespace[];
	blankWsRanges[$ - 2] = nlRanges[0];
	blankWsRanges[$ - 1] = nlRanges[1];

	immutable longBody = buildSeq(grammar, lit(grammar, "/*"), parse.grammar.exprCut(grammar, rules.stmtErr),
		buildStar(grammar, buildAlt(grammar,
			ruleRef(grammar, rules.longComment),
			buildSeq(grammar, buildNot(grammar, lit(grammar, "/*")), buildNot(grammar, lit(grammar, "*/")), parse.grammar.exprAnyChar(grammar)))),
		lit(grammar, "*/"));
	immutable lineBody = buildSeq(grammar, buildAlt(grammar, lit(grammar, "//"), lit(grammar, "#")),
		buildStar(grammar, buildSeq(grammar, buildNot(grammar, cls(grammar, nlRanges[], Pos)), parse.grammar.exprAnyChar(grammar))));
	immutable blankBody = buildStar(grammar, buildAlt(grammar, cls(grammar, blankWsRanges[], Pos), ruleRef(grammar, rules.longComment), ruleRef(grammar, rules.lineComment)));
	immutable wscBody = buildStar(grammar, buildAlt(grammar, cls(grammar, doir.core.syntax.tables.whitespace[], Pos), ruleRef(grammar, rules.longComment), ruleRef(grammar, rules.lineComment)));
	immutable termBody = buildAlt(grammar, lit(grammar, "\n"), lit(grammar, ";"), lit(grammar, "\r\n"), lit(grammar, "\r"), buildAnd(grammar, lit(grammar, "}")), buildNot(grammar, parse.grammar.exprAnyChar(grammar)));
	immutable notCont = buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont));
	immutable kwBody = buildSeq(grammar, buildAlt(grammar, lit(grammar, "deduced"), lit(grammar, "export"), lit(grammar, "flatten"), lit(grammar, "inline"), lit(grammar, "internal"), lit(grammar, "language"), lit(grammar, "tail")), notCont);
	immutable expBody = buildSeq(grammar, lit(grammar, "export"), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)));
	immutable intBody = buildSeq(grammar, lit(grammar, "internal"), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)));
	immutable modBody = buildSeq(grammar, buildAlt(grammar, lit(grammar, "flatten"), lit(grammar, "inline"), lit(grammar, "tail")), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)));
	immutable dedBody = buildSeq(grammar, lit(grammar, "deduced"), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)), ruleRef(grammar, rules.blank), lit(grammar, "type"), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)));

	return bindRule(grammar, rules.longComment, longBody)
		&& bindRule(grammar, rules.lineComment, lineBody)
		&& bindRule(grammar, rules.blank, blankBody)
		&& bindRule(grammar, rules.wsc, wscBody)
		&& bindRule(grammar, rules.terminator, termBody)
		&& bindRule(grammar, rules.keywords, kwBody)
		&& bindRule(grammar, rules.exported, expBody)
		&& bindRule(grammar, rules.internalVis, intBody)
		&& bindRule(grammar, rules.callModifier, modBody)
		&& bindRule(grammar, rules.deducedMarker, dedBody)
		&& bindRule(grammar, rules.blockOpen, lit(grammar, "{"))
		&& bindRule(grammar, rules.blockClose, lit(grammar, "}"));
}

private bool buildStringAndNumberHelpers(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias Pos = parse.grammar.NegationMode.positive;

	static immutable uint[2][3] hexRanges = [['0', '9'], ['A', 'F'], ['a', 'f']];
	static immutable uint[2][2] expPRanges = [['P', 'P'], ['p', 'p']];
	static immutable uint[2][2] expERanges = [['E', 'E'], ['e', 'e']];
	static immutable uint[2][2] signRanges = [['+', '+'], ['-', '-']];
	static immutable uint[2][1] digitRanges = [['0', '9']];
	static immutable uint[2][1] octRanges = [['0', '7']];
	static immutable uint[2][1] binRanges = [['0', '1']];
	static immutable uint[2][4] strStopRanges = [['\n', '\n'], ['\r', '\r'], ['"', '"'], ['\\', '\\']];
	static immutable uint[2][11] escCharRanges = [['"', '"'], ['%', '%'], ['\'', '\''], ['?', '?'], ['\\', '\\'], ['a', 'b'], ['f', 'f'], ['n', 'n'], ['r', 'r'], ['t', 't'], ['v', 'v']];

	immutable hexDig = ruleRef(grammar, rules.hexDigit);
	immutable hex4 = buildSeq(grammar, hexDig, hexDig, hexDig, hexDig);
	immutable hex8 = buildSeq(grammar, hexDig, hexDig, hexDig, hexDig, hexDig, hexDig, hexDig, hexDig);
	immutable strCharBody = buildAlt(grammar,
		buildSeq(grammar, buildNot(grammar, cls(grammar, strStopRanges[], Pos)), parse.grammar.exprAnyChar(grammar)),
		buildSeq(grammar, lit(grammar, "\\"), cls(grammar, escCharRanges[], Pos)),
		buildSeq(grammar, lit(grammar, "\\"), buildPlus(grammar, cls(grammar, octRanges[], Pos))),
		buildSeq(grammar, lit(grammar, "\\x"), buildPlus(grammar, ruleRef(grammar, rules.hexDigit))),
		buildSeq(grammar, lit(grammar, "\\u"), hex4),
		buildSeq(grammar, lit(grammar, "\\U"), hex8));
	immutable decDigBody = buildSeq(grammar, cls(grammar, digitRanges[], Pos), buildStar(grammar, buildSeq(grammar, buildOpt(grammar, lit(grammar, "_")), cls(grammar, digitRanges[], Pos))));
	immutable hexDigBody = buildSeq(grammar, ruleRef(grammar, rules.hexDigit), buildStar(grammar, buildSeq(grammar, buildOpt(grammar, lit(grammar, "_")), ruleRef(grammar, rules.hexDigit))));
	immutable octDigBody = buildSeq(grammar, cls(grammar, octRanges[], Pos), buildStar(grammar, buildSeq(grammar, buildOpt(grammar, lit(grammar, "_")), cls(grammar, octRanges[], Pos))));
	immutable binDigBody = buildSeq(grammar, cls(grammar, binRanges[], Pos), buildStar(grammar, buildSeq(grammar, buildOpt(grammar, lit(grammar, "_")), cls(grammar, binRanges[], Pos))));

	return bindRule(grammar, rules.hexDigit, cls(grammar, hexRanges[], Pos))
		&& bindRule(grammar, rules.decDigits, decDigBody)
		&& bindRule(grammar, rules.hexDigits, hexDigBody)
		&& bindRule(grammar, rules.octDigits, octDigBody)
		&& bindRule(grammar, rules.binDigits, binDigBody)
		&& bindRule(grammar, rules.hexExponent, buildSeq(grammar, cls(grammar, expPRanges[], Pos), buildOpt(grammar, cls(grammar, signRanges[], Pos)), ruleRef(grammar, rules.decDigits)))
		&& bindRule(grammar, rules.decExponent, buildSeq(grammar, cls(grammar, expERanges[], Pos), buildOpt(grammar, cls(grammar, signRanges[], Pos)), ruleRef(grammar, rules.decDigits)))
		&& bindRule(grammar, rules.stringChar, strCharBody);
}

private bool buildNumberRules(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias Pos = parse.grammar.NegationMode.positive;

	static immutable uint[2][1] digitRanges = [['0', '9']];
	static immutable uint[2][1] nzDigitRanges = [['1', '9']];
	static immutable uint[2][5] zeroStopRanges = [['.', '.'], ['0', '9'], ['E', 'E'], ['_', '_'], ['e', 'e']];
	static immutable uint[2][2] zeroIntStopRanges = [['0', '9'], ['_', '_']];

	immutable hexBody = buildSeq(grammar, lit(grammar, "0x"), buildAlt(grammar,
		buildSeq(grammar, ruleRef(grammar, rules.hexDigits), buildOpt(grammar, buildAlt(grammar,
			buildSeq(grammar, lit(grammar, "."), buildOpt(grammar, ruleRef(grammar, rules.hexDigits)), buildOpt(grammar, ruleRef(grammar, rules.hexExponent))),
			ruleRef(grammar, rules.hexExponent)))),
		buildSeq(grammar, lit(grammar, "."), ruleRef(grammar, rules.hexDigits), buildOpt(grammar, ruleRef(grammar, rules.hexExponent)))));
	immutable decSuffix = buildAlt(grammar,
		buildSeq(grammar, lit(grammar, "."), buildOpt(grammar, ruleRef(grammar, rules.decDigits)), buildOpt(grammar, ruleRef(grammar, rules.decExponent))),
		ruleRef(grammar, rules.decExponent));
	immutable decTail = buildStar(grammar, buildSeq(grammar, buildOpt(grammar, lit(grammar, "_")), cls(grammar, digitRanges[], Pos)));
	immutable decBody = buildAlt(grammar,
		buildSeq(grammar, lit(grammar, "0"), buildAlt(grammar,
			buildNot(grammar, cls(grammar, zeroStopRanges[], Pos)),
			buildSeq(grammar, decTail, decSuffix),
			buildNot(grammar, cls(grammar, zeroIntStopRanges[], Pos)))),
		buildSeq(grammar, cls(grammar, nzDigitRanges[], Pos), decTail, buildOpt(grammar, decSuffix)));
	immutable intConstBody = buildAlt(grammar,
		buildSeq(grammar, lit(grammar, "0x"), ruleRef(grammar, rules.hexDigits)),
		buildSeq(grammar, lit(grammar, "0b"), ruleRef(grammar, rules.binDigits)),
		buildSeq(grammar, lit(grammar, "0o"), ruleRef(grammar, rules.octDigits)),
		buildSeq(grammar, lit(grammar, "0"), buildNot(grammar, cls(grammar, zeroIntStopRanges[], Pos))),
		buildSeq(grammar, cls(grammar, nzDigitRanges[], Pos), decTail));

	return bindRule(grammar, rules.integerConstant, intConstBody)
		&& bindRule(grammar, rules.hexNumber, hexBody)
		&& bindRule(grammar, rules.binNumber, buildSeq(grammar, lit(grammar, "0b"), ruleRef(grammar, rules.binDigits)))
		&& bindRule(grammar, rules.octNumber, buildSeq(grammar, lit(grammar, "0o"), ruleRef(grammar, rules.octDigits)))
		&& bindRule(grammar, rules.dotFloat, buildSeq(grammar, lit(grammar, "."), ruleRef(grammar, rules.decDigits), buildOpt(grammar, ruleRef(grammar, rules.decExponent))))
		&& bindRule(grammar, rules.decNumber, decBody)
		&& bindRule(grammar, rules.numberConstant, buildSeq(grammar, buildOpt(grammar, lit(grammar, "-")), buildAlt(grammar,
			ruleRef(grammar, rules.hexNumber), ruleRef(grammar, rules.binNumber), ruleRef(grammar, rules.octNumber),
			ruleRef(grammar, rules.dotFloat), ruleRef(grammar, rules.decNumber))));
}

private bool buildLiteralAndIdentRules(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias Pos = parse.grammar.NegationMode.positive;

	fp.dynarray.DynamicArray!(uint[2]) startWithPercent;
	scope(exit) fp.dynarray.free(startWithPercent);
	if (!fp.dynarray.reserve(startWithPercent, doir.core.syntax.tables.identifierStart.length + 1)) return false;
	if (!fp.dynarray.pushBack(startWithPercent, [cast(uint) '%', cast(uint) '%'])) return false;
	foreach (pair; doir.core.syntax.tables.identifierStart)
		if (!fp.dynarray.pushBack(startWithPercent, pair)) return false;

	immutable identBody = buildAlt(grammar,
		buildSeq(grammar, lit(grammar, "%"), lit(grammar, "\""), buildStar(grammar, ruleRef(grammar, rules.stringChar)), lit(grammar, "\"")),
		buildSeq(grammar, buildNot(grammar, ruleRef(grammar, rules.keywords)), cls(grammar, fp.dynarray.slice(startWithPercent), Pos), buildStar(grammar, ruleRef(grammar, rules.unicodeIdentCont))));
	immutable pathBody = buildSeq(grammar, ruleRef(grammar, rules.identSegment),
		buildStar(grammar, buildSeq(grammar, lit(grammar, "."), ruleRef(grammar, rules.identSegment))));
	immutable srcInfoBody = buildSeq(grammar,
		buildAlt(grammar,
			buildSeq(grammar, lit(grammar, "<\""), buildStar(grammar, buildSeq(grammar, buildNot(grammar, lit(grammar, "\"")), parse.grammar.exprAnyChar(grammar))), lit(grammar, "\":")),
			buildSeq(grammar, lit(grammar, "<"), buildStar(grammar, buildSeq(grammar, buildNot(grammar, lit(grammar, ":")), parse.grammar.exprAnyChar(grammar))), lit(grammar, ":"))),
		ruleRef(grammar, rules.integerConstant), buildOpt(grammar, buildSeq(grammar, lit(grammar, "-"), ruleRef(grammar, rules.integerConstant))),
		lit(grammar, ":"), ruleRef(grammar, rules.integerConstant), buildOpt(grammar, buildSeq(grammar, lit(grammar, "-"), ruleRef(grammar, rules.integerConstant))), lit(grammar, ">"));

	immutable quoteSlot = parse.grammar.internCaptureSlot(grammar, "q");
	immutable rawOpen = buildSeq(grammar, lit(grammar, `"""`), buildStar(grammar, lit(grammar, `"`)));
	immutable hasRawOpen = quoteSlot != parse.grammar.invalidCaptureSlot && rawOpen != parse.grammar.invalidExpr;
	immutable rawCap = hasRawOpen ? parse.grammar.exprCapture(grammar, rawOpen, quoteSlot) : parse.grammar.invalidExpr;
	immutable rawRef = quoteSlot == parse.grammar.invalidCaptureSlot
		? parse.grammar.invalidExpr
		: parse.grammar.exprBackref(grammar, quoteSlot);
	immutable rawBody = buildSeq(grammar,
		rawCap,
		buildStar(grammar, buildSeq(grammar, buildNot(grammar, rawRef), parse.grammar.exprAnyChar(grammar))),
		rawRef,
		buildStar(grammar, lit(grammar, `"`)));

	return buildNumberRules(grammar, rules)
		&& bindRule(grammar, rules.identSegment, identBody)
		&& bindRule(grammar, rules.identifier, identBody)
		&& bindRule(grammar, rules.path, pathBody)
		&& bindRule(grammar, rules.rawString, rawBody)
		&& bindRule(grammar, rules.stringLiteral, buildSeq(grammar, lit(grammar, "\""), buildStar(grammar, ruleRef(grammar, rules.stringChar)), lit(grammar, "\"")))
		&& bindRule(grammar, rules.charLiteral, buildSeq(grammar, lit(grammar, "'"), ruleRef(grammar, rules.stringChar), lit(grammar, "'")))
		&& bindRule(grammar, rules.constant, buildAlt(grammar, ruleRef(grammar, rules.numberConstant), ruleRef(grammar, rules.rawString), ruleRef(grammar, rules.stringLiteral), ruleRef(grammar, rules.charLiteral)))
		&& bindRule(grammar, rules.sourceInfo, srcInfoBody);
}

private bool buildSyntaxRules(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias cut = parse.grammar.exprCut;
	alias Pos = parse.grammar.NegationMode.positive;

	static immutable uint[2][2] braceRanges = [['{', '{'], ['}', '}']];
	immutable blankRef = ruleRef(grammar, rules.blank);
	immutable wscRef = ruleRef(grammar, rules.wsc);
	immutable identRef = ruleRef(grammar, rules.identifier);
	immutable pathRef = ruleRef(grammar, rules.path);

	immutable callArgsInner = buildSeq(grammar, lit(grammar, "("), ruleRef(grammar, rules.blank), cut(grammar, rules.stmtErr),
		buildOpt(grammar, buildSeq(grammar, pathRef, blankRef, buildStar(grammar, buildSeq(grammar, lit(grammar, ","), blankRef, cut(grammar, rules.stmtErr), pathRef, blankRef)))),
		lit(grammar, ")"));
	immutable identOrCallBody = buildSeq(grammar, pathRef, wscRef,
		buildOpt(grammar, buildSeq(grammar, blankRef, lit(grammar, "("), blankRef, cut(grammar, rules.stmtErr),
			buildOpt(grammar, buildSeq(grammar, pathRef, blankRef, buildStar(grammar, buildSeq(grammar, lit(grammar, ","), blankRef, cut(grammar, rules.stmtErr), pathRef, blankRef)))),
			lit(grammar, ")"), wscRef)));
	immutable declBody = buildSeq(grammar,
		buildOpt(grammar, buildSeq(grammar, buildAlt(grammar, ruleRef(grammar, rules.exported), ruleRef(grammar, rules.internalVis)), blankRef)),
		identRef, blankRef, cut(grammar, rules.stmtErr), lit(grammar, ":"), blankRef,
		buildAlt(grammar, buildSeq(grammar, ruleRef(grammar, rules.functionType), wscRef), buildSeq(grammar, pathRef, wscRef)),
		buildOpt(grammar, buildSeq(grammar, blankRef, lit(grammar, "="), blankRef, cut(grammar, rules.stmtErr), ruleRef(grammar, rules.assignmentValue))),
		buildOpt(grammar, buildSeq(grammar, ruleRef(grammar, rules.sourceInfo), wscRef)),
		ruleRef(grammar, rules.terminator), blankRef);
	immutable changeLangBody = buildSeq(grammar, lit(grammar, "language"), buildNot(grammar, ruleRef(grammar, rules.unicodeIdentCont)),
		cut(grammar, rules.stmtErr), blankRef, lit(grammar, "\""), buildStar(grammar, ruleRef(grammar, rules.stringChar)), lit(grammar, "\""),
		blankRef, buildAlt(grammar, ruleRef(grammar, rules.matchingBraces), ruleRef(grammar, rules.rawString)), blankRef);
	immutable assignValBody = buildAlt(grammar,
		buildSeq(grammar, ruleRef(grammar, rules.blockRule), wscRef),
		buildSeq(grammar, ruleRef(grammar, rules.functionType), wscRef),
		buildSeq(grammar, ruleRef(grammar, rules.numberConstant), wscRef),
		buildSeq(grammar, ruleRef(grammar, rules.charLiteral), wscRef),
		buildSeq(grammar, ruleRef(grammar, rules.rawString), wscRef),
		buildSeq(grammar, ruleRef(grammar, rules.stringLiteral), wscRef),
		buildSeq(grammar, buildAnd(grammar, lit(grammar, "fl")), ruleRef(grammar, rules.modifiedCall)),
		buildSeq(grammar, buildAnd(grammar, lit(grammar, "in")), ruleRef(grammar, rules.modifiedCall)),
		buildSeq(grammar, buildAnd(grammar, lit(grammar, "ta")), ruleRef(grammar, rules.modifiedCall)),
		ruleRef(grammar, rules.identOrCall));
	immutable fnTypeBody = buildSeq(grammar, lit(grammar, "("), blankRef, cut(grammar, rules.stmtErr),
		buildOpt(grammar, buildSeq(grammar, ruleRef(grammar, rules.parameter), buildStar(grammar, buildSeq(grammar, lit(grammar, ","), blankRef, cut(grammar, rules.stmtErr), ruleRef(grammar, rules.parameter))))),
		lit(grammar, ")"), buildOpt(grammar, ruleRef(grammar, rules.returnType)));
	immutable blockBody = buildSeq(grammar, ruleRef(grammar, rules.blockOpen),
		buildRecover(grammar, buildSeq(grammar, cut(grammar, rules.blockErr), blankRef,
			buildStar(grammar, buildAlt(grammar, ruleRef(grammar, rules.assignment), ruleRef(grammar, rules.badBlockStmt))),
			ruleRef(grammar, rules.blockClose)), rules.blockErr, parse.grammar.exprEmpty(grammar)));

	return bindRule(grammar, rules.program, buildSeq(grammar, blankRef, buildStar(grammar, buildAlt(grammar, ruleRef(grammar, rules.assignment), ruleRef(grammar, rules.badTopStmt))), buildNot(grammar, parse.grammar.exprAnyChar(grammar))))
		&& bindRule(grammar, rules.assignment, buildRecover(grammar, buildAlt(grammar, ruleRef(grammar, rules.changeLanguage), ruleRef(grammar, rules.declAssignment)), rules.stmtErr, ruleRef(grammar, rules.recoverStmt)))
		&& bindRule(grammar, rules.declAssignment, declBody)
		&& bindRule(grammar, rules.changeLanguage, changeLangBody)
		&& bindRule(grammar, rules.matchingBraces, buildSeq(grammar, lit(grammar, "{"), buildStar(grammar, ruleRef(grammar, rules.enforestedContent)), lit(grammar, "}")))
		&& bindRule(grammar, rules.enforestedContent, buildAlt(grammar, ruleRef(grammar, rules.matchingBraces), buildSeq(grammar, buildNot(grammar, cls(grammar, braceRanges[], Pos)), parse.grammar.exprAnyChar(grammar))))
		&& bindRule(grammar, rules.assignmentValue, assignValBody)
		&& bindRule(grammar, rules.callArgs, callArgsInner)
		&& bindRule(grammar, rules.modifiedCall, buildSeq(grammar, ruleRef(grammar, rules.callModifier), blankRef, pathRef, blankRef, ruleRef(grammar, rules.callArgs), wscRef))
		&& bindRule(grammar, rules.identOrCall, identOrCallBody)
		&& bindRule(grammar, rules.deducibleType, buildAlt(grammar, buildSeq(grammar, ruleRef(grammar, rules.deducedMarker), blankRef), buildSeq(grammar, buildAlt(grammar, buildSeq(grammar, ruleRef(grammar, rules.functionType), blankRef), buildSeq(grammar, pathRef, blankRef)), buildOpt(grammar, ruleRef(grammar, rules.defaultAssign)))))
		&& bindRule(grammar, rules.defaultAssign, buildSeq(grammar, lit(grammar, "="), blankRef, cut(grammar, rules.stmtErr), buildAlt(grammar, ruleRef(grammar, rules.constant), pathRef), blankRef))
		&& bindRule(grammar, rules.parameter, buildSeq(grammar, identRef, blankRef, lit(grammar, ":"), blankRef, cut(grammar, rules.stmtErr), ruleRef(grammar, rules.deducibleType)))
		&& bindRule(grammar, rules.functionType, fnTypeBody)
		&& bindRule(grammar, rules.returnType, buildSeq(grammar, blankRef, lit(grammar, "->"), blankRef, cut(grammar, rules.stmtErr), ruleRef(grammar, rules.typeRule)))
		&& bindRule(grammar, rules.typeRule, buildAlt(grammar, ruleRef(grammar, rules.functionType), pathRef))
		&& bindRule(grammar, rules.blockRule, blockBody);
}

private bool buildRecoveryRules(ref parse.grammar.Grammar grammar, ref const DoirRules rules) @trusted {
	alias lit = parse.grammar.exprLiteral;
	alias ruleRef = parse.grammar.exprRuleRef;
	alias cls = parse.grammar.exprCharClass;
	alias cut = parse.grammar.exprCut;
	alias Pos = parse.grammar.NegationMode.positive;

	static immutable uint[2][2] braceRanges = [['{', '{'], ['}', '}']];
	static immutable uint[2][4] blockStopRanges = [['\n', '\n'], ['\r', '\r'], [';', ';'], ['}', '}']];
	static immutable uint[2][3] topStopRanges = [['\n', '\n'], ['\r', '\r'], [';', ';']];

	immutable termChoice = buildAlt(grammar, lit(grammar, ";"), lit(grammar, "\r\n"), lit(grammar, "\n"), lit(grammar, "\r"));
	immutable recCommentBody = buildSeq(grammar, lit(grammar, "/*"),
		buildStar(grammar, buildAlt(grammar,
			ruleRef(grammar, rules.recoverComment),
			buildSeq(grammar, buildNot(grammar, lit(grammar, "/*")), buildNot(grammar, lit(grammar, "*/")), parse.grammar.exprAnyChar(grammar)))),
		buildOpt(grammar, lit(grammar, "*/")));
	immutable recBraceBody = buildSeq(grammar, lit(grammar, "{"),
		buildStar(grammar, buildAlt(grammar, ruleRef(grammar, rules.recoverBrace), ruleRef(grammar, rules.recoverComment), ruleRef(grammar, rules.lineComment),
			ruleRef(grammar, rules.rawString), ruleRef(grammar, rules.stringLiteral), ruleRef(grammar, rules.charLiteral),
			buildSeq(grammar, buildNot(grammar, cls(grammar, braceRanges[], Pos)), parse.grammar.exprAnyChar(grammar)))),
		lit(grammar, "}"));
	immutable recAtomBody = buildAlt(grammar, ruleRef(grammar, rules.recoverBrace), ruleRef(grammar, rules.recoverComment), ruleRef(grammar, rules.lineComment),
		ruleRef(grammar, rules.rawString), ruleRef(grammar, rules.stringLiteral), ruleRef(grammar, rules.charLiteral),
		buildSeq(grammar, buildNot(grammar, cls(grammar, blockStopRanges[], Pos)), parse.grammar.exprAnyChar(grammar)));
	immutable recTopAtom = buildAlt(grammar, ruleRef(grammar, rules.recoverBrace), ruleRef(grammar, rules.recoverComment), ruleRef(grammar, rules.lineComment),
		ruleRef(grammar, rules.rawString), ruleRef(grammar, rules.stringLiteral), ruleRef(grammar, rules.charLiteral),
		buildSeq(grammar, buildNot(grammar, cls(grammar, topStopRanges[], Pos)), parse.grammar.exprAnyChar(grammar)));
	immutable failStmt = buildSeq(grammar, cut(grammar, rules.stmtErr), buildNot(grammar, parse.grammar.exprEmpty(grammar)));

	return bindRule(grammar, rules.recoverComment, recCommentBody)
		&& bindRule(grammar, rules.recoverBrace, recBraceBody)
		&& bindRule(grammar, rules.recoverAtom, recAtomBody)
		&& bindRule(grammar, rules.recoverStmt, buildSeq(grammar, buildStar(grammar, ruleRef(grammar, rules.recoverAtom)), buildOpt(grammar, termChoice), ruleRef(grammar, rules.blank)))
		&& bindRule(grammar, rules.recoverTopStmt, buildSeq(grammar, buildAlt(grammar, buildSeq(grammar, buildPlus(grammar, recTopAtom), buildOpt(grammar, termChoice)), termChoice), ruleRef(grammar, rules.blank)))
		&& bindRule(grammar, rules.recoverBlockStmt, buildSeq(grammar, buildAlt(grammar, buildSeq(grammar, buildPlus(grammar, ruleRef(grammar, rules.recoverAtom)), buildOpt(grammar, termChoice)), termChoice), ruleRef(grammar, rules.blank)))
		&& bindRule(grammar, rules.badTopStmt, buildSeq(grammar, buildAnd(grammar, parse.grammar.exprAnyChar(grammar)), buildRecover(grammar, failStmt, rules.stmtErr, ruleRef(grammar, rules.recoverTopStmt))))
		&& bindRule(grammar, rules.badBlockStmt, buildSeq(grammar, buildNot(grammar, lit(grammar, "}")), buildAnd(grammar, parse.grammar.exprAnyChar(grammar)), buildRecover(grammar, failStmt, rules.stmtErr, ruleRef(grammar, rules.recoverBlockStmt))));
}

private bool addDoirFixitExamples(ref parse.grammar.FixitSet set) @trusted {
	immutable d001 = parse.grammar.addFixitExample(set, "D001", "expected `:` after declaration name", "Insert `: _`", "$name:Identifier = $value:Constant", "$name : _ = $value", parse.grammar.FixitTier.fingerprint);
	if (d001 == fp.pointer.notFound || !parse.grammar.addFixitSample(set, d001, "name", "x") || !parse.grammar.addFixitSample(set, d001, "value", "1"))
		return false;
	immutable d002 = parse.grammar.addFixitExample(set, "D002", "expected a type after `:`", "Insert `_`", "$name:Identifier : = $value:Constant", "$name : _ = $value", parse.grammar.FixitTier.fingerprint);
	return d002 != fp.pointer.notFound && parse.grammar.addFixitSample(set, d002, "name", "x") && parse.grammar.addFixitSample(set, d002, "value", "1");
}

private void cacheRuleIds(ref DoirGrammar output, ref const DoirRules rules) {
	output.program = rules.program;
	output.assignment = rules.assignment;
	output.declAssignment = rules.declAssignment;
	output.changeLanguage = rules.changeLanguage;
	output.exported = rules.exported;
	output.internalVis = rules.internalVis;
	output.assignmentValue = rules.assignmentValue;
	output.modifiedCall = rules.modifiedCall;
	output.identOrCall = rules.identOrCall;
	output.callArgs = rules.callArgs;
	output.callModifier = rules.callModifier;
	output.deducibleType = rules.deducibleType;
	output.deducedMarker = rules.deducedMarker;
	output.parameter = rules.parameter;
	output.defaultAssign = rules.defaultAssign;
	output.functionType = rules.functionType;
	output.returnType = rules.returnType;
	output.typeRule = rules.typeRule;
	output.blockRule = rules.blockRule;
	output.blockOpen = rules.blockOpen;
	output.blockClose = rules.blockClose;
	output.matchingBraces = rules.matchingBraces;
	output.terminator = rules.terminator;
	output.identifier = rules.identifier;
	output.path = rules.path;
	output.sourceInfo = rules.sourceInfo;
	output.constant = rules.constant;
	output.numberConstant = rules.numberConstant;
	output.stringLiteral = rules.stringLiteral;
	output.rawString = rules.rawString;
	output.charLiteral = rules.charLiteral;
	output.longComment = rules.longComment;
	output.lineComment = rules.lineComment;
	output.blank = rules.blank;
	output.wsc = rules.wsc;
	output.badTopStmt = rules.badTopStmt;
	output.badBlockStmt = rules.badBlockStmt;
}

private bool buildDoirGrammar(ref DoirGrammar output) @trusted {
	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);

	DoirRules rules;
	if (!declareDoirRules(grammar, rules)
		|| !buildUnicodeCharClasses(grammar, rules)
		|| !buildTriviaAndKeywordRules(grammar, rules)
		|| !buildStringAndNumberHelpers(grammar, rules)
		|| !buildLiteralAndIdentRules(grammar, rules)
		|| !buildSyntaxRules(grammar, rules)
		|| !buildRecoveryRules(grammar, rules))
		return false;

	parse.grammar.setTriviaRule(grammar, rules.blank);
	parse.grammar.setStartRule(grammar, rules.program);
	cacheRuleIds(output, rules);
	output.compiled = parse.grammar.compileGrammar(grammar);
	if (!output.compiled.ok) return false;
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
	options.advisor.matchFingerprint = &lazyMatchDoirFingerprint;

	auto parsed = parse.vm.parseDocument(grammar.compiled, source, options);
	if (parsed.allocationFailed || parsed.tree.root == ecrs.registry.invalidEntity) {
		parse.vm.free(parsed);
		return false;
	}
	syntax.tree = parsed.tree;
	parsed.tree = parse.cst.SyntaxTree.init;
	syntax.tokens = parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
	if (syntax.tokens.length >= 64)
		cast(void) fp.dynarray.reserve(syntax.records, syntax.tokens.length / 12 + 8);

	immutable syntaxId = ecrs.registry.componentId!(parse.cst.SyntaxNode)();
	immutable childrenId = ecrs.registry.componentId!(parse.cst.Children)();
	SkimCollector collector = SkimCollector(grammar, &syntax, source, syntax.tokens, syntaxId, childrenId, baseDepth, languageMode);
	size_t topDirectChildren = 0;
	if (!collectBlockChildren(collector, syntax.tree.root, baseDepth, rootOwner, topDirectChildren) || !collectParseDiagnostics(collector)) {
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

private enum ulong arrowTokenTag = (1UL << 33) | (cast(ulong) '-' | (cast(ulong) '>' << 8));
private enum ulong rawCharTagBit = 1UL << 32;

pragma(inline, true)
private ulong loadLeWord(const(ubyte)* ptr) @trusted {
	version (LittleEndian) {
		ulong word = void;
		(cast(ubyte*) &word)[0 .. 8] = ptr[0 .. 8];
		return word;
	} else {
		return cast(ulong) ptr[0]
			| (cast(ulong) ptr[1] << 8)
			| (cast(ulong) ptr[2] << 16)
			| (cast(ulong) ptr[3] << 24)
			| (cast(ulong) ptr[4] << 32)
			| (cast(ulong) ptr[5] << 40)
			| (cast(ulong) ptr[6] << 48)
			| (cast(ulong) ptr[7] << 56);
	}
}

private static immutable ubyte[256] rawCharClass = {
	ubyte[256] table = 1;
	table[';'] = 0;
	table['\n'] = 0;
	table['\r'] = 0;
	table[' '] = 0;
	table['\t'] = 0;
	table['('] = 2;
	table[')'] = 2;
	table['='] = 2;
	return table;
}();

pragma(inline, true)
private ulong foldTokenBytes(ulong seed, const(char)* sourcePtr, size_t startByte, size_t byteCount, size_t sourceLen) @trusted {
	const ptr = cast(const(ubyte)*) (sourcePtr + startByte);
	if (byteCount <= 8) {
		if (byteCount == 0) return seed;
		if (startByte + 8 <= sourceLen) {
			immutable shift = (8 - byteCount) * 8;
			return fp.algorithms.combine(seed, (loadLeWord(ptr) << shift) >> shift);
		}
		ulong tail = 0;
		uint shift = 0;
		foreach (j; 0 .. byteCount) {
			tail |= cast(ulong) ptr[j] << shift;
			shift += 8;
		}
		return fp.algorithms.combine(seed, tail);
	}
	size_t i = 0;
	while (i + 8 <= byteCount) {
		seed = fp.algorithms.combine(seed, loadLeWord(ptr + i));
		i += 8;
	}
	immutable rem = byteCount - i;
	if (rem > 0) {
		ulong tail = 0;
		if (startByte + i + 8 <= sourceLen) {
			immutable shift = (8 - rem) * 8;
			tail = (loadLeWord(ptr + i) << shift) >> shift;
		} else {
			uint shift = 0;
			while (i < byteCount) {
				tail |= cast(ulong) ptr[i++] << shift;
				shift += 8;
			}
		}
		seed = fp.algorithms.combine(seed, tail);
	}
	return seed;
}

pragma(inline, false)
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
			value = fp.algorithms.combine(value, arrowTokenTag);
			index += 2;
			continue;
		}
		if (character == ':' || character == '=' || character == '(' || character == ')' || character == ',' || character == '{' || character == '}') {
			value = fp.algorithms.combine(value, rawCharTagBit | cast(ubyte) character);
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
		value = fp.algorithms.combine(value, (cast(ulong) parse.grammar.invalidRule << 32) | (index - start));
		value = foldTokenBytes(value, slice.ptr, start, index - start, slice.length);
	}
	return value;
}

pragma(inline, true)
private ulong hashSignificantToken(ulong seed, ref const parse.cst.TokenEntry token, const(char)[] source) {
	if (token.ruleId == parse.grammar.invalidRule) {
		if (token.byteLength == 1) {
			immutable character = cast(ubyte) source.ptr[token.startByte];
			if (rawCharClass[character] == 0) return seed;
			return fp.algorithms.combine(seed, rawCharTagBit | character);
		}
		const slice = source[token.startByte .. token.startByte + token.byteLength];
		if (slice.length == 2 && slice[0] == '-' && slice[1] == '>')
			return fp.algorithms.combine(seed, arrowTokenTag);
		return hashRawTokenSlice(seed, slice);
	}
	seed = fp.algorithms.combine(seed, (cast(ulong) token.ruleId << 32) | token.byteLength);
	return foldTokenBytes(seed, source.ptr, token.startByte, token.byteLength, source.length);
}

private ulong hashTokensRangeFast(ulong seed, parse.grammar.RuleId terminatorRule, const(parse.cst.TokenEntry)[] tokens, const(ParsedRecord)[] records, const(char)[] source, size_t firstToken, size_t endToken, size_t firstChild) {
	ulong value = seed;
	size_t child = firstChild;
	size_t index = firstToken;
	immutable limit = endToken < tokens.length ? endToken : tokens.length;
	while (index < limit) {
		if (child < records.length && index == records[child].firstToken) {
			value = fp.algorithms.combine(value, childPlaceholderHash);
			index = records[child].firstToken + records[child].tokenCount;
			child = records[child].end;
			continue;
		}
		const token = &tokens[index++];
		if (token.kind == parse.cst.NodeKind.trivia || token.byteLength == 0 || token.ruleId == terminatorRule) continue;
		value = hashSignificantToken(value, *token, source);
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
	immutable termRule = grammar !is null ? grammar.terminator : parse.grammar.invalidRule;
	const tokens = syntax.tokens.length > 0 ? syntax.tokens : parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
	const records = fp.dynarray.slice(syntax.records);
	return hashTokensRangeFast(seed, termRule, tokens, records, source, firstToken, endToken, firstChild);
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
	const tokens = syntax.tokens.length > 0 ? syntax.tokens : parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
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
	const tokens = syntax.tokens.length > 0 ? syntax.tokens : parse.cst.documentTokensOf(syntax.tree.store, syntax.tree.root);
	Describer context = Describer(grammar, &syntax.tree.store, syntax.tree.root, source, &strings, &description, tokens);
	if (rec.isLanguageBlock) return describeLanguageBlock(context, rec.cstNode);
	return describeDeclAssignment(context, *rec);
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
	const(parse.cst.TokenEntry)[] tokens;
	size_t syntaxId;
	size_t childrenId;
	uint baseDepth;
	LanguageMode languageMode;
}

pragma(inline, true)
private const(parse.cst.SyntaxNode)* findSyntaxNodeFast(ref const SkimCollector collector, ecrs.registry.EntityId entity) @trusted {
	return cast(const(parse.cst.SyntaxNode)*) ecrs.context.findComponent(collector.syntax.tree.store, entity, collector.syntaxId, parse.cst.SyntaxNode.sizeof);
}

pragma(inline, true)
private const(ecrs.registry.EntityId)[] findChildrenFast(ref const SkimCollector collector, ecrs.registry.EntityId entity) @trusted {
	const kids = cast(const(parse.cst.Children)*) ecrs.context.findComponent(collector.syntax.tree.store, entity, collector.childrenId, parse.cst.Children.sizeof);
	return kids is null ? null : fp.dynarray.slice(kids.related);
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
	uint endByte;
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

private bool nodeHasError(ref const parse.cst.SyntaxNode info) {
	return (info.flags & (parse.cst.NodeFlag.hasError | parse.cst.NodeFlag.recovered)) != 0
		|| info.kind == parse.cst.NodeKind.error || info.kind == parse.cst.NodeKind.missing;
}

private ecrs.registry.EntityId findChildRule(ref const ecrs.context.Context store, ecrs.registry.EntityId parent, parse.grammar.RuleId ruleId) {
	foreach (child; parse.cst.childrenOf(store, parent))
		if (parse.cst.syntaxNodeOf(store, child).ruleId == ruleId) return child;
	return ecrs.registry.invalidEntity;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private bool collectBlockChildren(ref SkimCollector collector, ecrs.registry.EntityId container, uint blockDepth, uint ownerRecord, ref size_t directRecords) @trusted {
	if (blockDepth > doir.core.limits.maxNesting + 2) return true;
	immutable declRule = collector.grammar.declAssignment;
	immutable langRule = collector.grammar.changeLanguage;
	foreach (child; findChildrenFast(collector, container)) {
		const node = findSyntaxNodeFast(collector, child);
		if (node is null) continue;
		immutable before = fp.dynarray.size(collector.syntax.records);
		if (node.ruleId == declRule) {
			if (!collectDeclAssignment(collector, child, *node, blockDepth, ownerRecord)) return false;
		} else if (node.ruleId == langRule) {
			if (!nodeHasError(*node) && !collectLanguageBlock(collector, child, *node, ownerRecord)) return false;
		}
		if (fp.dynarray.size(collector.syntax.records) > before) ++directRecords;
	}
	return true;
}

pragma(inline, false)
private bool checkLiteralToken(ref SkimCollector collector, ref const parse.cst.TokenEntry token, uint ownerRecord) @trusted {
	const grammar = collector.grammar;
	immutable ruleId = token.ruleId;
	if (ruleId == grammar.numberConstant) {
		if (token.byteLength <= 32) return true;
		const slice = collector.source[token.startByte .. token.startByte + token.byteLength];
		return isFloatSpelling(slice) || checkIntegerOverflow(collector, token.startByte, slice, ownerRecord);
	}
	if (ruleId == grammar.stringLiteral) {
		if (token.byteLength < 2) return true;
		const inner = collector.source[token.startByte + 1 .. token.startByte + token.byteLength - 1];
		if (fp.string.find(inner, "\\") == fp.pointer.notFound) return true;
		immutable problem = doir.core.syntax.literals.decodeString(inner, null).error;
		if (problem !is null) {
			return pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
				problem, "keep `\\x` and octal escapes at or below 0xFF, and `\\u` and `\\U` escapes to Unicode scalar values",
				"String escapes must fit in a byte or a valid Unicode scalar value.", false);
		}
		return true;
	}
	if (ruleId == grammar.charLiteral) {
		if (token.byteLength < 2 || (token.byteLength == 3 && collector.source[token.startByte + 1] != '\\'))
			return true;
		const slice = collector.source[token.startByte .. token.startByte + token.byteLength];
		size_t pos = 1;
		if (doir.core.syntax.literals.stringChar(slice, pos).overflow) {
			return pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
				"V-Literal: a character literal must be a Unicode scalar value",
				"use a code point up to U+10FFFF, outside the surrogates U+D800 to U+DFFF",
				"Character literals represent a single Unicode scalar value.", false);
		}
		return true;
	}
	if (ruleId == grammar.sourceInfo) {
		const slice = collector.source[token.startByte .. token.startByte + token.byteLength];
		if (readSourceAnnotation(slice).overflow) {
			return pushError(collector, token.startByte, doir.core.components.source.noOpening, ownerRecord,
				"AT-Source: a source annotation's lines and columns must fit in 64 bits",
				"write the line and column where the declaration is in its file",
				"DOIR source annotations hold 64-bit line and column numbers.", false);
		}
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

private bool blockHasOwnUnclosedError(ref const SkimCollector collector, ref const parse.cst.SyntaxNode bNode) {
	if (bNode.byteLength == 0 || bNode.tokenCount == 0) return true;
	const lastTok = &collector.tokens[bNode.firstToken + bNode.tokenCount - 1];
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
	const tokens = collector.tokens;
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

private enum uint parenDepthMask = 0x1FFF_FFFFu;
private enum uint parenSawEqBit = 0x2000_0000u;
private enum uint parenExpectValBit = 0x4000_0000u;
private enum uint parenOverflowBit = 0x8000_0000u;

private struct ParenState {
	uint bits;
	uint overflowAt;
}

pragma(inline, true)
private ParenState stepSingleRawParen(uint bits, uint overflowAt, char character, uint bytePos, uint blockDepth) {
	if (character == '(') {
		if ((bits & parenSawEqBit) == 0 || (bits & (parenExpectValBit | parenDepthMask)) != 0) {
			bits = (bits & ~parenExpectValBit) + 1u;
			if ((bits & parenOverflowBit) == 0 && blockDepth + (bits & parenDepthMask) > doir.core.limits.maxNesting) {
				bits |= parenOverflowBit;
				overflowAt = bytePos;
			}
		}
	} else if (character == ')') {
		if ((bits & parenDepthMask) != 0) --bits;
	} else if ((bits & (parenSawEqBit | parenDepthMask)) == 0) {
		bits |= parenSawEqBit | parenExpectValBit;
	}
	return ParenState(bits, overflowAt);
}

pragma(inline, false)
private ParenState stepRawParenSlice(uint bits, uint overflowAt, const(char)[] slice, uint startByte, uint blockDepth) {
	ParenState state = ParenState(bits, overflowAt);
	foreach (offset, character; slice) {
		if (character == '(' || character == ')' || character == '=')
			state = stepSingleRawParen(state.bits, state.overflowAt, character, startByte + cast(uint) offset, blockDepth);
	}
	return state;
}

pragma(inline, true)
private TokenRange scanSimpleDeclName(ref const(parse.cst.TokenEntry)* token, const(parse.cst.TokenEntry)* tokenEnd, parse.grammar.RuleId identRule, parse.grammar.RuleId termRule, const(char)* sourcePtr, size_t sourceLen, ref uint spanEnd, ref ulong hashValue) @trusted {
	while (token < tokenEnd) {
		if (token.kind == parse.cst.NodeKind.trivia) {
			++token;
			continue;
		}
		immutable ruleId = token.ruleId;
		immutable startByte = token.startByte;
		immutable byteLen = token.byteLength;
		++token;
		if (byteLen == 0) continue;
		spanEnd = startByte + byteLen;
		hashValue = fp.algorithms.combine(hashValue, (cast(ulong) ruleId << 32) | byteLen);
		hashValue = foldTokenBytes(hashValue, sourcePtr, startByte, byteLen, sourceLen);
		if (ruleId == identRule) return TokenRange(startByte, spanEnd, true);
		if (ruleId == termRule || ruleId == parse.grammar.invalidRule) return TokenRange.init;
	}
	return TokenRange.init;
}

private bool collectSimpleDecl(ref SkimCollector collector, ecrs.registry.EntityId declEntity, ref const parse.cst.SyntaxNode declNode, uint blockDepth, uint ownerRecord) @trusted {
	const grammar = collector.grammar;
	const sourcePtr = collector.source.ptr;
	immutable sourceLen = collector.source.length;
	immutable identRule = grammar.identifier;
	immutable pathRule = grammar.path;
	immutable termRule = grammar.terminator;
	const(parse.cst.TokenEntry)* token = collector.tokens.ptr + declNode.firstToken;
	const tokenEnd = token + declNode.tokenCount;
	uint spanEnd = cast(uint) declNode.startByte;
	uint termByte = cast(uint) sourceLen;
	ulong hashValue = hashStart;

	immutable nameRange = scanSimpleDeclName(token, tokenEnd, identRule, termRule, sourcePtr, sourceLen, spanEnd, hashValue);
	if (!nameRange.found) return true;

	uint parenBits = 0;
	uint overflowAt = 0;
	for (; token < tokenEnd; ++token) {
		if (token.kind == parse.cst.NodeKind.trivia) continue;
		immutable ruleId = token.ruleId;
		immutable startByte = token.startByte;
		immutable byteLen = token.byteLength;
		if (ruleId == identRule || ruleId == pathRule) {
			spanEnd = startByte + byteLen;
			hashValue = fp.algorithms.combine(hashValue, (cast(ulong) ruleId << 32) | byteLen);
			hashValue = foldTokenBytes(hashValue, sourcePtr, startByte, byteLen, sourceLen);
			parenBits &= ~parenExpectValBit;
			continue;
		}
		if (ruleId == parse.grammar.invalidRule) {
			if (byteLen == 0) continue;
			spanEnd = startByte + byteLen;
			if (byteLen == 1) {
				immutable character = sourcePtr[startByte];
				immutable cls = rawCharClass[cast(ubyte) character];
				if (cls != 0) {
					hashValue = fp.algorithms.combine(hashValue, rawCharTagBit | cast(ubyte) character);
					if (cls == 2) {
						immutable stepped = stepSingleRawParen(parenBits, overflowAt, character, startByte, blockDepth);
						parenBits = stepped.bits;
						overflowAt = stepped.overflowAt;
					}
				}
			} else if (byteLen == 2 && sourcePtr[startByte] == '-' && sourcePtr[startByte + 1] == '>') {
				hashValue = fp.algorithms.combine(hashValue, arrowTokenTag);
			} else {
				const slice = sourcePtr[startByte .. spanEnd];
				hashValue = hashRawTokenSlice(hashValue, slice);
				immutable stepped = stepRawParenSlice(parenBits, overflowAt, slice, startByte, blockDepth);
				parenBits = stepped.bits;
				overflowAt = stepped.overflowAt;
			}
			continue;
		}
		if (ruleId == termRule) {
			termByte = startByte;
			continue;
		}
		if (byteLen == 0) continue;
		spanEnd = startByte + byteLen;
		hashValue = fp.algorithms.combine(hashValue, (cast(ulong) ruleId << 32) | byteLen);
		hashValue = foldTokenBytes(hashValue, sourcePtr, startByte, byteLen, sourceLen);
		parenBits &= ~parenExpectValBit;
		if (!checkLiteralToken(collector, *token, ownerRecord)) return false;
	}
	return recordSimpleDecl(collector, declEntity, declNode, nameRange, spanEnd, termByte, hashValue, (parenBits & parenOverflowBit) != 0, overflowAt, ownerRecord);
}

private bool recordSimpleDecl(ref SkimCollector collector, ecrs.registry.EntityId declEntity, ref const parse.cst.SyntaxNode declNode, TokenRange nameRange, uint spanEnd, uint termByte, ulong hashValue, bool overflowed, uint overflowAt, uint ownerRecord) @trusted {
	immutable isUnnamed = nameRange.endByte - nameRange.startByte == 1 && collector.source.ptr[nameRange.startByte] == '_';
	immutable recIndex = cast(uint) fp.dynarray.size(collector.syntax.records);
	ParsedRecord rec;
	rec.cstNode = declEntity;
	rec.spanStart = cast(uint) declNode.startByte;
	rec.spanEnd = spanEnd;
	rec.nameStart = isUnnamed ? noName : nameRange.startByte;
	rec.nameEnd = isUnnamed ? 0 : nameRange.endByte;
	rec.terminatorByte = termByte;
	rec.firstToken = declNode.firstToken;
	rec.tokenCount = declNode.tokenCount;
	rec.end = recIndex + 1;
	rec.hash = hashValue;
	if (!fp.dynarray.pushBack(collector.syntax.records, rec)) return false;
	if (overflowed) {
		return pushError(collector, overflowAt, doir.core.components.source.noOpening, ownerRecord,
			"IL-Nest: blocks and function types are nested deeper than the compiler allows",
			"extract an inner function type or block to a named declaration",
			"DOIR guarantees at least 256 levels of nesting (IL-Nest).", true);
	}
	return true;
}

private bool scanBlockHeaderRest(ref SkimCollector collector, const(parse.cst.TokenEntry)* token, const(parse.cst.TokenEntry)* tokenEnd, uint blockDepth, uint ownerRecord, ref ulong hashValue) @trusted {
	const sourcePtr = collector.source.ptr;
	immutable sourceLen = collector.source.length;
	immutable identRule = collector.grammar.identifier;
	immutable pathRule = collector.grammar.path;
	uint parenBits = 0;
	uint overflowAt = 0;
	for (; token < tokenEnd; ++token) {
		if (token.kind == parse.cst.NodeKind.trivia) continue;
		immutable ruleId = token.ruleId;
		immutable startByte = token.startByte;
		immutable byteLen = token.byteLength;
		if (ruleId == identRule || ruleId == pathRule) {
			hashValue = fp.algorithms.combine(hashValue, (cast(ulong) ruleId << 32) | byteLen);
			hashValue = foldTokenBytes(hashValue, sourcePtr, startByte, byteLen, sourceLen);
			parenBits &= ~parenExpectValBit;
			continue;
		}
		if (ruleId == parse.grammar.invalidRule) {
			if (byteLen == 0) continue;
			if (byteLen == 1) {
				immutable character = sourcePtr[startByte];
				immutable cls = rawCharClass[cast(ubyte) character];
				if (cls != 0) {
					hashValue = fp.algorithms.combine(hashValue, rawCharTagBit | cast(ubyte) character);
					if (cls == 2) {
						immutable stepped = stepSingleRawParen(parenBits, overflowAt, character, startByte, blockDepth);
						parenBits = stepped.bits;
						overflowAt = stepped.overflowAt;
					}
				}
			} else if (byteLen == 2 && sourcePtr[startByte] == '-' && sourcePtr[startByte + 1] == '>') {
				hashValue = fp.algorithms.combine(hashValue, arrowTokenTag);
			} else {
				const slice = sourcePtr[startByte .. startByte + byteLen];
				hashValue = hashRawTokenSlice(hashValue, slice);
				immutable stepped = stepRawParenSlice(parenBits, overflowAt, slice, startByte, blockDepth);
				parenBits = stepped.bits;
				overflowAt = stepped.overflowAt;
			}
			continue;
		}
		if (byteLen == 0) continue;
		hashValue = fp.algorithms.combine(hashValue, (cast(ulong) ruleId << 32) | byteLen);
		hashValue = foldTokenBytes(hashValue, sourcePtr, startByte, byteLen, sourceLen);
		parenBits &= ~parenExpectValBit;
		if (!checkLiteralToken(collector, *token, ownerRecord)) return false;
	}
	if ((parenBits & parenOverflowBit) != 0) {
		return pushError(collector, overflowAt, doir.core.components.source.noOpening, ownerRecord,
			"IL-Nest: blocks and function types are nested deeper than the compiler allows",
			"extract an inner function type or block to a named declaration",
			"DOIR guarantees at least 256 levels of nesting (IL-Nest).", true);
	}
	return true;
}

private bool scanBlockTail(ref SkimCollector collector, uint startTok, uint endTok, uint ownerRecord, ref uint spanEnd, ref uint termByte, ref ulong hashValue) @trusted {
	immutable termRule = collector.grammar.terminator;
	const tokenEnd = collector.tokens.ptr + endTok;
	for (const(parse.cst.TokenEntry)* token = collector.tokens.ptr + startTok; token < tokenEnd; ++token) {
		if (token.kind == parse.cst.NodeKind.trivia) continue;
		immutable ruleId = token.ruleId;
		immutable startByte = token.startByte;
		immutable byteLen = token.byteLength;
		if (ruleId == termRule) {
			termByte = startByte;
			continue;
		}
		if (byteLen == 0) continue;
		spanEnd = startByte + byteLen;
		hashValue = hashSignificantToken(hashValue, *token, collector.source);
		if (ruleId != parse.grammar.invalidRule && ruleId != collector.grammar.identifier && ruleId != collector.grammar.path) {
			if (!checkLiteralToken(collector, *token, ownerRecord)) return false;
		}
	}
	return true;
}

pragma(inline, true)
private ulong hashBlockInterior(ref const SkimCollector collector, ulong hashValue, ref const parse.cst.SyntaxNode bNode, ecrs.registry.EntityId blockEntity, uint recIndex, uint recEnd, size_t directChildren) @trusted {
	const grammar = collector.grammar;
	immutable bEnd = bNode.firstToken + bNode.tokenCount;
	immutable blockCstChildren = findChildrenFast(collector, blockEntity).length;
	if (!nodeHasError(bNode) && directChildren == blockCstChildren) {
		hashValue = fp.algorithms.combine(hashValue, (cast(ulong) grammar.blockOpen << 32) | 1UL);
		hashValue = fp.algorithms.combine(hashValue, cast(ulong) '{');
		foreach (_; 0 .. directChildren)
			hashValue = fp.algorithms.combine(hashValue, childPlaceholderHash);
		hashValue = fp.algorithms.combine(hashValue, (cast(ulong) grammar.blockClose << 32) | 1UL);
		return fp.algorithms.combine(hashValue, cast(ulong) '}');
	}
	immutable firstChild = recIndex + 1 < recEnd ? recIndex + 1 : uint.max;
	return hashTokensRangeFast(hashValue, grammar.terminator, collector.tokens, fp.dynarray.slice(collector.syntax.records), collector.source, bNode.firstToken, bEnd, firstChild);
}

private bool collectBlockDecl(ref SkimCollector collector, ecrs.registry.EntityId declEntity, ref const parse.cst.SyntaxNode declNode, ecrs.registry.EntityId blockEntity, uint blockDepth, uint ownerRecord) @trusted {
	const bNodePtr = findSyntaxNodeFast(collector, blockEntity);
	if (bNodePtr is null) return true;
	immutable bNode = *bNodePtr;
	if (blockHasOwnUnclosedError(collector, bNode)) return true;
	if (nodeHasError(declNode) && headerHasError(collector, declNode, bNode)) return true;

	const grammar = collector.grammar;
	const sourcePtr = collector.source.ptr;
	immutable sourceLen = collector.source.length;
	const(parse.cst.TokenEntry)* headerToken = collector.tokens.ptr + declNode.firstToken;
	const headerEnd = collector.tokens.ptr + bNode.firstToken;
	uint headerSpanEnd = cast(uint) declNode.startByte;
	ulong hashValue = hashStart;
	immutable nameRange = scanSimpleDeclName(headerToken, headerEnd, grammar.identifier, grammar.terminator, sourcePtr, sourceLen, headerSpanEnd, hashValue);
	if (!nameRange.found) return true;
	if (blockDepth >= doir.core.limits.maxNesting) {
		return pushError(collector, cast(uint) bNode.startByte, doir.core.components.source.noOpening, ownerRecord,
			"IL-Nest: blocks and function types are nested deeper than the compiler allows",
			"extract an inner block to a named declaration",
			"DOIR guarantees at least 256 levels of nesting (IL-Nest).", true);
	}

	immutable recIndex = cast(uint) fp.dynarray.size(collector.syntax.records);
	if (!fp.dynarray.pushBack(collector.syntax.records, ParsedRecord.init)) return false;
	immutable bEnd = bNode.firstToken + bNode.tokenCount;
	const openTok = &collector.tokens[bNode.firstToken];
	const closeTok = &collector.tokens[bEnd - 1];
	immutable braces = (openTok.ruleId == grammar.blockOpen && openTok.kind == parse.cst.NodeKind.token && closeTok.ruleId == grammar.blockClose && closeTok.kind == parse.cst.NodeKind.token)
		? BlockBraces(openTok.startByte, closeTok.startByte, bNode.firstToken, bEnd - 1)
		: findBlockBraces(collector, bNode);
	collector.syntax.records[recIndex].blockOpenByte = braces.openByte;
	collector.syntax.records[recIndex].blockCloseByte = braces.closeByte;

	size_t directChildren = 0;
	if (!collectBlockChildren(collector, blockEntity, blockDepth + 1, recIndex, directChildren)) return false;
	if (!scanBlockHeaderRest(collector, headerToken, headerEnd, blockDepth, ownerRecord, hashValue)) return false;

	immutable recEnd = cast(uint) fp.dynarray.size(collector.syntax.records);
	hashValue = hashBlockInterior(collector, hashValue, bNode, blockEntity, recIndex, recEnd, directChildren);

	uint spanEnd = braces.closeByte + 1;
	uint termByte = cast(uint) sourceLen;
	if (!scanBlockTail(collector, bEnd, declNode.firstToken + declNode.tokenCount, ownerRecord, spanEnd, termByte, hashValue))
		return false;

	immutable isUnnamed = nameRange.endByte - nameRange.startByte == 1 && sourcePtr[nameRange.startByte] == '_';
	auto rec = &collector.syntax.records[recIndex];
	rec.cstNode = declEntity;
	rec.spanStart = cast(uint) declNode.startByte;
	rec.spanEnd = spanEnd;
	rec.nameStart = isUnnamed ? noName : nameRange.startByte;
	rec.nameEnd = isUnnamed ? 0 : nameRange.endByte;
	rec.blockOpenByte = braces.openByte;
	rec.blockCloseByte = braces.closeByte;
	rec.blockOpenToken = braces.openToken;
	rec.blockCloseToken = braces.closeToken;
	rec.terminatorByte = termByte;
	rec.firstToken = declNode.firstToken;
	rec.tokenCount = declNode.tokenCount;
	rec.end = recEnd;
	rec.hash = hashValue;
	return true;
}

private bool collectDeclAssignment(ref SkimCollector collector, ecrs.registry.EntityId declEntity, ref const parse.cst.SyntaxNode declNode, uint blockDepth, uint ownerRecord) @trusted {
	if ((declNode.flags & parse.cst.NodeFlag.hasChildren) == 0) {
		if (nodeHasError(declNode)) return true;
		return collectSimpleDecl(collector, declEntity, declNode, blockDepth, ownerRecord);
	}
	ecrs.registry.EntityId blockEntity = ecrs.registry.invalidEntity;
	foreach (child; findChildrenFast(collector, declEntity)) {
		const childNode = findSyntaxNodeFast(collector, child);
		if (childNode !is null && childNode.ruleId == collector.grammar.blockRule) {
			blockEntity = child;
			break;
		}
	}
	if (blockEntity == ecrs.registry.invalidEntity) {
		if (nodeHasError(declNode)) return true;
		return collectSimpleDecl(collector, declEntity, declNode, blockDepth, ownerRecord);
	}
	return collectBlockDecl(collector, declEntity, declNode, blockEntity, blockDepth, ownerRecord);
}

private bool headerHasError(ref const SkimCollector collector, ref const parse.cst.SyntaxNode declNode, ref const parse.cst.SyntaxNode blockNode) {
	const tokens = collector.tokens;
	immutable declEnd = declNode.firstToken + declNode.tokenCount;
	immutable blockEnd = blockNode.firstToken + blockNode.tokenCount;
	foreach (i; declNode.firstToken .. declEnd) {
		if (i >= blockNode.firstToken && i < blockEnd) continue;
		if (tokens[i].kind == parse.cst.NodeKind.error || tokens[i].kind == parse.cst.NodeKind.missing)
			return true;
	}
	return false;
}

private TokenRange findLanguageBodyRange(ref const ecrs.context.Context store, ref const DoirGrammar grammar, const(parse.cst.TokenEntry)[] tokens, ecrs.registry.EntityId langEntity, ref const parse.cst.SyntaxNode node) @trusted {
	immutable braces = findChildRule(store, langEntity, grammar.matchingBraces);
	if (braces != ecrs.registry.invalidEntity) {
		immutable bNode = parse.cst.syntaxNodeOf(store, braces);
		return TokenRange(cast(uint) bNode.startByte, cast(uint) (bNode.startByte + bNode.byteLength), true);
	}
	immutable endTok = node.firstToken + node.tokenCount;
	foreach (i; node.firstToken .. endTok) {
		if (tokens[i].ruleId == grammar.rawString)
			return TokenRange(tokens[i].startByte, tokens[i].startByte + tokens[i].byteLength, true);
	}
	return TokenRange.init;
}

private bool collectLanguageBlock(ref SkimCollector collector, ecrs.registry.EntityId langEntity, ref const parse.cst.SyntaxNode node, uint ownerRecord) @trusted {
	const store = &collector.syntax.tree.store;
	if (collector.languageMode == LanguageMode.reject) {
		return pushError(collector, cast(uint) node.startByte, doir.core.components.source.noOpening, ownerRecord,
			"I-Language: embedded language blocks require a registered frontend",
			"register a frontend for this language with `compiler.levels.bind_frontend` or `bind_peg_frontend`",
			"Foreign-language blocks are expanded by registered frontends under the full profile.", false);
	}
	immutable bodyRange = findLanguageBodyRange(*store, *collector.grammar, collector.tokens, langEntity, node);
	if (!bodyRange.found) return true;
	immutable recIndex = cast(uint) fp.dynarray.size(collector.syntax.records);
	if (!fp.dynarray.pushBack(collector.syntax.records, ParsedRecord.init)) return false;
	auto rec = &collector.syntax.records[recIndex];
	rec.cstNode = langEntity;
	rec.spanStart = cast(uint) node.startByte;
	rec.spanEnd = bodyRange.endByte;
	rec.nameStart = noName;
	rec.terminatorByte = rec.spanEnd;
	rec.firstToken = node.firstToken;
	rec.tokenCount = node.tokenCount;
	rec.end = recIndex + 1;
	rec.isLanguageBlock = true;
	rec.hash = hashTokensRangeFast(hashStart, collector.grammar.terminator, collector.tokens, fp.dynarray.slice(collector.syntax.records), collector.source, rec.firstToken, rec.firstToken + rec.tokenCount, uint.max);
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

	immutable bodyRange = findLanguageBodyRange(*context.store, *context.grammar, context.tokens, langEntity, node);
	if (!bodyRange.found) return false;
	const bRaw = context.source[bodyRange.startByte .. bodyRange.endByte];
	const(char)[] bodyInner = bRaw;
	uint bodyStart = bodyRange.startByte;
	if (bRaw.length >= 2 && bRaw[0] == '{' && bRaw[$ - 1] == '}') {
		bodyInner = bRaw[1 .. $ - 1];
		bodyStart += 1u;
	} else if (bRaw.length >= 6 && fp.string.startsWith(bRaw, `"""`)) {
		size_t quotes = 0;
		while (quotes < bRaw.length && bRaw[quotes] == '"') ++quotes;
		bodyInner = doir.core.syntax.literals.rawContent(bRaw);
		bodyStart += cast(uint) quotes;
	}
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

private struct TokenCursor {
	uint token;
	uint subOffset;
}

private struct DescribedFnType {
	uint endByte;
	bool ok;
}

pragma(inline, true)
private void skipTriviaTokens(ref const Describer context, ref TokenCursor cursor, uint endTok) @trusted {
	if (cursor.subOffset != 0) return;
	const tokensPtr = context.tokens.ptr;
	while (cursor.token < endTok && tokensPtr[cursor.token].kind == parse.cst.NodeKind.trivia)
		++cursor.token;
}

pragma(inline, true)
private bool isRawByte(ref const Describer context, TokenCursor cursor, uint endTok, char expected) @trusted {
	if (cursor.token >= endTok) return false;
	const entry = &context.tokens.ptr[cursor.token];
	return entry.ruleId == parse.grammar.invalidRule && cursor.subOffset < entry.byteLength && context.source.ptr[entry.startByte + cursor.subOffset] == expected;
}

pragma(inline, true)
private bool isRawArrow(ref const Describer context, TokenCursor cursor, uint endTok) @trusted {
	if (cursor.token >= endTok) return false;
	const entry = &context.tokens.ptr[cursor.token];
	return entry.ruleId == parse.grammar.invalidRule && cursor.subOffset + 1 < entry.byteLength
		&& context.source.ptr[entry.startByte + cursor.subOffset] == '-' && context.source.ptr[entry.startByte + cursor.subOffset + 1] == '>';
}

pragma(inline, true)
private void advanceRaw(ref const Describer context, ref TokenCursor cursor, uint step) @trusted {
	cursor.subOffset += step;
	if (cursor.subOffset >= context.tokens.ptr[cursor.token].byteLength) {
		cursor.subOffset = 0;
		++cursor.token;
	}
}

private bool attachSourceAnnotationToken(ref Describer context, ref const parse.cst.TokenEntry token) @trusted {
	const slice = context.source[token.startByte .. token.startByte + token.byteLength];
	const read = readSourceAnnotation(slice);
	immutable fileId = doir.core.strings.intern(*context.strings, read.file);
	if (fileId == doir.core.strings.refused) return false;
	context.description.annotation = diagnose.LineColumnRange(
		doir.core.strings.text(*context.strings, fileId),
		diagnose.LineColumn(cast(size_t) read.values[0], cast(size_t) read.values[2]),
		diagnose.LineColumn(cast(size_t) read.values[1], cast(size_t) read.values[3]),
	);
	context.description.annotated = true;
	return true;
}

pragma(inline, true)
private doir.core.strings.StringId internIdentFast(const(char)[] raw, ref doir.core.strings.Strings strings) @trusted {
	foreach (character; raw)
		if (character == '%') return doir.core.syntax.parser.internSpelling(raw, strings);
	return doir.core.strings.intern(strings, raw);
}

private bool describeDeclAssignment(ref Describer context, ref const ParsedRecord rec) @trusted {
	immutable entity = doir.core.syntax.parser.declarationRef;
	TokenCursor cursor = TokenCursor(rec.firstToken, 0);
	immutable endTok = rec.firstToken + rec.tokenCount;
	skipTriviaTokens(context, cursor, endTok);
	if (cursor.token >= endTok) return false;

	uint visibility = 0;
	if (context.tokens.ptr[cursor.token].ruleId == context.grammar.exported) {
		visibility = doir.core.components.ast.Flags.Export;
		++cursor.token;
		skipTriviaTokens(context, cursor, endTok);
		cast(void) fp.dynarray.reserve(context.description.writes, 2);
	} else if (context.tokens.ptr[cursor.token].ruleId == context.grammar.internalVis) {
		visibility = doir.core.components.ast.Flags.Internal;
		++cursor.token;
		skipTriviaTokens(context, cursor, endTok);
		cast(void) fp.dynarray.reserve(context.description.writes, 2);
	}
	if (cursor.token >= endTok || context.tokens.ptr[cursor.token].ruleId != context.grammar.identifier) return false;
	++cursor.token;
	skipTriviaTokens(context, cursor, endTok);
	if (!isRawByte(context, cursor, endTok, ':')) return false;
	advanceRaw(context, cursor, 1);
	skipTriviaTokens(context, cursor, endTok);

	const declared = describeTypeAt(context, cursor, endTok, entity, rec.spanStart, 0);
	if (!declared.ok) return false;
	skipTriviaTokens(context, cursor, endTok);

	if (isRawByte(context, cursor, endTok, '=')) {
		advanceRaw(context, cursor, 1);
		skipTriviaTokens(context, cursor, endTok);
		if (!describeAssignmentValueAt(context, rec, cursor, endTok, entity, declared.typeRef, declared.identText))
			return false;
	} else if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.valueless, target: entity, type: declared.typeRef))) {
		return false;
	}

	if (visibility != 0) {
		auto flagWrite = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.flags, target: entity);
		flagWrite.flags = visibility;
		if (!fp.dynarray.pushBack(context.description.writes, flagWrite)) return false;
	}
	skipTriviaTokens(context, cursor, endTok);
	if (cursor.token < endTok && cursor.subOffset == 0 && context.tokens.ptr[cursor.token].ruleId == context.grammar.sourceInfo)
		return attachSourceAnnotationToken(context, context.tokens.ptr[cursor.token]);
	return true;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private DescribedType describeTypeAt(ref Describer context, ref TokenCursor cursor, uint endTok, ecrs.registry.EntityId owner, uint ownerStart, size_t depth) @trusted {
	DescribedType output;
	if (depth > doir.core.limits.maxNesting + 2 || cursor.token >= endTok) return output;
	const entry = &context.tokens.ptr[cursor.token];
	if (cursor.subOffset == 0 && (entry.ruleId == context.grammar.path || entry.ruleId == context.grammar.identifier)) {
		const raw = context.source.ptr[entry.startByte .. entry.startByte + entry.byteLength];
		immutable nameId = internIdentFast(raw, *context.strings);
		if (nameId == doir.core.strings.refused) return output;
		output.typeRef = doir.core.syntax.parser.TypeRef(nameId);
		output.identText = raw;
		output.endByte = entry.startByte + entry.byteLength;
		output.ok = true;
		++cursor.token;
		return output;
	}
	if (isRawByte(context, cursor, endTok, '(')) {
		immutable ftStart = entry.startByte + cursor.subOffset;
		immutable partEntity = cast(ecrs.registry.EntityId) (doir.core.syntax.parser.firstPart + context.description.parts++);
		immutable typeWord = doir.core.strings.intern(*context.strings, "type");
		if (typeWord == doir.core.strings.refused) return output;
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.inPlaceFunctionType, target: partEntity, type: doir.core.syntax.parser.TypeRef(typeWord), other: owner)))
			return output;
		immutable bodyResult = describeFunctionTypeBody(context, cursor, endTok, partEntity, ftStart, depth + 1);
		if (!bodyResult.ok) return output;
		if (!pushSpan(context, partEntity, ownerStart, ftStart, bodyResult.endByte)) return output;
		output.typeRef = doir.core.syntax.parser.TypeRef(doir.core.strings.unnamed, partEntity);
		output.endByte = bodyResult.endByte;
		output.ok = true;
		return output;
	}
	return output;
}

// bounded: depth is capped at `doir.core.limits.maxNesting + 2`
private DescribedFnType describeFunctionTypeBody(ref Describer context, ref TokenCursor cursor, uint endTok, ecrs.registry.EntityId targetFnType, uint ftStart, size_t depth) @trusted {
	DescribedFnType result;
	if (!isRawByte(context, cursor, endTok, '(')) return result;
	advanceRaw(context, cursor, 1);

	uint endByte = ftStart + 1;
	while (cursor.token < endTok) {
		skipTriviaTokens(context, cursor, endTok);
		if (cursor.token >= endTok) return result;
		if (isRawByte(context, cursor, endTok, ')')) {
			endByte = context.tokens[cursor.token].startByte + cursor.subOffset + 1;
			advanceRaw(context, cursor, 1);
			break;
		}
		if (!describeParameterAt(context, cursor, endTok, targetFnType, ftStart, depth)) return result;
		skipTriviaTokens(context, cursor, endTok);
		if (isRawByte(context, cursor, endTok, ','))
			advanceRaw(context, cursor, 1);
	}
	skipTriviaTokens(context, cursor, endTok);
	if (isRawArrow(context, cursor, endTok)) {
		advanceRaw(context, cursor, 2);
		skipTriviaTokens(context, cursor, endTok);
		const returned = describeTypeAt(context, cursor, endTok, targetFnType, ftStart, depth + 1);
		if (!returned.ok) return result;
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.returnType, target: targetFnType, type: returned.typeRef)))
			return result;
		endByte = returned.endByte;
	}
	result.endByte = endByte;
	result.ok = true;
	return result;
}

private bool describeParameterAt(ref Describer context, ref TokenCursor cursor, uint endTok, ecrs.registry.EntityId fnTypeEntity, uint ftStart, size_t depth) @trusted {
	if (cursor.token >= endTok || cursor.subOffset != 0) return false;
	const nameTok = &context.tokens[cursor.token];
	if (nameTok.ruleId != context.grammar.identifier) return false;
	immutable paramStart = nameTok.startByte;
	const rawName = context.source[paramStart .. paramStart + nameTok.byteLength];
	immutable nameId = rawName == "_" ? doir.core.strings.unnamed : internIdentFast(rawName, *context.strings);
	if (rawName != "_" && nameId == doir.core.strings.refused) return false;
	++cursor.token;
	skipTriviaTokens(context, cursor, endTok);
	if (!isRawByte(context, cursor, endTok, ':')) return false;
	advanceRaw(context, cursor, 1);
	skipTriviaTokens(context, cursor, endTok);
	if (cursor.token >= endTok) return false;

	immutable partEntity = cast(ecrs.registry.EntityId) (doir.core.syntax.parser.firstPart + context.description.parts++);
	if (cursor.subOffset == 0 && context.tokens[cursor.token].ruleId == context.grammar.deducedMarker) {
		immutable paramEnd = context.tokens[cursor.token].startByte + context.tokens[cursor.token].byteLength;
		++cursor.token;
		immutable dedName = doir.core.strings.intern(*context.strings, doir.core.components.ast.deducedTypeName);
		if (dedName == doir.core.strings.refused) return false;
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.parameter, target: partEntity, type: doir.core.syntax.parser.TypeRef(dedName), name: nameId, other: fnTypeEntity)))
			return false;
		return pushSpan(context, partEntity, ftStart, paramStart, paramEnd);
	}

	const pType = describeTypeAt(context, cursor, endTok, partEntity, paramStart, depth + 1);
	if (!pType.ok) return false;
	if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.parameter, target: partEntity, type: pType.typeRef, name: nameId, other: fnTypeEntity)))
		return false;

	uint paramEnd = pType.endByte;
	skipTriviaTokens(context, cursor, endTok);
	if (isRawByte(context, cursor, endTok, '=')) {
		advanceRaw(context, cursor, 1);
		skipTriviaTokens(context, cursor, endTok);
		if (!describeParameterDefaultAt(context, cursor, endTok, partEntity, paramEnd)) return false;
	}
	return pushSpan(context, partEntity, ftStart, paramStart, paramEnd);
}

private bool describeParameterDefaultAt(ref Describer context, ref TokenCursor cursor, uint endTok, ecrs.registry.EntityId partEntity, ref uint paramEnd) @trusted {
	if (cursor.token >= endTok || cursor.subOffset != 0) return false;
	const entry = &context.tokens[cursor.token++];
	const slice = context.source[entry.startByte .. entry.startByte + entry.byteLength];
	paramEnd = entry.startByte + entry.byteLength;
	if (entry.ruleId == context.grammar.path || entry.ruleId == context.grammar.identifier) {
		immutable refId = internIdentFast(slice, *context.strings);
		if (refId == doir.core.strings.refused) return false;
		return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.defaultName, target: partEntity, name: refId));
	}
	if (isConstantTokenRule(*context.grammar, entry.ruleId)) {
		immutable decoded = decodeConstantToken(context, entry.ruleId, slice);
		if (!decoded.ok) return false;
		auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.defaultValue, target: partEntity);
		write.value = decoded.value;
		return fp.dynarray.pushBack(context.description.writes, write);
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
	if (text[index] == '0' && index + 1 < text.length && text[index + 1] == 'x') {
		index += 2;
		while (index < text.length && ((text[index] >= '0' && text[index] <= '9') || (text[index] >= 'a' && text[index] <= 'f') || (text[index] >= 'A' && text[index] <= 'F') || text[index] == '_'))
			++index;
		return index;
	}
	if (text[index] == '0' && index + 1 < text.length && text[index + 1] == 'b') {
		index += 2;
		while (index < text.length && (text[index] == '0' || text[index] == '1' || text[index] == '_')) ++index;
		return index;
	}
	if (text[index] == '0' && index + 1 < text.length && text[index + 1] == 'o') {
		index += 2;
		while (index < text.length && ((text[index] >= '0' && text[index] <= '7') || text[index] == '_')) ++index;
		return index;
	}
	while (index < text.length && ((text[index] >= '0' && text[index] <= '9') || text[index] == '_')) ++index;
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

private DecodedConstant decodeNumberToken(ref Describer context, const(char)[] spelled) @trusted {
	DecodedConstant output;
	if (spelled.length >= 1 && spelled.length <= 18 && spelled[0] >= '0' && spelled[0] <= '9' && (spelled.length == 1 || spelled[0] != '0')) {
		ulong fastVal = 0;
		bool simpleDec = true;
		foreach (character; spelled) {
			if (character < '0' || character > '9') {
				simpleDec = false;
				break;
			}
			fastVal = fastVal * 10 + cast(ulong)(character - '0');
		}
		if (simpleDec) {
			output.value = doir.core.components.ast.integerConstant(fastVal);
			output.ok = true;
			return output;
		}
	}
	if (isFloatSpelling(spelled)) {
		fp.string.String cleaned;
		scope(exit) fp.string.free(cleaned);
		const(char)[] digits = spelled;
		if (fp.string.find(spelled, "_") != fp.pointer.notFound) {
			if (!doir.core.syntax.literals.stripNumericUnderscores(spelled, cleaned)) return output;
			digits = fp.string.slice(cleaned);
		}
		immutable parsed = fp.string.numbers.parseFloat(digits);
		if (parsed.isNull) return output;
		immutable rawId = doir.core.strings.intern(*context.strings, digits);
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

private DecodedConstant decodeConstantToken(ref Describer context, parse.grammar.RuleId ruleId, const(char)[] spelled) @trusted {
	DecodedConstant output;
	if (ruleId == context.grammar.numberConstant)
		return decodeNumberToken(context, spelled);
	if (ruleId == context.grammar.rawString) {
		immutable id = doir.core.strings.intern(*context.strings, doir.core.syntax.literals.rawContent(spelled));
		if (id == doir.core.strings.refused) return output;
		output.value = doir.core.components.ast.bytesConstant(id);
		output.ok = true;
		return output;
	}
	if (ruleId == context.grammar.stringLiteral && spelled.length >= 2) {
		const inner = spelled[1 .. $ - 1];
		if (fp.string.find(inner, "\\") == fp.pointer.notFound) {
			immutable id = doir.core.strings.intern(*context.strings, inner);
			if (id == doir.core.strings.refused) return output;
			output.value = doir.core.components.ast.bytesConstant(id);
			output.ok = true;
			return output;
		}
		fp.string.String decoded;
		scope(exit) fp.string.free(decoded);
		if (doir.core.syntax.literals.decodeString(inner, &decoded).refused) return output;
		immutable id = doir.core.strings.intern(*context.strings, fp.string.slice(decoded));
		if (id == doir.core.strings.refused) return output;
		output.value = doir.core.components.ast.bytesConstant(id);
		output.ok = true;
		return output;
	}
	if (ruleId == context.grammar.charLiteral && spelled.length >= 2) {
		if (spelled.length == 3 && spelled[1] != '\\') {
			output.value = doir.core.components.ast.integerConstant(cast(ubyte) spelled[1]);
			output.ok = true;
			return output;
		}
		size_t pos = 1;
		immutable decoded = doir.core.syntax.literals.stringChar(spelled, pos);
		output.value = doir.core.components.ast.integerConstant(decoded.value);
		output.ok = true;
		return output;
	}
	return output;
}

private bool describeAssignmentValueAt(ref Describer context, ref const ParsedRecord rec, ref TokenCursor cursor, uint endTok, ecrs.registry.EntityId entity, doir.core.syntax.parser.TypeRef declaredType, const(char)[] declaredTypeText) @trusted {
	if (cursor.token >= endTok) return false;
	const entry = &context.tokens[cursor.token];
	if (rec.blockOpenToken != noBlock && cursor.subOffset == 0 && cursor.token == rec.blockOpenToken) {
		cursor = TokenCursor(rec.blockCloseToken + 1, 0);
		if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "namespace")
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.namespace, target: entity));
		if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "type")
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.aggregate, target: entity, type: declaredType));
		return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.block, target: entity, type: declaredType));
	}
	if (isRawByte(context, cursor, endTok, '(')) {
		if (!fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.functionType, target: entity, type: declaredType)))
			return false;
		return describeFunctionTypeBody(context, cursor, endTok, entity, rec.spanStart, 1).ok;
	}
	if (cursor.subOffset != 0) return false;
	if (isConstantTokenRule(*context.grammar, entry.ruleId)) {
		immutable decoded = decodeConstantToken(context, entry.ruleId, context.source[entry.startByte .. entry.startByte + entry.byteLength]);
		if (!decoded.ok) return false;
		auto write = doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.constant, target: entity, type: declaredType);
		write.value = decoded.value;
		++cursor.token;
		return fp.dynarray.pushBack(context.description.writes, write);
	}
	uint callFlags = 0;
	if (entry.ruleId == context.grammar.callModifier) {
		const modSlice = context.source[entry.startByte .. entry.startByte + entry.byteLength];
		if (modSlice == "flatten") callFlags = doir.core.components.ast.Flags.Flatten;
		else if (modSlice == "inline") callFlags = doir.core.components.ast.Flags.Inline;
		else if (modSlice == "tail") callFlags = doir.core.components.ast.Flags.Tail;
		++cursor.token;
		skipTriviaTokens(context, cursor, endTok);
		if (cursor.token >= endTok || cursor.subOffset != 0 || (context.tokens[cursor.token].ruleId != context.grammar.path && context.tokens[cursor.token].ruleId != context.grammar.identifier)) return false;
		const calleeText = context.source[context.tokens[cursor.token].startByte .. context.tokens[cursor.token].startByte + context.tokens[cursor.token].byteLength];
		++cursor.token;
		skipTriviaTokens(context, cursor, endTok);
		return describeCallArgsAt(context, cursor, endTok, calleeText, callFlags, entity, declaredType);
	}
	if (entry.ruleId == context.grammar.path || entry.ruleId == context.grammar.identifier) {
		const identText = context.source[entry.startByte .. entry.startByte + entry.byteLength];
		++cursor.token;
		skipTriviaTokens(context, cursor, endTok);
		if (isRawByte(context, cursor, endTok, '('))
			return describeCallArgsAt(context, cursor, endTok, identText, 0, entity, declaredType);
		immutable targetId = internIdentFast(identText, *context.strings);
		if (targetId == doir.core.strings.refused) return false;
		if (declaredType.part == ecrs.registry.invalidEntity && declaredTypeText == "alias")
			return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.alias_, target: entity, name: targetId));
		return fp.dynarray.pushBack(context.description.writes, doir.core.syntax.parser.Write(kind: doir.core.syntax.parser.Write.Kind.reference, target: entity, type: declaredType, name: targetId));
	}
	return false;
}

private bool flushBufferedArgs(ref Describer context, uint fromArg, const(doir.core.strings.StringId)[] arguments) @trusted {
	if (fp.dynarray.grow(context.description.arguments, arguments.length) is null) return false;
	foreach (copyIndex; 0 .. arguments.length)
		context.description.arguments.ptr[fromArg + copyIndex] = arguments[copyIndex];
	return true;
}

private bool describeCallArgsAt(ref Describer context, ref TokenCursor cursor, uint endTok, const(char)[] calleeText, uint callFlags, ecrs.registry.EntityId entity, doir.core.syntax.parser.TypeRef declaredType) @trusted {
	if (!isRawByte(context, cursor, endTok, '(')) return false;
	immutable calleeId = internIdentFast(calleeText, *context.strings);
	if (calleeId == doir.core.strings.refused) return false;

	immutable fromArg = cast(uint) fp.dynarray.size(context.description.arguments);
	advanceRaw(context, cursor, 1);
	skipTriviaTokens(context, cursor, endTok);
	if (!isRawByte(context, cursor, endTok, ')')) {
		const tokensPtr = context.tokens.ptr;
		const sourcePtr = context.source.ptr;
		immutable pathRule = context.grammar.path;
		immutable identRule = context.grammar.identifier;
		doir.core.strings.StringId[8] argBuf = void;
		size_t buffered = 0;
		while (cursor.token < endTok) {
			const entry = &tokensPtr[cursor.token];
			if (cursor.subOffset == 0 && (entry.ruleId == pathRule || entry.ruleId == identRule)) {
				immutable argId = internIdentFast(sourcePtr[entry.startByte .. entry.startByte + entry.byteLength], *context.strings);
				if (argId == doir.core.strings.refused) return false;
				if (buffered < argBuf.length) {
					argBuf[buffered++] = argId;
				} else {
					if (buffered == argBuf.length) {
						if (!flushBufferedArgs(context, fromArg, argBuf[])) return false;
						buffered = argBuf.length + 1;
					}
					if (!fp.dynarray.pushBack(context.description.arguments, argId)) return false;
				}
				++cursor.token;
				skipTriviaTokens(context, cursor, endTok);
				if (isRawByte(context, cursor, endTok, ',')) {
					advanceRaw(context, cursor, 1);
					skipTriviaTokens(context, cursor, endTok);
				} else if (isRawByte(context, cursor, endTok, ')')) {
					advanceRaw(context, cursor, 1);
					break;
				}
				continue;
			}
			if (isRawByte(context, cursor, endTok, ')')) {
				advanceRaw(context, cursor, 1);
				break;
			}
			if (isRawByte(context, cursor, endTok, ',')) {
				advanceRaw(context, cursor, 1);
				skipTriviaTokens(context, cursor, endTok);
				continue;
			}
			++cursor.token;
			skipTriviaTokens(context, cursor, endTok);
		}
		if (buffered > 0 && buffered <= argBuf.length && !flushBufferedArgs(context, fromArg, argBuf[0 .. buffered]))
			return false;
	} else {
		advanceRaw(context, cursor, 1);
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
