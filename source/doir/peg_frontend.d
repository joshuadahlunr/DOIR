/// Built-in self-hosted `language "peg"` and `.peg` frontend (`I-Language`, `P-Full`, `roadmap.md` Phase 15.6 Wave D).
/// Parses, compiles, and self-verifies PEG/Pratt/`@fixit` grammars at compile time using `libparse`, reports syntax errors, grammar errors, static lints, and failing `@fixit` samples anchored to exact spans inside the grammar, and emits pure DOIR metadata, typed `nodes.<rule>` ECRS CST accessors, `bind_frontend`, `parse_cst`, and `@action` reducer dispatch into the enclosing namespace or block.
///
/// Inline `language "peg" { ... }` blocks use balanced brace enforestation; paired braces (`'{' item* '}'`) work natively, while unmatched brace literals inside inline blocks may be written as `\x7B`/`\x7D` or placed in standalone `.peg` files.
module doir.peg_frontend;

static import bc.spinlock;
static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.source;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.logs;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.syntax.parser;
static import doir.frontend;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.string.ascii;
static import parse.cst;
static import parse.fixit;
static import parse.grammar;
static import parse.peg;
static import parse.vm;

@nogc nothrow:


// --- cached self-hosted PEG meta-grammar and comptime parse cache ------------

private struct MetaGrammarCache {
	parse.grammar.CompiledGrammar compiled;
	parse.fixit.FixitTable fixits;
	bool ready = false;
	bool failed = false;
	bool hasFixits = false;
}

private struct CachedUserGrammar {
	fp.string.String source;
	parse.grammar.CompiledGrammar compiled;
	parse.fixit.FixitTable fixits;
	bool hasFixits = false;
}

private enum size_t maxCachedUserGrammars = 16;
private enum size_t maxCollectDepth = 64;

private __gshared bc.spinlock.SpinLock metaLock;
private __gshared MetaGrammarCache cachedMeta;
private __gshared bc.spinlock.SpinLock userCacheLock;
private __gshared CachedUserGrammar[maxCachedUserGrammars] userGrammarCache;
private __gshared size_t userGrammarCount = 0;

private bool ensureMetaGrammarLocked() @trusted {
	if (cachedMeta.ready) return true;
	if (cachedMeta.failed) return false;
	parse.grammar.Grammar meta;
	scope(exit) parse.grammar.free(meta);
	auto loaded = parse.peg.parsePegInto(meta, parse.peg.canonicalPegGrammarSource);
	scope(exit) parse.peg.free(loaded);
	if (!loaded.ok) {
		cachedMeta.failed = true;
		return false;
	}
	cachedMeta.compiled = parse.grammar.compileGrammar(meta);
	if (!cachedMeta.compiled.ok) {
		cachedMeta.failed = true;
		return false;
	}
	if (fp.dynarray.size(meta.fixits.examples) > 0) {
		cachedMeta.fixits = parse.fixit.compileFixits(cachedMeta.compiled, meta.fixits);
		cachedMeta.hasFixits = cachedMeta.fixits.ok;
	}
	cachedMeta.ready = true;
	return true;
}

/// Returns the lazily compiled self-hosted `peg.peg` meta-grammar (`P-Full`), or null if compilation failed.
///
/// Returns: Pointer to the immutable cached `parse.grammar.CompiledGrammar`, or null.
///
/// Examples:
/// ---
/// const meta = pegMetaCompiled();
/// assert(meta !is null);
/// assert(meta.ok);
/// ---
const(parse.grammar.CompiledGrammar)* pegMetaCompiled() @trusted {
	bc.spinlock.lockForWriting(metaLock);
	scope(exit) bc.spinlock.unlockForWriting(metaLock);
	return ensureMetaGrammarLocked() ? &cachedMeta.compiled : null;
}

private parse.vm.RecoveryAdvisor pegMetaAdvisor() @trusted {
	bc.spinlock.lockForWriting(metaLock);
	scope(exit) bc.spinlock.unlockForWriting(metaLock);
	if (!ensureMetaGrammarLocked() || !cachedMeta.hasFixits) return parse.vm.RecoveryAdvisor.init;
	return parse.fixit.advisorFor(cachedMeta.fixits);
}


// --- comptime `compiler.builder.parse_peg_cst` hook (`P-Full`) ---------------

private CachedUserGrammar* findOrCompileUserGrammarLocked(const(char)[] pegSource, ref fp.string.String errorOut) @trusted {
	foreach (i; 0 .. userGrammarCount)
		if (fp.string.equal(userGrammarCache[i].source, pegSource))
			return &userGrammarCache[i];
	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);
	auto loaded = parse.peg.parsePegInto(grammar, pegSource);
	scope(exit) parse.peg.free(loaded);
	if (!loaded.ok) {
		cast(void) fp.string.append(errorOut, fp.string.slice(loaded.errorMessage));
		return null;
	}
	auto compiled = parse.grammar.compileGrammar(grammar);
	if (!compiled.ok) {
		parse.grammar.free(compiled);
		cast(void) fp.string.append(errorOut, "invalid PEG grammar");
		return null;
	}
	parse.fixit.FixitTable fixits;
	bool hasFixits = false;
	if (fp.dynarray.size(grammar.fixits.examples) > 0) {
		fixits = parse.fixit.compileFixits(compiled, grammar.fixits);
		hasFixits = fixits.ok;
	}
	const cloned = fp.string.clone(pegSource);
	if (cloned.isNull) {
		parse.grammar.free(compiled);
		parse.fixit.free(fixits);
		return null;
	}
	size_t slot = userGrammarCount;
	if (slot >= maxCachedUserGrammars) {
		slot = 0;
		fp.string.free(userGrammarCache[0].source);
		parse.grammar.free(userGrammarCache[0].compiled);
		parse.fixit.free(userGrammarCache[0].fixits);
	} else {
		++userGrammarCount;
	}
	userGrammarCache[slot] = CachedUserGrammar(cast(fp.string.String) cloned.get, compiled, fixits, hasFixits);
	return &userGrammarCache[slot];
}

/// `P-Full` callback powering `compiler.builder.parse_peg_cst`: compiles (cached) `pegSource`, parses `input` into `*evaluation.store`, and mirrors pinned Level-0 CST components (`AT-Core` IDs `24..28`).
///
/// Params:
///   context = Unused opaque context pointer.
///   evaluation = Active DOIR evaluation.
///   site = Call site entity for diagnostic reporting.
///   pegSource = UTF-8 PEG grammar text.
///   input = UTF-8 input text to parse.
///
/// Returns: CST root entity id, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import doir.core.evaluation;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable root = parsePegCstHook(null, evaluation, ecrs.registry.invalidEntity, "start <- [0-9]+ !.\n", "42");
/// assert(root != ecrs.registry.invalidEntity);
/// assert(ecrs.context.hasComponent!(doir.core.components.types.SyntaxNode)(store, root));
/// ---
ecrs.registry.EntityId parsePegCstHook(void* context, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] pegSource, const(char)[] input) @trusted {
	cast(void) context;
	if (evaluation.store is null || evaluation.strings is null) return ecrs.registry.invalidEntity;
	bc.spinlock.lockForWriting(userCacheLock);
	scope(exit) bc.spinlock.unlockForWriting(userCacheLock);
	fp.string.String errMsg;
	scope(exit) fp.string.free(errMsg);
	auto cached = findOrCompileUserGrammarLocked(pegSource, errMsg);
	if (cached is null) {
		const message = fp.string.size(errMsg) > 0 ? fp.string.slice(errMsg) : "failed to compile PEG grammar";
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, message, "fix the PEG grammar passed to parse_cst");
		return ecrs.registry.invalidEntity;
	}
	auto advisor = cached.hasFixits ? parse.fixit.advisorFor(cached.fixits) : parse.vm.RecoveryAdvisor.init;
	auto options = doir.frontend.scaledParseOptions(input.length, advisor);
	immutable parsed = parse.vm.parseInto(cached.compiled, *evaluation.store, input, cached.compiled.startRule, options);
	if (parsed.allocationFailed || parsed.root == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!doir.frontend.mirrorCstToCore(*evaluation.store, *evaluation.strings, cached.compiled, parsed.root, doir.frontend.SourceOrigin("<peg:parse_cst>", 0, 1, 1))) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return parsed.root;
}


// --- span extraction & anchored diagnostics ----------------------------------

private struct SpanEntry {
	fp.string.String name;
	size_t startByte = 0;
	size_t endByte = 0;
}

private diagnose.LineColumn lineColumnAt(const(char)[] text, size_t offset, uint baseLine, uint baseColumn) {
	immutable limit = offset <= text.length ? offset : text.length;
	uint line = baseLine > 0 ? baseLine : 1;
	uint col = baseColumn > 0 ? baseColumn : 1;
	foreach (character; text[0 .. limit]) {
		if (character == '\n') {
			++line;
			col = 1;
		} else {
			++col;
		}
	}
	return diagnose.LineColumn(line, col);
}

private ecrs.registry.EntityId makeDiagnosticAnchor(ref doir.core.evaluation.Evaluation evaluation, const(char)[] pegSource, doir.frontend.SourceOrigin origin, size_t startByte, size_t endByte, ecrs.registry.EntityId fallbackSite) @trusted {
	if (evaluation.store is null || evaluation.strings is null || origin.file.length == 0) return fallbackSite;
	immutable anchor = ecrs.context.addEntity(*evaluation.store);
	if (anchor == ecrs.registry.invalidEntity) return fallbackSite;
	immutable clampedStart = startByte <= pegSource.length ? startByte : pegSource.length;
	immutable clampedEnd = (endByte >= clampedStart && endByte <= pegSource.length) ? endByte : clampedStart;
	immutable startLc = lineColumnAt(pegSource, clampedStart, origin.baseLine, origin.baseColumn);
	immutable endPos = clampedEnd > clampedStart ? clampedEnd - 1 : clampedStart;
	immutable endLc = lineColumnAt(pegSource, endPos, origin.baseLine, origin.baseColumn);
	immutable fileId = doir.core.strings.intern(*evaluation.strings, origin.file);
	const internedFile = fileId != doir.core.strings.unnamed ? doir.core.strings.text(*evaluation.strings, fileId) : origin.file;
	cast(void) ecrs.context.setComponent!(doir.core.components.source.SourceAnnotation)(*evaluation.store, anchor, doir.core.components.source.SourceAnnotation(diagnose.LineColumnRange(internedFile, startLc, endLc)));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.SourceLocationValue)(*evaluation.store, anchor, doir.core.components.types.SourceLocationValue(fileId, origin.baseByteOffset + clampedStart, origin.baseByteOffset + clampedEnd, startLc.line, startLc.column));
	return anchor;
}

private void collectPegSourceSpans(ref const parse.grammar.CompiledGrammar meta, ref const ecrs.context.Context cstStore, ecrs.registry.EntityId root, ref fp.dynarray.DynamicArray!SpanEntry ruleSpans, ref fp.dynarray.DynamicArray!SpanEntry fixitSpans) @trusted {
	immutable ruleDefId = parse.grammar.findCompiledRule(meta, "RuleDef");
	immutable fixitDefId = parse.grammar.findCompiledRule(meta, "FixitDef");
	immutable identId = parse.grammar.findCompiledRule(meta, "Ident");
	foreach (child; parse.cst.childrenOf(cstStore, root)) {
		immutable node = parse.cst.syntaxNodeOf(cstStore, child);
		if (node.ruleId == ruleDefId) {
			foreach (sub; parse.cst.childrenOf(cstStore, child)) {
				if (parse.cst.syntaxNodeOf(cstStore, sub).ruleId != identId) continue;
				const ruleName = parse.cst.textOf(cstStore, root, sub);
				auto copied = fp.string.clone(ruleName);
				if (!copied.isNull)
					cast(void) fp.dynarray.pushBack(ruleSpans, SpanEntry(cast(fp.string.String) copied.get, node.startByte, cast(size_t) node.startByte + node.byteLength));
				break;
			}
		} else if (node.ruleId == fixitDefId) {
			cast(void) fp.dynarray.pushBack(fixitSpans, SpanEntry(fp.string.String.init, node.startByte, cast(size_t) node.startByte + node.byteLength));
		}
	}
}

private struct ByteRangeSpan {
	size_t startByte = 0;
	size_t endByte = 0;
}

private enum FixitCheckStatus : ubyte {
	valid,
	invalid,
	refused,
}

private ByteRangeSpan findRuleSpan(ref const fp.dynarray.DynamicArray!SpanEntry ruleSpans, const(char)[] ruleName) @trusted {
	foreach (i; 0 .. fp.dynarray.size(ruleSpans)) {
		if (!fp.string.equal(ruleSpans[i].name, ruleName)) continue;
		return ByteRangeSpan(ruleSpans[i].startByte, ruleSpans[i].endByte);
	}
	return ByteRangeSpan.init;
}

private bool isFatalGrammarWarning(parse.grammar.WarningKind kind) {
	return kind == parse.grammar.WarningKind.leftRecursion
		|| kind == parse.grammar.WarningKind.undefinedRule
		|| kind == parse.grammar.WarningKind.invalidPratt
		|| kind == parse.grammar.WarningKind.undefinedHook
		|| kind == parse.grammar.WarningKind.unboundBackref;
}

private const(char)[] hintForWarning(parse.grammar.WarningKind kind) {
	final switch (kind) with (parse.grammar.WarningKind) {
		case leftRecursion: return "rewrite left-recursive expressions with `@pratt` or an iterative repetition";
		case undefinedRule: return "define the referenced rule in this grammar";
		case invalidPratt: return "check the `@pratt` target rule and anchor tier name";
		case prefixShadowing: return "place the longer literal alternative before its strict prefix";
		case unreachableAlternative: return "reorder or tighten the preceding nullable alternative";
		case uncommittedKeyword: return "add a cut (`^`) after the leading keyword literal to improve diagnostics";
		case undefinedHook: return "register the named lexical hook before compiling this grammar";
		case unboundBackref: return "capture the named slot before referencing it with a backreference";
	}
}

private bool reportGrammarDiagnostics(ref doir.core.evaluation.Evaluation evaluation, ref const parse.grammar.Grammar grammar, ref const parse.grammar.CompiledGrammar compiled, ref const fp.dynarray.DynamicArray!SpanEntry ruleSpans, const(char)[] pegSource, doir.frontend.SourceOrigin origin, ecrs.registry.EntityId langEntity) @trusted {
	bool reportedFatal = false;
	foreach (i; 0 .. fp.dynarray.size(compiled.warnings)) {
		const warn = &compiled.warnings[i];
		ByteRangeSpan span;
		if (warn.ruleId < fp.dynarray.size(grammar.rules))
			span = findRuleSpan(ruleSpans, fp.string.slice(grammar.rules[warn.ruleId].name));
		immutable anchor = makeDiagnosticAnchor(evaluation, pegSource, origin, span.startByte, span.endByte, langEntity);
		immutable fatal = isFatalGrammarWarning(warn.kind);
		if (fatal) reportedFatal = true;
		const detail = fp.string.size(warn.detail) > 0 ? fp.string.slice(warn.detail) : "invalid PEG grammar";
		if (!doir.core.evaluation.report(evaluation, anchor, fatal ? diagnose.Kind.error : diagnose.Kind.warning, detail, hintForWarning(warn.kind)))
			return false;
	}
	if (!compiled.ok && !reportedFatal) {
		if (!doir.core.evaluation.report(evaluation, langEntity, diagnose.Kind.error, "I-Language: PEG grammar failed to compile", "check the rules in this `language \"peg\"` block"))
			return false;
	}
	return true;
}

private FixitCheckStatus verifyAndReportFixits(ref doir.core.evaluation.Evaluation evaluation, ref const parse.grammar.Grammar grammar, ref parse.grammar.CompiledGrammar compiled, ref const fp.dynarray.DynamicArray!SpanEntry fixitSpans, const(char)[] pegSource, doir.frontend.SourceOrigin origin, ecrs.registry.EntityId langEntity) @trusted {
	if (fp.dynarray.size(grammar.fixits.examples) == 0) return FixitCheckStatus.valid;
	auto table = parse.fixit.compileFixits(compiled, grammar.fixits);
	scope(exit) parse.fixit.free(table);
	auto report = parse.fixit.verifyFixits(compiled, grammar.fixits, table);
	scope(exit) parse.fixit.free(report);
	if (report.ok) return FixitCheckStatus.valid;
	foreach (i; 0 .. fp.dynarray.size(report.failures)) {
		const failure = &report.failures[i];
		size_t startByte = 0;
		size_t endByte = 0;
		if (failure.exampleIndex < fp.dynarray.size(fixitSpans)) {
			startByte = fixitSpans[failure.exampleIndex].startByte;
			endByte = fixitSpans[failure.exampleIndex].endByte;
		}
		immutable anchor = makeDiagnosticAnchor(evaluation, pegSource, origin, startByte, endByte, langEntity);
		const detail = fp.string.size(failure.detail) > 0 ? fp.string.slice(failure.detail) : "I-Language: @fixit self-verification failed";
		if (!doir.core.evaluation.report(evaluation, anchor, diagnose.Kind.error, detail, "ensure the `@fixit` `bad` sample fails and the synthesized quick-fix rewrites it into `good`"))
			return FixitCheckStatus.refused;
	}
	return FixitCheckStatus.invalid;
}


// --- DOIR code generation helpers (Layers 1–3) -------------------------------

private bool isDoirKeyword(const(char)[] word) {
	static immutable string[15] reserved = [
		"type", "namespace", "block", "alias", "export", "language", "deduced",
		"inline", "flatten", "tail", "void", "self", "compiler", "std", "_",
	];
	foreach (kw; reserved)
		if (word == kw) return true;
	return false;
}

private bool isNodeMethodReserved(const(char)[] word) {
	static immutable string[9] reserved = [
		"rule_id", "is", "text", "start_byte", "end_byte", "span", "operand", "left", "right",
	];
	foreach (kw; reserved)
		if (word == kw) return true;
	return false;
}

private bool appendDecimal(ref fp.string.String target, size_t value) @trusted {
	char[24] digits;
	size_t count = 0;
	size_t current = value;
	if (current == 0) return fp.string.append(target, '0');
	while (current > 0) {
		digits[count++] = cast(char)('0' + (current % 10));
		current /= 10;
	}
	foreach_reverse (i; 0 .. count)
		if (!fp.string.append(target, digits[i])) return false;
	return true;
}

private bool appendEscapedDoirString(ref fp.string.String target, const(char)[] text) @trusted {
	if (!fp.string.append(target, '"')) return false;
	foreach (byteValue; text) {
		if (byteValue == '\\') {
			if (!fp.string.append(target, "\\\\")) return false;
		} else if (byteValue == '"') {
			if (!fp.string.append(target, "\\\"")) return false;
		} else if (byteValue == '\n') {
			if (!fp.string.append(target, "\\n")) return false;
		} else if (byteValue == '\r') {
			if (!fp.string.append(target, "\\r")) return false;
		} else if (byteValue == '\t') {
			if (!fp.string.append(target, "\\t")) return false;
		} else if (byteValue < 0x20 || byteValue == 0x7f) {
			static immutable char[16] hex = "0123456789abcdef";
			char[4] esc = ['\\', 'x', hex[byteValue >> 4], hex[byteValue & 0x0f]];
			if (!fp.string.append(target, esc[])) return false;
		} else {
			if (!fp.string.append(target, byteValue)) return false;
		}
	}
	return fp.string.append(target, '"');
}

private bool appendSourceTag(ref fp.string.String target, const(char)[] file, diagnose.LineColumn startLc, diagnose.LineColumn endLc) @trusted {
	if (file.length == 0) return true;
	if (!fp.string.append(target, " <") || !appendEscapedDoirString(target, file) || !fp.string.append(target, ":") || !appendDecimal(target, startLc.line))
		return false;
	if (endLc.line > startLc.line)
		if (!fp.string.append(target, "-") || !appendDecimal(target, endLc.line)) return false;
	if (!fp.string.append(target, ":") || !appendDecimal(target, startLc.column)) return false;
	if (endLc.column > startLc.column)
		if (!fp.string.append(target, "-") || !appendDecimal(target, endLc.column)) return false;
	return fp.string.append(target, ">");
}

private bool appendSanitizedDoirName(ref fp.string.String target, const(char)[] raw, bool escapeNodeMethods) @trusted {
	if (raw == "_") return fp.string.append(target, "underscore");
	size_t wrote = 0;
	foreach (character; raw) {
		if (!fp.string.ascii.isLetter(character) && !fp.string.ascii.isDigit(character) && character != '_') continue;
		if (wrote == 0 && fp.string.ascii.isDigit(character)) {
			if (!fp.string.append(target, "r_")) return false;
			wrote += 2;
		}
		if (!fp.string.append(target, character)) return false;
		++wrote;
	}
	if (wrote == 0) return fp.string.append(target, "rule");
	const built = fp.string.slice(target);
	if (isDoirKeyword(built) || (escapeNodeMethods && isNodeMethodReserved(built)))
		return fp.string.append(target, "_rule");
	return true;
}

private bool containsName(ref const fp.dynarray.DynamicArray!(fp.string.String) list, const(char)[] candidate) @trusted {
	foreach (i; 0 .. fp.dynarray.size(list))
		if (fp.string.equal(list[i], candidate)) return true;
	return false;
}

private bool buildDoirRuleNames(ref const parse.grammar.Grammar grammar, ref fp.dynarray.DynamicArray!(fp.string.String) outNames) @trusted {
	foreach (i; 0 .. fp.dynarray.size(grammar.rules)) {
		fp.string.String base;
		scope(exit) fp.string.free(base);
		if (!appendSanitizedDoirName(base, fp.string.slice(grammar.rules[i].name), false)) return false;
		fp.string.String candidate;
		if (!fp.string.append(candidate, fp.string.slice(base))) {
			fp.string.free(candidate);
			return false;
		}
		size_t suffix = 2;
		while (containsName(outNames, fp.string.slice(candidate))) {
			fp.string.free(candidate);
			candidate = fp.string.String.init;
			if (!fp.string.append(candidate, fp.string.slice(base)) || !fp.string.append(candidate, "_") || !appendDecimal(candidate, suffix++)) {
				fp.string.free(candidate);
				return false;
			}
		}
		if (!fp.dynarray.pushBack(outNames, candidate)) {
			fp.string.free(candidate);
			return false;
		}
	}
	return true;
}

// bounded: depth is capped at `maxCollectDepth`
private bool collectDirectRuleRefs(ref const parse.grammar.Grammar grammar, parse.grammar.ExprId exprId, ref fp.dynarray.DynamicArray!(parse.grammar.RuleId) refs, size_t depth) @trusted {
	if (exprId == parse.grammar.invalidExpr || depth >= maxCollectDepth) return true;
	const node = grammar.expressions[exprId];
	final switch (node.kind) with (parse.grammar.ExprKind) {
		case empty, anyChar, literal, charClass, cut, labeledFail, lexicalHook, andPredicate, notPredicate,
			never, backref, layoutOp, failMessage, namedHook, reservedWord:
			return true;
		case ruleRef:
			foreach (i; 0 .. fp.dynarray.size(refs))
				if (refs[i] == node.first) return true;
			return fp.dynarray.pushBack(refs, node.first);
		case pratt:
			immutable atomRule = grammar.prattSpecs[node.first].atomRule;
			foreach (i; 0 .. fp.dynarray.size(refs))
				if (refs[i] == atomRule) return true;
			return fp.dynarray.pushBack(refs, atomRule);
		case optional, zeroOrMore, oneOrMore, token, capture, contextScope, field:
			return collectDirectRuleRefs(grammar, node.first, refs, depth + 1);
		case recover:
			return collectDirectRuleRefs(grammar, node.first, refs, depth + 1)
				&& collectDirectRuleRefs(grammar, node.third, refs, depth + 1);
		case sequence, choice:
			foreach (i; 0 .. node.second)
				if (!collectDirectRuleRefs(grammar, grammar.children[node.first + i], refs, depth + 1)) return false;
			return true;
	}
}

private ubyte prattArityForRule(ref const parse.grammar.Grammar grammar, parse.grammar.RuleId ruleId) @trusted {
	foreach (i; 0 .. fp.dynarray.size(grammar.prattRuleOps)) {
		if (grammar.prattRuleOps[i].resultRuleId != ruleId) continue;
		immutable kind = grammar.prattRuleOps[i].kind;
		if (kind == parse.grammar.OperatorKind.prefix || kind == parse.grammar.OperatorKind.postfix) return 1;
		return kind == parse.grammar.OperatorKind.ternary ? 3 : 2;
	}
	foreach (i; 0 .. fp.dynarray.size(grammar.prattOperators)) {
		if (grammar.prattOperators[i].resultRuleId != ruleId) continue;
		immutable kind = grammar.prattOperators[i].kind;
		if (kind == parse.grammar.OperatorKind.prefix || kind == parse.grammar.OperatorKind.postfix) return 1;
		return kind == parse.grammar.OperatorKind.ternary ? 3 : 2;
	}
	return 0;
}

private bool emitLayer1Metadata(ref fp.string.String output, ref const parse.grammar.Grammar grammar, ref const fp.dynarray.DynamicArray!(fp.string.String) ruleNames, ref const fp.dynarray.DynamicArray!SpanEntry ruleSpans, const(char)[] pegSource, doir.frontend.SourceOrigin origin) @trusted {
	immutable count = fp.dynarray.size(grammar.rules);
	immutable startRule = grammar.startRule == parse.grammar.invalidRule ? 0u : grammar.startRule;
	if (!fp.string.append(output, "source : compiler.byte_pointer = ") || !appendEscapedDoirString(output, pegSource) || !fp.string.append(output, "\n")) return false;
	if (!fp.string.append(output, "rule_count : compiler.pointer_sized = ") || !appendDecimal(output, count) || !fp.string.append(output, "\n")) return false;
	if (!fp.string.append(output, "start_rule : compiler.u32 = ") || !appendDecimal(output, startRule) || !fp.string.append(output, "\n")) return false;
	if (!fp.string.append(output, "rules : namespace = {\n")) return false;
	foreach (i; 0 .. count) {
		immutable span = findRuleSpan(ruleSpans, fp.string.slice(grammar.rules[i].name));
		if (!fp.string.append(output, "\t") || !fp.string.append(output, fp.string.slice(ruleNames[i])) || !fp.string.append(output, " : compiler.u32 = ") || !appendDecimal(output, i))
			return false;
		if (span.endByte > span.startByte) {
			immutable sLc = lineColumnAt(pegSource, span.startByte, origin.baseLine, origin.baseColumn);
			immutable eLc = lineColumnAt(pegSource, span.endByte - 1, origin.baseLine, origin.baseColumn);
			if (!appendSourceTag(output, origin.file, sLc, eLc)) return false;
		}
		if (!fp.string.append(output, "\n")) return false;
	}
	return fp.string.append(output,
		"}\n" ~
		"grammar_metadata_t : type = {\n" ~
		"\tsource : compiler.byte_pointer\n" ~
		"\trule_count : compiler.pointer_sized\n" ~
		"\tstart_rule : compiler.u32\n" ~
		"}\n" ~
		"__peg_meta_type_e : compiler.entity = compiler.entity_of(grammar_metadata_t)\n" ~
		"grammar_metadata_attr : compiler.pointer_sized = compiler.attributes.id_of_type(__peg_meta_type_e)\n" ~
		"__peg_meta_val : grammar_metadata_t = grammar_metadata_t(source, rule_count, start_rule)\n"
	);
}

private enum string nodesCoreHelpersSource = q"DOIR
nodes : namespace = {
	__bit_ptr : type = compiler.pointer(compiler.bit)
	__word_ptr : type = compiler.pointer(compiler.pointer_sized)
	span_t : type = {
		start_byte : compiler.pointer_sized
		end_byte : compiler.pointer_sized
	}
	__is_rule : (node: compiler.entity, want: compiler.u32) -> compiler.bit = {
		has_sn : compiler.bit = compiler.attributes.has(node, compiler.attributes.core.id_syntax_node)
		t_b : block = {
			sn : compiler.attributes.core.syntax_node = compiler.attributes.get(node, compiler.attributes.core.id_syntax_node)
			fld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.rule_id)
			rid : compiler.u32 = compiler.field_of(sn, fld)
			eq : compiler.bit = std.integer.is_equal(rid, want)
			_ : _ = std.block_result(eq)
		}
		f_b : block = {
			z : compiler.bit = 0
			_ : _ = std.block_result(z)
		}
		res : compiler.bit = std.if(has_sn, t_b, f_b)
		_ : _ = std.return(res)
	}
	__start_byte : (node: compiler.entity) -> compiler.pointer_sized = {
		sn : compiler.attributes.core.syntax_node = compiler.attributes.get(node, compiler.attributes.core.id_syntax_node)
		fld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.start_byte)
		sb : compiler.pointer_sized = compiler.field_of(sn, fld)
		_ : _ = std.return(sb)
	}
	__byte_len : (node: compiler.entity) -> compiler.pointer_sized = {
		sn : compiler.attributes.core.syntax_node = compiler.attributes.get(node, compiler.attributes.core.id_syntax_node)
		fld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.byte_length)
		bl : compiler.pointer_sized = compiler.field_of(sn, fld)
		_ : _ = std.return(bl)
	}
	__end_byte : (node: compiler.entity) -> compiler.pointer_sized = {
		sb : compiler.pointer_sized = __start_byte(node)
		bl : compiler.pointer_sized = __byte_len(node)
		eb : compiler.pointer_sized = std.integer.add(sb, bl)
		_ : _ = std.return(eb)
	}
	__span : (node: compiler.entity) -> span_t = {
		sb : compiler.pointer_sized = __start_byte(node)
		eb : compiler.pointer_sized = __end_byte(node)
		sp : span_t = span_t(sb, eb)
		_ : _ = std.return(sp)
	}
	__text : (cst_root: compiler.entity, node: compiler.entity) -> compiler.byte_pointer = {
		sb : compiler.pointer_sized = __start_byte(node)
		bl : compiler.pointer_sized = __byte_len(node)
		txt : compiler.byte_pointer = compiler.builder.syntax_text(cst_root, sb, bl)
		_ : _ = std.return(txt)
	}
	__child_count : (parent: compiler.entity) -> compiler.pointer_sized = {
		has_sc : compiler.bit = compiler.attributes.has(parent, compiler.attributes.core.id_syntax_children)
		t_b : block = {
			sc : compiler.attributes.core.syntax_children = compiler.attributes.get(parent, compiler.attributes.core.id_syntax_children)
			fld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_children.count)
			cnt : compiler.pointer_sized = compiler.field_of(sc, fld)
			_ : _ = std.block_result(cnt)
		}
		f_b : block = {
			z : compiler.pointer_sized = 0
			_ : _ = std.block_result(z)
		}
		res : compiler.pointer_sized = std.if(has_sc, t_b, f_b)
		_ : _ = std.return(res)
	}
DOIR";

private enum string nodesTriviaPrefixSource = q"DOIR
	__is_trivia : (node: compiler.entity) -> compiler.bit = {
		has_sn : compiler.bit = compiler.attributes.has(node, compiler.attributes.core.id_syntax_node)
		not_sn : compiler.bit = std.logical_not(has_sn)
		ret_f : block = {
			z : compiler.bit = 0
			_ : _ = std.return(z)
		}
		noop_b : block = {
			_ : _ = std.block_result(std.nothing)
		}
		_ : void = std.if(not_sn, ret_f, noop_b)
		sn : compiler.attributes.core.syntax_node = compiler.attributes.get(node, compiler.attributes.core.id_syntax_node)
		kfld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.kind)
		k : compiler.byte = compiler.field_of(sn, kfld)
		is_tk : compiler.bit = std.integer.is_equal(k, compiler.attributes.syntax_node_kind.trivia)
		rfld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.rule_id)
		rid : compiler.u32 = compiler.field_of(sn, rfld)
		acc_slot : __bit_ptr = std.stack.allocate(compiler.bit)
		_ : compiler.bit = std.pointers.store(acc_slot, is_tk)
DOIR";

private enum string nodesTraversalHelpersSource = q"DOIR
		final_triv : compiler.bit = std.pointers.load(acc_slot)
		_ : _ = std.return(final_triv)
	}
	__child_of_rule : (parent: compiler.entity, want: compiler.u32, occ: compiler.pointer_sized) -> compiler.entity = {
		cnt : compiler.pointer_sized = __child_count(parent)
		i_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		seen_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		z : compiler.pointer_sized = 0
		one : compiler.pointer_sized = 1
		_ : compiler.pointer_sized = std.pointers.store(i_slot, z)
		_ : compiler.pointer_sized = std.pointers.store(seen_slot, z)
		cond : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			lt : compiler.bit = std.integer.is_less(i, cnt)
			_ : _ = std.block_result(lt)
		}
		body : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			ni : compiler.pointer_sized = std.integer.add(i, one)
			_ : compiler.pointer_sized = std.pointers.store(i_slot, ni)
			ch : compiler.entity = compiler.builder.syntax_child_at(parent, i)
			m : compiler.bit = __is_rule(ch, want)
			hit_b : block = {
				seen : compiler.pointer_sized = std.pointers.load(seen_slot)
				eq_occ : compiler.bit = std.integer.is_equal(seen, occ)
				ret_b : block = {
					_ : _ = std.return(ch)
				}
				noop_r : block = {
					_ : _ = std.block_result(std.nothing)
				}
				_ : void = std.if(eq_occ, ret_b, noop_r)
				nseen : compiler.pointer_sized = std.integer.add(seen, one)
				_ : compiler.pointer_sized = std.pointers.store(seen_slot, nseen)
				_ : _ = std.block_result(std.nothing)
			}
			miss_b : block = {
				_ : _ = std.block_result(std.nothing)
			}
			_ : void = std.if(m, hit_b, miss_b)
			_ : _ = std.block_result(std.nothing)
		}
		_ : void = std.while(cond, body)
		_ : _ = std.return(compiler.invalid_entity)
	}
	__count_of_rule : (parent: compiler.entity, want: compiler.u32) -> compiler.pointer_sized = {
		cnt : compiler.pointer_sized = __child_count(parent)
		i_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		tot_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		z : compiler.pointer_sized = 0
		one : compiler.pointer_sized = 1
		_ : compiler.pointer_sized = std.pointers.store(i_slot, z)
		_ : compiler.pointer_sized = std.pointers.store(tot_slot, z)
		cond : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			lt : compiler.bit = std.integer.is_less(i, cnt)
			_ : _ = std.block_result(lt)
		}
		body : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			ni : compiler.pointer_sized = std.integer.add(i, one)
			_ : compiler.pointer_sized = std.pointers.store(i_slot, ni)
			ch : compiler.entity = compiler.builder.syntax_child_at(parent, i)
			m : compiler.bit = __is_rule(ch, want)
			hit_b : block = {
				tot : compiler.pointer_sized = std.pointers.load(tot_slot)
				ntot : compiler.pointer_sized = std.integer.add(tot, one)
				_ : compiler.pointer_sized = std.pointers.store(tot_slot, ntot)
				_ : _ = std.block_result(std.nothing)
			}
			miss_b : block = {
				_ : _ = std.block_result(std.nothing)
			}
			_ : void = std.if(m, hit_b, miss_b)
			_ : _ = std.block_result(std.nothing)
		}
		_ : void = std.while(cond, body)
		res : compiler.pointer_sized = std.pointers.load(tot_slot)
		_ : _ = std.return(res)
	}
	__non_trivia_at : (parent: compiler.entity, occ: compiler.pointer_sized) -> compiler.entity = {
		cnt : compiler.pointer_sized = __child_count(parent)
		i_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		seen_slot : __word_ptr = std.stack.allocate(compiler.pointer_sized)
		z : compiler.pointer_sized = 0
		one : compiler.pointer_sized = 1
		_ : compiler.pointer_sized = std.pointers.store(i_slot, z)
		_ : compiler.pointer_sized = std.pointers.store(seen_slot, z)
		cond : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			lt : compiler.bit = std.integer.is_less(i, cnt)
			_ : _ = std.block_result(lt)
		}
		body : block = {
			i : compiler.pointer_sized = std.pointers.load(i_slot)
			ni : compiler.pointer_sized = std.integer.add(i, one)
			_ : compiler.pointer_sized = std.pointers.store(i_slot, ni)
			ch : compiler.entity = compiler.builder.syntax_child_at(parent, i)
			triv : compiler.bit = __is_trivia(ch)
			keep : compiler.bit = std.logical_not(triv)
			hit_b : block = {
				seen : compiler.pointer_sized = std.pointers.load(seen_slot)
				eq_occ : compiler.bit = std.integer.is_equal(seen, occ)
				ret_b : block = {
					_ : _ = std.return(ch)
				}
				noop_r : block = {
					_ : _ = std.block_result(std.nothing)
				}
				_ : void = std.if(eq_occ, ret_b, noop_r)
				nseen : compiler.pointer_sized = std.integer.add(seen, one)
				_ : compiler.pointer_sized = std.pointers.store(seen_slot, nseen)
				_ : _ = std.block_result(std.nothing)
			}
			miss_b : block = {
				_ : _ = std.block_result(std.nothing)
			}
			_ : void = std.if(keep, hit_b, miss_b)
			_ : _ = std.block_result(std.nothing)
		}
		_ : void = std.while(cond, body)
		_ : _ = std.return(compiler.invalid_entity)
	}
DOIR";

private bool emitNodesSharedHelpers(ref fp.string.String output, ref const parse.grammar.Grammar grammar) @trusted {
	if (!fp.string.append(output, nodesCoreHelpersSource) || !fp.string.append(output, nodesTriviaPrefixSource))
		return false;
	foreach (i; 0 .. fp.dynarray.size(grammar.rules)) {
		if (grammar.rules[i].role != parse.grammar.RuleRole.trivia) continue;
		if (!fp.string.append(output, "\t\tt_") || !appendDecimal(output, i) || !fp.string.append(output, " : compiler.u32 = ") || !appendDecimal(output, i) || !fp.string.append(output, "\n")) return false;
		if (!fp.string.append(output, "\t\teq_") || !appendDecimal(output, i) || !fp.string.append(output, " : compiler.bit = std.integer.is_equal(rid, t_") || !appendDecimal(output, i) || !fp.string.append(output, ")\n")) return false;
		if (!fp.string.append(output, "\t\tprev_") || !appendDecimal(output, i) || !fp.string.append(output, " : compiler.bit = std.pointers.load(acc_slot)\n")) return false;
		if (!fp.string.append(output, "\t\tnext_") || !appendDecimal(output, i) || !fp.string.append(output, " : compiler.bit = std.logical_or(prev_") || !appendDecimal(output, i) || !fp.string.append(output, ", eq_") || !appendDecimal(output, i) || !fp.string.append(output, ")\n")) return false;
		if (!fp.string.append(output, "\t\t_ : compiler.bit = std.pointers.store(acc_slot, next_") || !appendDecimal(output, i) || !fp.string.append(output, ")\n")) return false;
	}
	return fp.string.append(output, nodesTraversalHelpersSource);
}

private enum string ruleBaseMethodsSource = q"DOIR
		is : (node: compiler.entity) -> compiler.bit = {
			r : compiler.bit = __is_rule(node, rule_id)
			_ : _ = std.return(r)
		}
		text : (cst_root: compiler.entity, node: compiler.entity) -> compiler.byte_pointer = {
			r : compiler.byte_pointer = __text(cst_root, node)
			_ : _ = std.return(r)
		}
		start_byte : (node: compiler.entity) -> compiler.pointer_sized = {
			r : compiler.pointer_sized = __start_byte(node)
			_ : _ = std.return(r)
		}
		end_byte : (node: compiler.entity) -> compiler.pointer_sized = {
			r : compiler.pointer_sized = __end_byte(node)
			_ : _ = std.return(r)
		}
		span : (node: compiler.entity) -> span_t = {
			r : span_t = __span(node)
			_ : _ = std.return(r)
		}
DOIR";

private enum string prattUnaryMethodSource = q"DOIR
		operand : (node: compiler.entity) -> compiler.entity = {
			z : compiler.pointer_sized = 0
			r : compiler.entity = __non_trivia_at(node, z)
			_ : _ = std.return(r)
		}
DOIR";

private enum string prattBinaryMethodsSource = q"DOIR
		left : (node: compiler.entity) -> compiler.entity = {
			z : compiler.pointer_sized = 0
			r : compiler.entity = __non_trivia_at(node, z)
			_ : _ = std.return(r)
		}
		right : (node: compiler.entity) -> compiler.entity = {
			one : compiler.pointer_sized = 1
			r : compiler.entity = __non_trivia_at(node, one)
			_ : _ = std.return(r)
		}
DOIR";

private enum string prattTernaryMethodsSource = q"DOIR
		first : (node: compiler.entity) -> compiler.entity = {
			z : compiler.pointer_sized = 0
			r : compiler.entity = __non_trivia_at(node, z)
			_ : _ = std.return(r)
		}
		second : (node: compiler.entity) -> compiler.entity = {
			one : compiler.pointer_sized = 1
			r : compiler.entity = __non_trivia_at(node, one)
			_ : _ = std.return(r)
		}
		third : (node: compiler.entity) -> compiler.entity = {
			two : compiler.pointer_sized = 2
			r : compiler.entity = __non_trivia_at(node, two)
			_ : _ = std.return(r)
		}
DOIR";

private bool emitRuleChildAccessors(ref fp.string.String output, ref const parse.grammar.Grammar grammar, size_t ruleIndex) @trusted {
	fp.dynarray.DynamicArray!(parse.grammar.RuleId) childRefs;
	scope(exit) fp.dynarray.free(childRefs);
	if (!collectDirectRuleRefs(grammar, grammar.rules[ruleIndex].bodyExpr, childRefs, 0)) return false;
	foreach (k; 0 .. fp.dynarray.size(childRefs)) {
		immutable cid = childRefs[k];
		if (cid >= fp.dynarray.size(grammar.rules) || grammar.rules[cid].role == parse.grammar.RuleRole.trivia) continue;
		fp.string.String cname;
		scope(exit) fp.string.free(cname);
		if (!appendSanitizedDoirName(cname, fp.string.slice(grammar.rules[cid].name), true)) return false;
		const cslice = fp.string.slice(cname);
		if (!fp.string.append(output, "\t\t") || !fp.string.append(output, cslice) || !fp.string.append(output, " : (node: compiler.entity) -> compiler.entity = {\n\t\t\tcid : compiler.u32 = ") || !appendDecimal(output, cid) || !fp.string.append(output, "\n\t\t\tz : compiler.pointer_sized = 0\n\t\t\tr : compiler.entity = __child_of_rule(node, cid, z)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n")) return false;
		if (!fp.string.append(output, "\t\t") || !fp.string.append(output, cslice) || !fp.string.append(output, "_at : (node: compiler.entity, occurrence: compiler.pointer_sized) -> compiler.entity = {\n\t\t\tcid : compiler.u32 = ") || !appendDecimal(output, cid) || !fp.string.append(output, "\n\t\t\tr : compiler.entity = __child_of_rule(node, cid, occurrence)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n")) return false;
		if (!fp.string.append(output, "\t\t") || !fp.string.append(output, cslice) || !fp.string.append(output, "_count : (node: compiler.entity) -> compiler.pointer_sized = {\n\t\t\tcid : compiler.u32 = ") || !appendDecimal(output, cid) || !fp.string.append(output, "\n\t\t\tr : compiler.pointer_sized = __count_of_rule(node, cid)\n\t\t\t_ : _ = std.return(r)\n\t\t}\n")) return false;
	}
	return true;
}

private bool emitRuleNodeNamespace(ref fp.string.String output, ref const parse.grammar.Grammar grammar, size_t ruleIndex, ref const fp.dynarray.DynamicArray!(fp.string.String) ruleNames, ref const fp.dynarray.DynamicArray!SpanEntry ruleSpans, const(char)[] pegSource, doir.frontend.SourceOrigin origin) @trusted {
	const rname = fp.string.slice(ruleNames[ruleIndex]);
	immutable span = findRuleSpan(ruleSpans, fp.string.slice(grammar.rules[ruleIndex].name));
	if (!fp.string.append(output, "\t") || !fp.string.append(output, rname) || !fp.string.append(output, " : namespace = {\n")) return false;
	if (!fp.string.append(output, "\t\trule_id : compiler.u32 = ") || !appendDecimal(output, ruleIndex)) return false;
	if (span.endByte > span.startByte) {
		immutable sLc = lineColumnAt(pegSource, span.startByte, origin.baseLine, origin.baseColumn);
		immutable eLc = lineColumnAt(pegSource, span.endByte - 1, origin.baseLine, origin.baseColumn);
		if (!appendSourceTag(output, origin.file, sLc, eLc)) return false;
	}
	if (!fp.string.append(output, "\n") || !fp.string.append(output, ruleBaseMethodsSource)) return false;

	immutable arity = prattArityForRule(grammar, cast(parse.grammar.RuleId) ruleIndex);
	if (arity == 1) {
		if (!fp.string.append(output, prattUnaryMethodSource)) return false;
	} else if (arity == 2) {
		if (!fp.string.append(output, prattBinaryMethodsSource)) return false;
	} else if (arity == 3) {
		if (!fp.string.append(output, prattTernaryMethodsSource)) return false;
	} else if (grammar.rules[ruleIndex].role != parse.grammar.RuleRole.token && grammar.rules[ruleIndex].role != parse.grammar.RuleRole.trivia) {
		if (!emitRuleChildAccessors(output, grammar, ruleIndex)) return false;
	}
	return fp.string.append(output, "\t}\n");
}

private enum string layer3FrontendHelpersSource = q"DOIR
bind_frontend : (T: deduced type, name: compiler.byte_pointer, lower_fn: T) -> T = {
	res : T = compiler.levels.bind_peg_frontend(name, source, lower_fn)
	_ : _ = compiler.return(res)
}
parse_cst : (input: compiler.byte_pointer) -> compiler.entity = {
	res : compiler.entity = compiler.builder.parse_peg_cst(source, input)
	_ : _ = compiler.return(res)
}
DOIR";

private enum string reducePrefixSource = q"DOIR
reduce : (R: deduced type, C: deduced type, cst_root: compiler.entity, node: compiler.entity, ctx: C, fallback: R) -> R = {
	has_sn : compiler.bit = compiler.attributes.has(node, compiler.attributes.core.id_syntax_node)
	not_sn : compiler.bit = std.logical_not(has_sn)
	missing_b : block = {
		_ : _ = std.return(fallback)
	}
	noop_sn : block = {
		_ : _ = std.block_result(std.nothing)
	}
	_ : void = std.if(not_sn, missing_b, noop_sn)
	sn : compiler.attributes.core.syntax_node = compiler.attributes.get(node, compiler.attributes.core.id_syntax_node)
	rfld : compiler.entity = compiler.entity_of(compiler.attributes.core.syntax_node.rule_id)
	rid : compiler.u32 = compiler.field_of(sn, rfld)
DOIR";

private enum string reduceFallbackSource = q"DOIR
	z_idx : compiler.pointer_sized = 0
	first_child : compiler.entity = nodes.__non_trivia_at(node, z_idx)
	no_child : compiler.bit = compiler.handle_equal(first_child, compiler.invalid_entity)
	has_child : compiler.bit = std.logical_not(no_child)
	pass_b : block = {
		rec : R = reduce(cst_root, first_child, ctx, fallback)
		_ : _ = std.return(rec)
	}
	noop_ch : block = {
		_ : _ = std.block_result(std.nothing)
	}
	_ : void = std.if(has_child, pass_b, noop_ch)
	_ : _ = std.return(fallback)
}
DOIR";

private bool emitInlineActionBodies(ref fp.string.String output, ref const parse.grammar.Grammar grammar, ref const fp.dynarray.DynamicArray!(fp.string.String) ruleNames) @trusted {
	foreach (i; 0 .. fp.dynarray.size(grammar.rules)) {
		const rule = &grammar.rules[i];
		if (rule.actionKind != parse.grammar.ActionKind.inlineSource) continue;
		const rname = fp.string.slice(ruleNames[i]);
		const dialect = fp.string.slice(rule.actionName);
		const bodySrc = fp.string.slice(rule.actionSource);
		if (!fp.string.append(output, "__action_") || !fp.string.append(output, rname) || !fp.string.append(output, " : (R: deduced type, C: deduced type, cst_root: compiler.entity, node: compiler.entity, ctx: C, fallback: R) -> R = {\n")) return false;
		if (dialect.length == 0 || dialect == "doir") {
			if (!fp.string.append(output, bodySrc) || !fp.string.append(output, "\n}\n")) return false;
		} else {
			if (!fp.string.append(output, "\tlanguage ") || !appendEscapedDoirString(output, dialect) || !fp.string.append(output, " {\n") || !fp.string.append(output, bodySrc) || !fp.string.append(output, "\n\t}\n}\n")) return false;
		}
	}
	return true;
}

private bool emitOneReduceCase(ref fp.string.String output, size_t index, ref const parse.grammar.RuleDef rule, const(char)[] rname) @trusted {
	if (!fp.string.append(output, "\tid_") || !appendDecimal(output, index) || !fp.string.append(output, " : compiler.u32 = ") || !appendDecimal(output, index) || !fp.string.append(output, "\n")) return false;
	if (!fp.string.append(output, "\tm_") || !appendDecimal(output, index) || !fp.string.append(output, " : compiler.bit = std.integer.is_equal(rid, id_") || !appendDecimal(output, index) || !fp.string.append(output, ")\n")) return false;
	if (!fp.string.append(output, "\tb_") || !appendDecimal(output, index) || !fp.string.append(output, " : block = {\n")) return false;
	if (rule.actionKind == parse.grammar.ActionKind.named) {
		if (!fp.string.append(output, "\t\tv : R = ") || !fp.string.append(output, fp.string.slice(rule.actionName)) || !fp.string.append(output, "(cst_root, node, ctx)\n")) return false;
	} else {
		if (!fp.string.append(output, "\t\tv : R = __action_") || !fp.string.append(output, rname) || !fp.string.append(output, "(cst_root, node, ctx, fallback)\n")) return false;
	}
	return fp.string.append(output, "\t\t_ : _ = std.return(v)\n\t}\n\tn_") && appendDecimal(output, index) && fp.string.append(output, " : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n\t_ : void = std.if(m_") && appendDecimal(output, index) && fp.string.append(output, ", b_") && appendDecimal(output, index) && fp.string.append(output, ", n_") && appendDecimal(output, index) && fp.string.append(output, ")\n");
}

private bool emitLayer3HelpersAndActions(ref fp.string.String output, ref const parse.grammar.Grammar grammar, ref const fp.dynarray.DynamicArray!(fp.string.String) ruleNames) @trusted {
	if (!fp.string.append(output, layer3FrontendHelpersSource)) return false;
	bool hasAnyAction = false;
	foreach (i; 0 .. fp.dynarray.size(grammar.rules)) {
		if (grammar.rules[i].actionKind != parse.grammar.ActionKind.none) {
			hasAnyAction = true;
			break;
		}
	}
	if (!hasAnyAction) return true;
	if (!emitInlineActionBodies(output, grammar, ruleNames) || !fp.string.append(output, reducePrefixSource)) return false;
	foreach (i; 0 .. fp.dynarray.size(grammar.rules)) {
		if (grammar.rules[i].actionKind == parse.grammar.ActionKind.none) continue;
		if (!emitOneReduceCase(output, i, grammar.rules[i], fp.string.slice(ruleNames[i]))) return false;
	}
	return fp.string.append(output, reduceFallbackSource);
}

private bool generatePegDoirModule(ref const parse.grammar.Grammar grammar, ref const fp.dynarray.DynamicArray!SpanEntry ruleSpans, const(char)[] pegSource, doir.frontend.SourceOrigin origin, ref fp.string.String output) @trusted {
	fp.dynarray.DynamicArray!(fp.string.String) ruleNames;
	scope(exit) {
		foreach (i; 0 .. fp.dynarray.size(ruleNames)) fp.string.free(ruleNames[i]);
		fp.dynarray.free(ruleNames);
	}
	if (!buildDoirRuleNames(grammar, ruleNames)) return false;
	if (!emitLayer1Metadata(output, grammar, ruleNames, ruleSpans, pegSource, origin)) return false;
	if (!emitNodesSharedHelpers(output, grammar)) return false;
	foreach (i; 0 .. fp.dynarray.size(grammar.rules))
		if (!emitRuleNodeNamespace(output, grammar, i, ruleNames, ruleSpans, pegSource, origin)) return false;
	if (!fp.string.append(output, "}\n")) return false;
	return emitLayer3HelpersAndActions(output, grammar, ruleNames);
}


// --- splicing generated DOIR into the enclosing block ------------------------

private doir.core.parse.Placement placementBefore(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t at) {
	auto store = evaluation.store;
	const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related);
	doir.core.parse.Placement placement;
	if (const blockPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, block))
		placement.under = blockPos.at;
	if (at > 0 && at <= entries.length) {
		if (const prevPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[at - 1]))
			placement.after = prevPos.at;
	}
	if (at < entries.length) {
		if (const curPos = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[at]))
			placement.before = curPos.at;
	}
	return placement;
}

private void attachGrammarMetadataAttribute(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId enclosingBlock) {
	auto store = evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, enclosingBlock);
	if (entries is null) return;
	ecrs.registry.EntityId metaType = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId metaVal = ecrs.registry.invalidEntity;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity);
		if (named is null || named.value == doir.core.strings.unnamed) continue;
		const text = doir.core.strings.text(*evaluation.strings, named.value);
		if (text == "grammar_metadata_t") metaType = entity;
		else if (text == "__peg_meta_val") metaVal = entity;
	}
	if (metaType == ecrs.registry.invalidEntity || metaVal == ecrs.registry.invalidEntity) return;
	auto log = ecrs.context.findForWriting!(doir.core.components.effects.AttributesLog)(*store, enclosingBlock);
	if (log is null) {
		doir.core.components.effects.AttributesLog fresh;
		if (!ecrs.context.setComponent!(doir.core.components.effects.AttributesLog)(*store, enclosingBlock, fresh)) return;
		log = ecrs.context.findForWriting!(doir.core.components.effects.AttributesLog)(*store, enclosingBlock);
	}
	if (log !is null) {
		ecrs.relation.Relation!2 pair;
		pair.related = [metaType, metaVal];
		cast(void) fp.dynarray.pushBack(log.entries, doir.core.logs.Entry!(ecrs.relation.Relation!2)([enclosingBlock], doir.core.positions.root, pair));
	}
}

private bool spliceParsedRootBefore(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId generatedRoot, ecrs.registry.EntityId enclosingBlock, size_t beforeIndex) {
	auto store = evaluation.store;
	const sourceEntries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, generatedRoot);
	if (sourceEntries is null) return true;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) moved;
	scope(exit) fp.dynarray.free(moved);
	foreach (entity; fp.dynarray.slice(sourceEntries.related))
		if (!fp.dynarray.pushBack(moved, entity)) return false;
	immutable count = fp.dynarray.size(moved);
	if (count == 0) return true;

	auto targetBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, enclosingBlock);
	if (targetBlock is null) return false;
	immutable oldCount = fp.dynarray.size(targetBlock.related);
	foreach (_; 0 .. count)
		if (!fp.dynarray.pushBack(targetBlock.related, ecrs.registry.invalidEntity)) return false;
	for (size_t i = oldCount; i > beforeIndex; --i)
		targetBlock.related[i + count - 1] = targetBlock.related[i - 1];
	immutable exportPublic = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, enclosingBlock) is null;
	foreach (i; 0 .. count) {
		immutable entity = moved[i];
		targetBlock.related[beforeIndex + i] = entity;
		if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, entity, doir.core.components.ast.Parent([enclosingBlock])))
			return false;
		if (exportPublic) {
			const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entity);
			const isPrivate = named is null || named.value == doir.core.strings.unnamed
				|| fp.string.startsWith(doir.core.strings.text(*evaluation.strings, named.value), "__");
			if (!isPrivate) {
				const existing = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
				if (existing is null || (existing.flags & doir.core.components.ast.Flags.Internal) == 0) {
					immutable updated = (existing is null ? 0u : existing.flags) | doir.core.components.ast.Flags.Export;
					if (!ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, entity, doir.core.components.ast.Flags(updated)))
						return false;
				}
			}
		}
	}
	if (auto genBlock = ecrs.context.findForWriting!(doir.core.components.ast.Block)(*store, generatedRoot))
		cast(void) fp.dynarray.removeLast(genBlock.related, count);
	++evaluation.nameIndexEpoch;
	++evaluation.storeMutations;
	return true;
}

private bool reportPegParseErrors(ref doir.core.evaluation.Evaluation evaluation, ref const ecrs.context.Context cstStore, ecrs.registry.EntityId cstRoot, const(char)[] pegSource, doir.frontend.SourceOrigin origin, ecrs.registry.EntityId langEntity) @trusted {
	foreach (diagEntity; parse.cst.diagnosticsOf(cstStore, cstRoot)) {
		const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(cstStore, diagEntity);
		if (info is null) continue;
		immutable anchor = makeDiagnosticAnchor(evaluation, pegSource, origin, info.startByte, info.endByte, langEntity);
		const message = fp.string.size(info.message) > 0 ? fp.string.slice(info.message) : "PEG syntax error";
		const hint = fp.string.size(info.expected) > 0 ? fp.string.slice(info.expected) : "check the PEG rule syntax near this location";
		immutable kind = info.severity == parse.cst.DiagnosticSeverity.warning ? diagnose.Kind.warning : diagnose.Kind.error;
		if (!doir.core.evaluation.report(evaluation, anchor, kind, message, hint)) return false;
	}
	return true;
}

/// Expands one `language "peg" { ... }` block or `.peg` file: parses, compiles, and verifies `@fixit` examples with `libparse`, reports diagnostics anchored to exact spans inside `pegSource`, and splices generated Layers 1–3 DOIR declarations before `langEntity`.
///
/// Params:
///   evaluation = Active DOIR evaluation owning the store, strings, and positions.
///   enclosingBlock = Namespace or block receiving the generated declarations.
///   langEntity = `LanguageBlock` entity being expanded.
///   pegSource = UTF-8 PEG grammar source text.
///   origin = Source file path and base offset/line/column for diagnostics and `AT-Source`.
///
/// Returns: True on normal completion (even when grammar diagnostics were reported), or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import doir.core.syntax.parser;
/// static import doir.frontend;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// immutable parsed = doir.core.parse.parse(store, strings, positions, "language \"peg\" { start <- [a-z]+ !. }\n", doir.core.parse.Placement.init, doir.core.syntax.parser.LanguageMode.record).get;
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable langEntity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsed.root).related[0];
/// assert(expandPegBlock(evaluation, parsed.root, langEntity, "start <- [a-z]+ !.\n", doir.frontend.SourceOrigin("mini.peg")));
/// assert(fp.dynarray.size(evaluation.diagnostics) == 0);
/// assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsed.root).related) > 4);
/// ---
bool expandPegBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId enclosingBlock, ecrs.registry.EntityId langEntity, const(char)[] pegSource, doir.frontend.SourceOrigin origin) @trusted {
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null) return false;
	const meta = pegMetaCompiled();
	if (meta is null) return doir.core.evaluation.report(evaluation, langEntity, diagnose.Kind.error, "I-Language: failed to initialize built-in PEG meta-grammar", "internal libparse error");

	auto cstStore = ecrs.context.create();
	scope(exit) ecrs.context.free(cstStore);
	auto options = doir.frontend.scaledParseOptions(pegSource.length, pegMetaAdvisor());
	immutable parsed = parse.vm.parseInto(*meta, cstStore, pegSource, meta.startRule, options);
	if (parsed.allocationFailed || parsed.root == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return false;
	}
	if (parsed.errorCount > 0)
		return reportPegParseErrors(evaluation, cstStore, parsed.root, pegSource, origin, langEntity);

	fp.dynarray.DynamicArray!SpanEntry ruleSpans;
	fp.dynarray.DynamicArray!SpanEntry fixitSpans;
	scope(exit) {
		foreach (i; 0 .. fp.dynarray.size(ruleSpans)) fp.string.free(ruleSpans[i].name);
		fp.dynarray.free(ruleSpans);
		fp.dynarray.free(fixitSpans);
	}
	collectPegSourceSpans(*meta, cstStore, parsed.root, ruleSpans, fixitSpans);

	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);
	auto loaded = parse.peg.lowerPegCst(grammar, *meta, cstStore, parsed.root);
	scope(exit) parse.peg.free(loaded);
	if (!loaded.ok) {
		immutable anchor = makeDiagnosticAnchor(evaluation, pegSource, origin, loaded.errorOffset, loaded.errorOffset + 1, langEntity);
		const message = fp.string.size(loaded.errorMessage) > 0 ? fp.string.slice(loaded.errorMessage) : "I-Language: invalid PEG grammar";
		return doir.core.evaluation.report(evaluation, anchor, diagnose.Kind.error, message, "fix the PEG rule definition near this position");
	}

	auto compiled = parse.grammar.compileGrammar(grammar);
	scope(exit) parse.grammar.free(compiled);
	if (!reportGrammarDiagnostics(evaluation, grammar, compiled, ruleSpans, pegSource, origin, langEntity)) return false;
	if (!compiled.ok) return true;

	immutable fixitStatus = verifyAndReportFixits(evaluation, grammar, compiled, fixitSpans, pegSource, origin, langEntity);
	if (fixitStatus == FixitCheckStatus.refused) return false;
	if (fixitStatus == FixitCheckStatus.invalid) return true;

	fp.string.String generated;
	scope(exit) fp.string.free(generated);
	if (!generatePegDoirModule(grammar, ruleSpans, pegSource, origin, generated)) {
		evaluation.refused = true;
		return false;
	}

	const entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, enclosingBlock).related);
	immutable at = fp.algorithms.find(entries, langEntity);
	if (at == fp.pointer.notFound) return false;
	immutable genParsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, fp.string.slice(generated), placementBefore(evaluation, enclosingBlock, at), doir.core.syntax.parser.LanguageMode.record);
	if (genParsed.isNull) {
		evaluation.refused = true;
		return false;
	}
	if (genParsed.get.errors > 0) {
		return doir.core.evaluation.report(evaluation, langEntity, diagnose.Kind.error, "I-Language: syntax error inside inline PEG `@action` body", "check the DOIR statements inside your inline `{ ... }` grammar action");
	}
	if (!spliceParsedRootBefore(evaluation, genParsed.get.root, enclosingBlock, at)) {
		evaluation.refused = true;
		return false;
	}
	attachGrammarMetadataAttribute(evaluation, enclosingBlock);
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Validates clean grammar expansion, left-recursion error anchoring, static lint warning, and failing `@fixit` detection.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);

	immutable badLr = doir.core.parse.parse(store, strings, positions, "language \"peg\" { expr <- expr '+' '1' / '1' }\n", doir.core.parse.Placement.init, doir.core.syntax.parser.LanguageMode.record).get;
	auto evalLr = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evalLr);
	immutable lrLang = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, badLr.root).related[0];
	assert(expandPegBlock(evalLr, badLr.root, lrLang, "expr <- expr '+' '1' / '1'\n", doir.frontend.SourceOrigin("lr.peg")), "left recursion handled cleanly");
	assert(fp.dynarray.size(evalLr.diagnostics) >= 1, "left recursion produced a diagnostic");
	assert(evalLr.diagnostics[0].kind == diagnose.Kind.error, "left recursion reported as error");

	immutable badFix = doir.core.parse.parse(store, strings, positions, "language \"peg\" { start <- 'ok' }\n", doir.core.parse.Placement.init, doir.core.syntax.parser.LanguageMode.record).get;
	auto evalFix = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evalFix);
	immutable fixLang = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, badFix.root).related[0];
	assert(expandPegBlock(evalFix, badFix.root, fixLang, "start <- 'ok' !.\n@fixit(B1) {\n\tbad: \"ok\"\n\tgood: \"ok\"\n\tmessage: \"broken\"\n\ttitle: \"Fix\"\n}\n", doir.frontend.SourceOrigin("fix.peg")), "bad fixit handled cleanly");
	assert(fp.dynarray.size(evalFix.diagnostics) >= 1, "bad @fixit produced a diagnostic");
	assert(evalFix.diagnostics[0].kind == diagnose.Kind.error, "bad @fixit reported as error");

	immutable lintWarn = doir.core.parse.parse(store, strings, positions, "language \"peg\" { start <- 'a' / 'ab' }\n", doir.core.parse.Placement.init, doir.core.syntax.parser.LanguageMode.record).get;
	auto evalWarn = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evalWarn);
	immutable warnLang = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, lintWarn.root).related[0];
	assert(expandPegBlock(evalWarn, lintWarn.root, warnLang, "start <- 'a' / 'ab'\n", doir.frontend.SourceOrigin("warn.peg")), "prefix shadowing lint handled cleanly");
	assert(fp.dynarray.size(evalWarn.diagnostics) >= 1, "prefix shadowing produced a diagnostic");
	assert(evalWarn.diagnostics[0].kind == diagnose.Kind.warning, "prefix shadowing surfaced as warning");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, lintWarn.root).related) > 4, "grammar with lint warning still emits bindings");
}
