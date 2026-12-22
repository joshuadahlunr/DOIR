/// Pluggable foreign-language frontends (`I-Language`, `roadmap.md` Phase 15.6 Wave C): `libparse` ECRS CST bridge, lazy PEG/fix-it grammar compilation, `FrontendRegistry` (PEG, raw-byte, and C-API native hooks), and diagnostic forwarding.
/// Only Full `DOIR` (`P-Full`) links `libparse`; `DOIRcore` (`P-Core`) remains parser-generator-free and sees only the mirrored pinned Level-0 CST components (`AT-Core` IDs `24..28`).
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerPegFrontend(registry, "mini", "start <- [a-z]+ !.\n", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// assert(registerExtension(registry, ".mini", "mini", ecrs.registry.invalidEntity));
/// auto entry = findFrontendForPath(registry, "demo/test.mini");
/// assert(entry !is null);
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable parsed = parseIntoFrontendEcrs(*entry, store, strings, "hello", SourceOrigin("demo/test.mini"));
/// assert(parsed.ok);
/// assert(parsed.errorCount == 0);
/// assert(ecrs.context.hasComponent!(doir.core.components.types.SyntaxNode)(store, parsed.root));
/// assert(ecrs.context.hasComponent!(doir.core.components.types.SyntaxSource)(store, parsed.root));
/// ---
module doir.frontend;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import parse.cst;
static import parse.editor;
static import parse.fixit;
static import parse.grammar;
static import parse.peg;
static import parse.vm;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Compiled `libparse` grammar type re-exported for callers that avoid direct `parse.*` namespace imports.
alias CompiledGrammar = parse.grammar.CompiledGrammar;

/// Registration flavor of a pluggable `I-Language` frontend.
enum FrontendKind : ubyte {
	peg, /// Declarative `libparse` PEG/Pratt grammar paired with a pure-DOIR CST lowerer (`bind_peg_frontend`).
	builtinPeg, /// Built-in self-hosted `language "peg"` / `.peg` frontend generating typed ECRS CST bindings (`P-Full`).
	rawBytes, /// Raw UTF-8 pure-DOIR frontend emitting directly via `compiler.builder` (`bind_frontend`).
	nativeHost, /// Native C-API host frontend callback registered on `libdoir`.
}

/// Source file origin attached to a CST root (`AT-Source`, `I-Language`).
struct SourceOrigin {
	const(char)[] file; /// Source file path shown in diagnostics and DWARF.
	uint baseByteOffset = 0; /// Starting byte offset inside `file` (non-zero for embedded `language` blocks).
	uint baseLine = 1; /// 1-based starting line inside `file`.
	uint baseColumn = 1; /// 1-based starting column on `baseLine`.
}

/// Result of parsing a frontend document directly into DOIR's ECRS store.
struct FrontendParseResult {
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity; /// Created CST root entity, or `invalidEntity` on failure.
	size_t errorCount = 0; /// Number of syntax diagnostics recorded on `root`.
	bool ok = false; /// True when parsing and mirroring succeeded (even if syntax errors were recorded).
}

/// Host C-API frontend callback signature bridged from `doir.capi` (`I-Language`).
alias NativeFrontendCallback = int function(void* userData, void* hostContext, const(char)* source, size_t sourceLen, const(char)* filePath, uint baseByteOffset, uint baseLine, uint baseColumn, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId insertBefore) @nogc nothrow;

/// One registered `I-Language` frontend entry inside `FrontendRegistry`.
struct FrontendEntry {
	fp.string.String name; /// Registered language name (such as `"doirp"`); owned.
	FrontendKind kind = FrontendKind.peg; /// Dispatch mechanism.
	ecrs.registry.EntityId lowerFn = ecrs.registry.invalidEntity; /// Pure-DOIR lowering function entity (`peg` or `rawBytes`).
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity; /// Registration call site entity.
	fp.string.String pegSource; /// Declarative `.peg` source text for `FrontendKind.peg`; owned.
	parse.grammar.CompiledGrammar compiledGrammar; /// Lazily compiled `libparse` grammar; owned.
	parse.fixit.FixitTable fixitTable; /// Lazily compiled `@fixit` table; owned.
	fp.string.String compileError; /// Diagnostic detail when lazy grammar compilation failed; owned.
	bool grammarCompiled = false; /// True once `compiledGrammar` is ready.
	bool grammarFailed = false; /// True if lazy grammar compilation failed.
	bool hasFixits = false; /// True if `fixitTable` contains active fix-its.
	NativeFrontendCallback nativeCallback = null; /// Native C-API callback (`FrontendKind.nativeHost`).
	void* nativeUserData = null; /// Opaque user pointer forwarded to `nativeCallback`.
	ecrs.registry.EntityId formatterFn = ecrs.registry.invalidEntity; /// Optional pure-DOIR formatter (`bind_frontend_formatter`).
}

/// Mapping from a normalized file extension (including leading `.`) to a registered frontend name.
struct ExtensionBinding {
	fp.string.String extension; /// Lowercased extension with leading dot (such as `".doirp"`); owned.
	fp.string.String frontendName; /// Target language name; owned.
	ecrs.registry.EntityId site = ecrs.registry.invalidEntity; /// Registration call site entity.
}

/// Per-build or per-session registry of `I-Language` frontends and file-extension dispatches.
/// Release with `scope(exit) free(registry)`.
struct FrontendRegistry {
	fp.dynarray.DynamicArray!FrontendEntry frontends; /// Registered frontends in registration order; owned.
	fp.dynarray.DynamicArray!ExtensionBinding extensions; /// Registered file-extension bindings; owned.
}

/// Maximum CST nesting depth mirrored into Level-0 DOIR components.
enum size_t maxMirrorDepth = parse.cst.maxCstDepth;


// --- lifecycle ---------------------------------------------------------------

/// Releases all owned grammar tables, strings, and arrays inside `registry`.
///
/// Params:
///   registry = Frontend registry to free.
///
/// Examples:
/// ---
/// FrontendRegistry registry;
/// free(registry);
/// assert(registry.frontends.isNull);
/// ---
void free(ref FrontendRegistry registry) {
	foreach (ref entry; fp.dynarray.slice(registry.frontends))
		freeFrontendEntry(entry);
	fp.dynarray.free(registry.frontends);
	foreach (ref ext; fp.dynarray.slice(registry.extensions)) {
		fp.string.free(ext.extension);
		fp.string.free(ext.frontendName);
	}
	fp.dynarray.free(registry.extensions);
	registry = FrontendRegistry.init;
}

private void freeFrontendEntry(ref FrontendEntry entry) {
	fp.string.free(entry.name);
	fp.string.free(entry.pegSource);
	fp.string.free(entry.compileError);
	parse.grammar.free(entry.compiledGrammar);
	parse.fixit.free(entry.fixitTable);
	entry = FrontendEntry.init;
}


// --- registration and lookup -------------------------------------------------

/// Registers or replaces a declarative `libparse` PEG/Pratt frontend (`compiler.levels.bind_peg_frontend`, `I-Language`).
/// Grammar compilation is deferred until first use so inactive frontends registered in `builtin.doir` incur zero startup cost.
///
/// Params:
///   registry = Target frontend registry.
///   name = Language name matched by `language "name" { ... }` and `bind_frontend_extension`.
///   pegSource = UTF-8 `libparse` `.peg` grammar source (including optional `@fixit` and `@pratt` rules).
///   lowerFn = Pure-DOIR lowering function entity receiving `(cst_root, target_block, insert_before)`.
///   site = Registration call site entity.
///
/// Returns: True on success, or false on empty name or allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerPegFrontend(registry, "toy", "start <- 'ok' !.\n", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// assert(findFrontend(registry, "toy") !is null);
/// ---
bool registerPegFrontend(ref FrontendRegistry registry, const(char)[] name, const(char)[] pegSource, ecrs.registry.EntityId lowerFn, ecrs.registry.EntityId site) @trusted {
	if (name.length == 0 || pegSource.length == 0) return false;
	const nameOpt = fp.string.clone(name);
	if (nameOpt.isNull) return false;
	auto ownedName = cast(fp.string.String) nameOpt.get;
	const pegOpt = fp.string.clone(pegSource);
	if (pegOpt.isNull) {
		fp.string.free(ownedName);
		return false;
	}
	const ownedPeg = pegOpt.get;
	if (auto existing = findFrontend(registry, name)) {
		immutable savedFormatter = existing.formatterFn;
		freeFrontendEntry(*existing);
		existing.name = ownedName;
		existing.kind = FrontendKind.peg;
		existing.lowerFn = lowerFn;
		existing.site = site;
		existing.pegSource = cast(fp.string.String) ownedPeg;
		existing.formatterFn = savedFormatter;
		return true;
	}
	FrontendEntry entry;
	entry.name = ownedName;
	entry.kind = FrontendKind.peg;
	entry.lowerFn = lowerFn;
	entry.site = site;
	entry.pegSource = cast(fp.string.String) ownedPeg;
	return fp.dynarray.pushBack(registry.frontends, entry);
}

/// Registers the built-in `"peg"` frontend and `".peg"` file extension if not already overridden (`I-Language`, `P-Full`).
///
/// Params:
///   registry = Target frontend registry.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerBuiltinPegFrontend(registry));
/// assert(findFrontend(registry, "peg").kind == FrontendKind.builtinPeg);
/// assert(findExtensionLanguage(registry, "calc.peg") == "peg");
/// ---
bool registerBuiltinPegFrontend(ref FrontendRegistry registry) @trusted {
	if (findFrontend(registry, "peg") is null) {
		const nameOpt = fp.string.clone("peg");
		const pegOpt = fp.string.clone(parse.peg.canonicalPegGrammarSource);
		if (nameOpt.isNull || pegOpt.isNull) {
			if (!nameOpt.isNull) fp.string.free(cast(fp.string.String) nameOpt.get);
			if (!pegOpt.isNull) fp.string.free(cast(fp.string.String) pegOpt.get);
			return false;
		}
		FrontendEntry entry;
		entry.name = cast(fp.string.String) nameOpt.get;
		entry.kind = FrontendKind.builtinPeg;
		entry.pegSource = cast(fp.string.String) pegOpt.get;
		if (!fp.dynarray.pushBack(registry.frontends, entry)) {
			freeFrontendEntry(entry);
			return false;
		}
	}
	if (findExtensionLanguage(registry, "sample.peg").length == 0) {
		if (!registerExtension(registry, ".peg", "peg", ecrs.registry.invalidEntity)) return false;
	}
	return true;
}

/// Registers or replaces a raw-byte pure-DOIR frontend (`compiler.levels.bind_frontend`, `I-Language`).
///
/// Params:
///   registry = Target frontend registry.
///   name = Language name.
///   lowerFn = Pure-DOIR lowering function receiving `(source_bytes, byte_len, target_block, insert_before)`.
///   site = Registration call site entity.
///
/// Returns: True on success, or false on empty name or allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerRawFrontend(registry, "raw", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// assert(findFrontend(registry, "raw").kind == FrontendKind.rawBytes);
/// ---
bool registerRawFrontend(ref FrontendRegistry registry, const(char)[] name, ecrs.registry.EntityId lowerFn, ecrs.registry.EntityId site) @trusted {
	if (name.length == 0) return false;
	const nameOpt = fp.string.clone(name);
	if (nameOpt.isNull) return false;
	const ownedName = nameOpt.get;
	if (auto existing = findFrontend(registry, name)) {
		immutable savedFormatter = existing.formatterFn;
		freeFrontendEntry(*existing);
		existing.name = cast(fp.string.String) ownedName;
		existing.kind = FrontendKind.rawBytes;
		existing.lowerFn = lowerFn;
		existing.site = site;
		existing.formatterFn = savedFormatter;
		return true;
	}
	FrontendEntry entry;
	entry.name = cast(fp.string.String) ownedName;
	entry.kind = FrontendKind.rawBytes;
	entry.lowerFn = lowerFn;
	entry.site = site;
	return fp.dynarray.pushBack(registry.frontends, entry);
}

/// Registers or replaces a native host C-API frontend callback (`libdoir`, `I-Language`).
///
/// Params:
///   registry = Target frontend registry.
///   name = Language name.
///   callback = Native C-ABI callback emitting IR through `doir_builder_*`.
///   userData = Opaque pointer forwarded to `callback`.
///
/// Returns: True on success, or false on invalid arguments or allocation refusal.
///
/// Examples:
/// ---
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(!registerNativeFrontend(registry, "c", null, null));
/// ---
bool registerNativeFrontend(ref FrontendRegistry registry, const(char)[] name, NativeFrontendCallback callback, void* userData) @trusted {
	if (name.length == 0 || callback is null) return false;
	const nameOpt = fp.string.clone(name);
	if (nameOpt.isNull) return false;
	const ownedName = nameOpt.get;
	if (auto existing = findFrontend(registry, name)) {
		immutable savedFormatter = existing.formatterFn;
		freeFrontendEntry(*existing);
		existing.name = cast(fp.string.String) ownedName;
		existing.kind = FrontendKind.nativeHost;
		existing.nativeCallback = callback;
		existing.nativeUserData = userData;
		existing.formatterFn = savedFormatter;
		return true;
	}
	FrontendEntry entry;
	entry.name = cast(fp.string.String) ownedName;
	entry.kind = FrontendKind.nativeHost;
	entry.nativeCallback = callback;
	entry.nativeUserData = userData;
	return fp.dynarray.pushBack(registry.frontends, entry);
}

/// Associates file extension `extension` (with or without a leading `.`) with frontend `frontendName` (`compiler.levels.bind_frontend_extension`).
///
/// Params:
///   registry = Target frontend registry.
///   extension = File extension such as `".doirp"` or `"doirp"`.
///   frontendName = Registered language name.
///   site = Registration call site entity.
///
/// Returns: True on success, or false on empty input or allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerExtension(registry, "doirp", "doirp", ecrs.registry.invalidEntity));
/// assert(findExtensionLanguage(registry, "src/app.doirp") == "doirp");
/// ---
bool registerExtension(ref FrontendRegistry registry, const(char)[] extension, const(char)[] frontendName, ecrs.registry.EntityId site) @trusted {
	if (extension.length == 0 || frontendName.length == 0) return false;
	fp.string.String normalized;
	if (!normalizeExtension(extension, normalized)) return false;
	const targetOpt = fp.string.clone(frontendName);
	if (targetOpt.isNull) {
		fp.string.free(normalized);
		return false;
	}
	auto ownedTarget = cast(fp.string.String) targetOpt.get;
	const want = fp.string.slice(normalized);
	foreach (ref item; fp.dynarray.slice(registry.extensions)) {
		if (fp.string.slice(item.extension) != want) continue;
		fp.string.free(normalized);
		fp.string.free(item.frontendName);
		item.frontendName = ownedTarget;
		item.site = site;
		return true;
	}
	return fp.dynarray.pushBack(registry.extensions, ExtensionBinding(normalized, ownedTarget, site));
}

/// Associates optional formatting hook `formatterFn` with frontend `frontendName` (`compiler.levels.bind_frontend_formatter`).
///
/// Params:
///   registry = Target frontend registry.
///   frontendName = Language name to attach the formatter to.
///   formatterFn = Pure-DOIR formatting function entity.
///
/// Returns: True when `frontendName` exists and was updated, or false if unregistered.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(!registerFormatter(registry, "missing", ecrs.registry.invalidEntity));
/// ---
bool registerFormatter(ref FrontendRegistry registry, const(char)[] frontendName, ecrs.registry.EntityId formatterFn) @trusted {
	auto entry = findFrontend(registry, frontendName);
	if (entry is null) return false;
	entry.formatterFn = formatterFn;
	return true;
}

/// Finds a registered frontend by exact language `name`, or returns null.
///
/// Params:
///   registry = Registry to search.
///   name = Language name.
///
/// Returns: Pointer to the matching `FrontendEntry`, or null.
///
/// Examples:
/// ---
/// FrontendRegistry registry;
/// assert(findFrontend(registry, "none") is null);
/// ---
FrontendEntry* findFrontend(ref FrontendRegistry registry, const(char)[] name) @trusted {
	foreach (ref entry; fp.dynarray.slice(registry.frontends))
		if (fp.string.slice(entry.name) == name) return &entry;
	return null;
}

/// Returns the language name bound to `path`'s file extension, or empty slice if none matches.
///
/// Params:
///   registry = Registry to query.
///   path = Source file path or URI.
///
/// Returns: Borrowed language name slice, or null.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerExtension(registry, ".doirp", "doirp", ecrs.registry.invalidEntity));
/// assert(findExtensionLanguage(registry, "hello.DOIRP") == "doirp");
/// assert(findExtensionLanguage(registry, "hello.doir").length == 0);
/// ---
const(char)[] findExtensionLanguage(ref const FrontendRegistry registry, const(char)[] path) @trusted {
	const ext = pathExtension(path);
	if (ext.length == 0) return null;
	char[64] lowered;
	if (ext.length > lowered.length) return null;
	foreach (i, character; ext)
		lowered[i] = (character >= 'A' && character <= 'Z') ? cast(char) (character + 32) : character;
	const want = lowered[0 .. ext.length];
	foreach (ref binding; fp.dynarray.slice(registry.extensions))
		if (fp.string.slice(binding.extension) == want) return fp.string.slice(binding.frontendName);
	return null;
}

/// Resolves `path`'s file extension to its registered `FrontendEntry`, or returns null when unregistered.
///
/// Params:
///   registry = Registry to search.
///   path = Source file path or URI.
///
/// Returns: Pointer to the matching `FrontendEntry`, or null.
///
/// Examples:
/// ---
/// FrontendRegistry registry;
/// assert(findFrontendForPath(registry, "a.doir") is null);
/// ---
FrontendEntry* findFrontendForPath(ref FrontendRegistry registry, const(char)[] path) @trusted {
	const lang = findExtensionLanguage(registry, path);
	if (lang.length == 0) return null;
	return findFrontend(registry, lang);
}


// --- lazy PEG compilation and ECRS CST materialization -----------------------

/// Lazily parses and compiles `entry.pegSource` via `libparse` (`parse.peg` + `parse.grammar` + `parse.fixit`).
/// Automatically binds any `"RawString"` rule to `parse.grammar.matchMultiQuoteRawString` for exact multi-quote matching.
///
/// Params:
///   entry = PEG frontend entry to compile once.
///
/// Returns: True when `entry.compiledGrammar` is ready, or false on grammar error or allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerPegFrontend(registry, "ok", "start <- [0-9]+ !.\n", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// assert(ensureCompiled(*findFrontend(registry, "ok")));
/// ---
bool ensureCompiled(ref FrontendEntry entry) @trusted {
	if (entry.kind != FrontendKind.peg && entry.kind != FrontendKind.builtinPeg) return false;
	if (entry.grammarCompiled) return true;
	if (entry.grammarFailed) return false;

	parse.grammar.Grammar grammar;
	scope(exit) parse.grammar.free(grammar);
	auto loaded = parse.peg.parsePegInto(grammar, fp.string.slice(entry.pegSource));
	scope(exit) parse.peg.free(loaded);
	if (!loaded.ok) {
		entry.grammarFailed = true;
		entry.compileError = fp.string.clone(fp.string.slice(loaded.errorMessage)).get(fp.string.String.init);
		return false;
	}
	immutable rawRule = parse.grammar.findRule(grammar, "RawString");
	if (rawRule != parse.grammar.invalidRule && !exprUsesBackref(grammar, grammar.rules[rawRule].bodyExpr, 0)) {
		immutable hook = parse.grammar.registerLexicalHook(grammar, "raw_string", &matchFrontendRawString);
		if (hook == parse.grammar.noHook || !parse.grammar.bindRuleToHook(grammar, "RawString", hook)) {
			entry.grammarFailed = true;
			return false;
		}
	}
	entry.compiledGrammar = parse.grammar.compileGrammar(grammar);
	if (!entry.compiledGrammar.ok) {
		entry.grammarFailed = true;
		entry.compileError = fp.string.clone("failed to compile libparse grammar").get(fp.string.String.init);
		return false;
	}
	if (fp.dynarray.size(grammar.fixits.examples) > 0) {
		entry.fixitTable = parse.fixit.compileFixits(entry.compiledGrammar, grammar.fixits);
		entry.hasFixits = entry.fixitTable.ok;
	}
	entry.grammarCompiled = true;
	return true;
}

/// Returns the `parse.vm.RecoveryAdvisor` wired to `entry.fixitTable`, or an empty advisor when no fix-its exist.
///
/// Params:
///   entry = Compiled PEG frontend entry.
///
/// Returns: `parse.vm.RecoveryAdvisor` ready for `parse.vm.ParseOptions.advisor`.
///
/// Examples:
/// ---
/// FrontendEntry entry;
/// assert(advisorOf(entry).userData is null);
/// ---
parse.vm.RecoveryAdvisor advisorOf(ref FrontendEntry entry) @trusted {
	if (!entry.hasFixits) return parse.vm.RecoveryAdvisor.init;
	return parse.fixit.advisorFor(entry.fixitTable);
}

/// Parses `source` through `entry`'s `libparse` grammar directly into DOIR's ECRS `store` and mirrors pinned Level-0 CST components (`AT-Core` IDs `24..28`) plus `SyntaxSource` onto the same entities.
///
/// Params:
///   entry = Registered PEG frontend entry.
///   store = Target DOIR ECRS store.
///   strings = Interned string table for rule names, file paths, and diagnostics.
///   source = UTF-8 source text to parse.
///   origin = Source file path and base offset/line/column for `AT-Source`.
///
/// Returns: `FrontendParseResult` carrying the CST root entity, error count, and status.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerPegFrontend(registry, "num", "start <- [0-9]+ !.\n", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable parsed = parseIntoFrontendEcrs(*findFrontend(registry, "num"), store, strings, "42", SourceOrigin("a.num"));
/// assert(parsed.ok);
/// assert(parsed.errorCount == 0);
/// ---
FrontendParseResult parseIntoFrontendEcrs(ref FrontendEntry entry, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, const(char)[] source, SourceOrigin origin) @trusted {
	FrontendParseResult output;
	if (!ensureCompiled(entry)) return output;

	parse.vm.ParseOptions options = scaledParseOptions(source.length, advisorOf(entry));
	immutable parsed = parse.vm.parseInto(entry.compiledGrammar, store, source, entry.compiledGrammar.startRule, options);
	if (parsed.allocationFailed || parsed.root == ecrs.registry.invalidEntity) return output;
	if (!mirrorCstToCore(store, strings, entry.compiledGrammar, parsed.root, origin)) return output;
	output.root = parsed.root;
	output.errorCount = parsed.errorCount;
	output.ok = true;
	return output;
}

/// Incrementally reparses an existing CST rooted at `cstRoot` inside `store` via `parse.vm.parseIncremental` and updates mirrored Level-0 CST components (`AT-Core` IDs `24..28`).
///
/// Params:
///   entry = Registered PEG frontend entry.
///   store = Target ECRS store holding `cstRoot`.
///   strings = Interned string table.
///   cstRoot = Existing CST root entity; updated in place if a full reparse occurred.
///   edit = Byte-range edit applied to the previous document text.
///   origin = Source file origin.
///
/// Returns: `parse.vm.IncrementalResult` carrying incremental reuse statistics, updated root, and status.
///
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import parse.cst;
/// FrontendRegistry registry;
/// scope(exit) free(registry);
/// assert(registerPegFrontend(registry, "blk", "prog <- item* !.\n@braces\nitem <- '{' [a-z]+ '}'\n", ecrs.registry.invalidEntity, ecrs.registry.invalidEntity));
/// auto entry = findFrontend(registry, "blk");
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable parsed = parseIntoFrontendEcrs(*entry, store, strings, "{a}{b}", SourceOrigin("a.blk"));
/// assert(parsed.ok);
/// ecrs.registry.EntityId root = parsed.root;
/// immutable incremental = reparseIncrementalFrontendEcrs(*entry, store, strings, root, parse.cst.SourceEdit(1, 2, "xyz"), SourceOrigin("a.blk"));
/// assert(incremental.ok);
/// assert(!incremental.stats.fellBackToFull);
/// ---
parse.vm.IncrementalResult reparseIncrementalFrontendEcrs(ref FrontendEntry entry, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref ecrs.registry.EntityId cstRoot, parse.cst.SourceEdit edit, SourceOrigin origin) @trusted {
	parse.vm.IncrementalResult result;
	if (!ensureCompiled(entry) || cstRoot == ecrs.registry.invalidEntity) {
		result.allocationFailed = true;
		return result;
	}
	const prevSource = parse.cst.sourceOf(store, cstRoot);
	immutable approxLen = prevSource.length + edit.replacement.length;
	parse.vm.ParseOptions options = scaledParseOptions(approxLen, advisorOf(entry));
	result = parse.vm.parseIncremental(entry.compiledGrammar, store, cstRoot, edit, options);
	if (result.allocationFailed || result.root == ecrs.registry.invalidEntity) return result;
	cstRoot = result.root;
	if (!mirrorCstToCore(store, strings, entry.compiledGrammar, cstRoot, origin))
		result.allocationFailed = true;
	return result;
}

/// Mirrors `parse.cst` components rooted at `cstRoot` onto pinned DOIR Level-0 CST components (`AT-Core` IDs `24..28`), `SyntaxSource`, and rule `ast.Name` on the exact same entities.
///
/// Params:
///   store = ECRS store containing the `libparse` CST rooted at `cstRoot`.
///   strings = Interned string table for rule names, file path, source text, and diagnostic strings.
///   grammar = Compiled `libparse` grammar providing rule names.
///   cstRoot = Root CST entity inside `store`.
///   origin = Source file path and base offset/line/column.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.types;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import parse.grammar;
/// static import parse.peg;
/// static import parse.vm;
/// parse.grammar.Grammar grammar;
/// scope(exit) parse.grammar.free(grammar);
/// auto loaded = parse.peg.parsePegInto(grammar, "prog <- [a-z]+ !.\n");
/// scope(exit) parse.peg.free(loaded);
/// auto compiled = parse.grammar.compileGrammar(grammar);
/// scope(exit) parse.grammar.free(compiled);
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// immutable parsed = parse.vm.parseInto(compiled, store, "abc", compiled.startRule);
/// assert(mirrorCstToCore(store, strings, compiled, parsed.root, SourceOrigin("a.txt")));
/// assert(ecrs.context.hasComponent!(doir.core.components.types.SyntaxTokens)(store, parsed.root));
/// ---
bool mirrorCstToCore(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const parse.grammar.CompiledGrammar grammar, ecrs.registry.EntityId cstRoot, SourceOrigin origin) @trusted {
	if (cstRoot == ecrs.registry.invalidEntity) return false;
	const sourceText = parse.cst.sourceOf(store, cstRoot);
	immutable fileId = origin.file.length > 0 ? doir.core.strings.intern(strings, origin.file) : doir.core.strings.unnamed;
	immutable textId = doir.core.strings.intern(strings, sourceText);
	if (fileId == doir.core.strings.refused || textId == doir.core.strings.refused) return false;
	if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxSource)(store, cstRoot, doir.core.components.types.SyntaxSource(fileId, textId, origin.baseByteOffset, origin.baseLine, origin.baseColumn)))
		return false;
	if (!mirrorTokensToCore(store, cstRoot)) return false;
	if (!mirrorDiagnosticsToCore(store, strings, cstRoot)) return false;
	return mirrorNodeSubtree(store, strings, grammar, cstRoot, ecrs.registry.invalidEntity, 0);
}

/// Removes `cstRoot` and its `parse.cst` diagnostics and CST entities cleanly from `store`.
///
/// Params:
///   store = ECRS store holding `cstRoot`.
///   cstRoot = Root CST entity to remove.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// removeCstSubtree(store, ecrs.registry.invalidEntity);
/// ---
void removeCstSubtree(ref ecrs.context.Context store, ecrs.registry.EntityId cstRoot) @trusted {
	if (cstRoot == ecrs.registry.invalidEntity) return;
	parse.cst.clearDiagnostics(store, cstRoot);
	cast(void) parse.cst.removeSubtree(store, cstRoot);
}

// wrapper: bridges `doir.frontend` callers into `parse.editor.populateDiagnoseManager` without leaking `libparse` imports
/// Forwards every `parse.cst.DiagnosticInfo` (with `QuickFix`es) attached to `cstRoot` into `diagnose.Manager`.
///
/// Params:
///   store = ECRS store holding the CST.
///   cstRoot = CST root entity.
///   fileName = Display file path registered in `manager`.
///   manager = Target `libdiagnose` manager.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import diagnose;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// assert(forwardCstDiagnostics(store, ecrs.registry.invalidEntity, "a.doirp", manager));
/// ---
bool forwardCstDiagnostics(ref const ecrs.context.Context store, ecrs.registry.EntityId cstRoot, const(char)[] fileName, ref diagnose.Manager manager) @trusted {
	return parse.editor.populateDiagnoseManager(manager, fileName, store, cstRoot);
}

/// Reports every `parse.cst.DiagnosticInfo` attached to `cstRoot` into `evaluation.diagnostics`, anchored at `fallbackSite`.
///
/// Params:
///   evaluation = Active DOIR evaluation receiving syntax diagnostics.
///   cstRoot = CST root entity holding `DocumentDiagnostics`.
///   fallbackSite = Entity used as the diagnostic subject for location lookup.
///
/// Returns: Number of error diagnostics reported.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(reportCstDiagnosticsToEvaluation(evaluation, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity) == 0);
/// ---
size_t reportCstDiagnosticsToEvaluation(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId cstRoot, ecrs.registry.EntityId fallbackSite) @trusted {
	if (evaluation.store is null || cstRoot == ecrs.registry.invalidEntity) return 0;
	const diagEntities = parse.cst.diagnosticsOf(*evaluation.store, cstRoot);
	size_t reported = 0;
	foreach (entity; diagEntities) {
		const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(*evaluation.store, entity);
		if (info is null) continue;
		const headline = fp.string.size(info.message) > 0 ? fp.string.slice(info.message) : "syntax error";
		const expectedText = fp.string.size(info.expected) > 0 ? fp.string.slice(info.expected) : "check the syntax near this position";
		immutable kind = info.severity == parse.cst.DiagnosticSeverity.warning ? diagnose.Kind.warning : diagnose.Kind.error;
		cast(void) doir.core.evaluation.report(evaluation, fallbackSite, kind, headline, expectedText);
		if (kind == diagnose.Kind.error) ++reported;
	}
	return reported;
}

/// Computes `parse.vm.ParseOptions` with a step budget scaled to `sourceLength` so large files never trip the default limit.
///
/// Params:
///   sourceLength = UTF-8 byte length of the input source.
///   advisor = Optional failure-only fix-it advisor.
///
/// Returns: Configured `parse.vm.ParseOptions`.
///
/// Examples:
/// ---
/// static import parse.vm;
/// auto opts = scaledParseOptions(100, parse.vm.RecoveryAdvisor.init);
/// assert(opts.maxSteps >= parse.vm.defaultMaxSteps);
/// ---
parse.vm.ParseOptions scaledParseOptions(size_t sourceLength, parse.vm.RecoveryAdvisor advisor) {
	parse.vm.ParseOptions options;
	immutable scaled = sourceLength * 2048;
	options.maxSteps = scaled > parse.vm.defaultMaxSteps ? scaled : parse.vm.defaultMaxSteps;
	options.storageMode = parse.cst.CstStorageMode.compact;
	options.advisor = advisor;
	return options;
}


// --- helpers -----------------------------------------------------------------

private enum size_t maxRawCheckDepth = 64;

// bounded: depth is capped at `maxRawCheckDepth`
private bool exprUsesBackref(ref const parse.grammar.Grammar grammar, parse.grammar.ExprId exprId, size_t depth) @trusted {
	if (exprId == parse.grammar.invalidExpr || depth >= maxRawCheckDepth) return false;
	const node = grammar.expressions[exprId];
	if (node.kind == parse.grammar.ExprKind.capture || node.kind == parse.grammar.ExprKind.backref) return true;
	if (node.kind == parse.grammar.ExprKind.optional || node.kind == parse.grammar.ExprKind.zeroOrMore
		|| node.kind == parse.grammar.ExprKind.oneOrMore || node.kind == parse.grammar.ExprKind.andPredicate
		|| node.kind == parse.grammar.ExprKind.notPredicate || node.kind == parse.grammar.ExprKind.token
		|| node.kind == parse.grammar.ExprKind.contextScope || node.kind == parse.grammar.ExprKind.field)
		return exprUsesBackref(grammar, node.first, depth + 1);
	if (node.kind == parse.grammar.ExprKind.recover)
		return exprUsesBackref(grammar, node.first, depth + 1) || exprUsesBackref(grammar, node.third, depth + 1);
	if (node.kind == parse.grammar.ExprKind.sequence || node.kind == parse.grammar.ExprKind.choice) {
		foreach (i; 0 .. node.second)
			if (exprUsesBackref(grammar, grammar.children[node.first + i], depth + 1)) return true;
	}
	return false;
}

private parse.grammar.LexicalMatch matchFrontendRawString(const(char)[] source, size_t offset, void* userData) {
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

private bool normalizeExtension(const(char)[] raw, ref fp.string.String output) @trusted {
	if (raw.length == 0) return false;
	if (raw[0] != '.' && !fp.string.append(output, '.')) return false;
	foreach (character; raw) {
		immutable lowered = (character >= 'A' && character <= 'Z') ? cast(char) (character + 32) : character;
		if (!fp.string.append(output, lowered)) {
			fp.string.free(output);
			return false;
		}
	}
	return true;
}

private const(char)[] pathExtension(const(char)[] path) {
	size_t slash = 0;
	foreach (i, character; path)
		if (character == '/' || character == '\\') slash = i + 1;
	const base = path[slash .. $];
	size_t dot = base.length;
	for (size_t i = base.length; i > 0; --i) {
		if (base[i - 1] == '.') {
			dot = i - 1;
			break;
		}
	}
	if (dot >= base.length) return null;
	if (dot == 0 && (slash != 0 || base.length <= 1)) return null;
	return base[dot .. $];
}

private bool mirrorTokensToCore(ref ecrs.context.Context store, ecrs.registry.EntityId cstRoot) @trusted {
	const rawTokens = parse.cst.documentTokensOf(store, cstRoot);
	doir.core.components.types.SyntaxTokens coreTokens;
	if (rawTokens.length > 0) {
		if (fp.dynarray.growToSize(coreTokens.tokens, rawTokens.length) is null) return false;
		foreach (i, ref token; rawTokens) {
			coreTokens.tokens[i] = doir.core.components.types.SyntaxTokenEntry(
				token.startByte,
				token.byteLength,
				token.ruleId,
				token.tokenKind,
				cast(doir.core.components.types.SyntaxNodeKind) token.kind,
				token.flags,
			);
		}
	}
	if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxTokens)(store, cstRoot, coreTokens)) {
		coreTokens.finalize();
		return false;
	}
	return true;
}

private bool mirrorDiagnosticsToCore(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ecrs.registry.EntityId cstRoot) @trusted {
	const diagEntities = parse.cst.diagnosticsOf(store, cstRoot);
	foreach (entity; diagEntities) {
		const info = ecrs.context.findComponent!(parse.cst.DiagnosticInfo)(store, entity);
		if (info is null) continue;
		const target = ecrs.context.findComponent!(parse.cst.DiagnosticTarget)(store, entity);
		immutable targetNode = target !is null ? target.node : cstRoot;
		immutable codeId = fp.string.size(info.code) > 0 ? doir.core.strings.intern(strings, fp.string.slice(info.code)) : doir.core.strings.unnamed;
		immutable msgId = fp.string.size(info.message) > 0 ? doir.core.strings.intern(strings, fp.string.slice(info.message)) : doir.core.strings.unnamed;
		immutable expId = fp.string.size(info.expected) > 0 ? doir.core.strings.intern(strings, fp.string.slice(info.expected)) : doir.core.strings.unnamed;
		if (codeId == doir.core.strings.refused || msgId == doir.core.strings.refused || expId == doir.core.strings.refused) return false;
		auto mirrored = doir.core.components.types.SyntaxDiagnostic([targetNode], info.startByte, info.endByte, codeId, msgId, expId, info.failureLabel, cast(ubyte) info.severity);
		if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxDiagnostic)(store, entity, mirrored)) return false;
	}
	return true;
}

// bounded: depth is capped at `maxMirrorDepth`
private bool mirrorNodeSubtree(ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref const parse.grammar.CompiledGrammar grammar, ecrs.registry.EntityId currentNode, ecrs.registry.EntityId parent, size_t depth) @trusted {
	if (depth >= maxMirrorDepth) return true;
	const raw = ecrs.context.findComponent!(parse.cst.SyntaxNode)(store, currentNode);
	if (raw is null) return true;
	immutable mirroredNode = doir.core.components.types.SyntaxNode(
		raw.startByte,
		raw.byteLength,
		raw.firstToken,
		raw.tokenCount,
		raw.ruleId,
		raw.tokenKind,
		cast(doir.core.components.types.SyntaxNodeKind) raw.kind,
		raw.flags,
	);
	if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxNode)(store, currentNode, mirroredNode)) return false;
	if (parent != ecrs.registry.invalidEntity) {
		if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxParent)(store, currentNode, doir.core.components.types.SyntaxParent([parent])))
			return false;
	}
	if (raw.ruleId != parse.grammar.invalidRule && raw.ruleId < fp.dynarray.size(grammar.rules)) {
		const ruleName = fp.string.slice(grammar.rules[raw.ruleId].name);
		immutable nameId = doir.core.strings.intern(strings, ruleName);
		if (nameId == doir.core.strings.refused) return false;
		if (!ecrs.context.setComponent!(doir.core.components.ast.Name)(store, currentNode, doir.core.components.ast.Name(nameId))) return false;
	}
	const children = parse.cst.childrenOf(store, currentNode);
	if (children.length > 0) {
		doir.core.components.types.SyntaxChildren coreChildren;
		if (!fp.dynarray.concatenate(coreChildren.related, children)) {
			coreChildren.finalize();
			return false;
		}
		if (!ecrs.context.setComponent!(doir.core.components.types.SyntaxChildren)(store, currentNode, coreChildren)) {
			coreChildren.finalize();
			return false;
		}
		// Copy child IDs before recursing because adding components may move `parse.cst.Children` storage.
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) childList;
		scope(exit) fp.dynarray.free(childList);
		if (!fp.dynarray.concatenate(childList, children)) return false;
		foreach (child; fp.dynarray.slice(childList)) {
			immutable nextParent = currentNode;
			if (!mirrorNodeSubtree(store, strings, grammar, child, nextParent, depth + 1)) return false;
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Lazy PEG compilation, ECRS mirroring (`24..28` + `Name` + `SyntaxSource`), incremental reparsing, and `libdiagnose` forwarding work end-to-end on one ECRS store.
	static import doir.core.components.ast;
	static import doir.core.components.types;
	static import doir.core.evaluation;
	static import doir.core.ir_builder;
	FrontendRegistry registry;
	scope(exit) free(registry);
	static immutable string peg =
		"prog <- item* !.\n" ~
		"@top\n@braces\n" ~
		"item <- '{' ws word ws '}' ws\n" ~
		"word <- [a-z]+\n" ~
		"@skipped\nws <- [ \\t\\n]*\n";
	assert(registerPegFrontend(registry, "mini", peg, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity), "registerPegFrontend succeeds");
	assert(registerExtension(registry, "mini", "mini", ecrs.registry.invalidEntity), "registerExtension normalizes leading dot");
	auto entry = findFrontendForPath(registry, "dir/sample.MINI");
	assert(entry !is null, "extension lookup is case-insensitive");
	assert(!entry.grammarCompiled, "grammar compilation is lazy until first use");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	immutable parsed = parseIntoFrontendEcrs(*entry, store, strings, "{alpha}{beta}", SourceOrigin("dir/sample.mini", 10, 3, 5));
	assert(parsed.ok, "parseIntoFrontendEcrs succeeds");
	assert(entry.grammarCompiled, "first parse compiled grammar lazily");
	assert(parsed.errorCount == 0, "valid input parses with zero errors");

	auto eval = doir.core.evaluation.Evaluation(&store, &strings);
	scope(exit) doir.core.evaluation.free(eval);
	immutable firstItem = doir.core.ir_builder.syntaxChildAt(store, parsed.root, 0);
	assert(firstItem != ecrs.registry.invalidEntity, "Level-0 syntaxChildAt reads mirrored SyntaxChildren");
	const itemNode = ecrs.context.getComponent!(doir.core.components.types.SyntaxNode)(store, firstItem);
	immutable sliced = doir.core.ir_builder.syntaxText(eval, parsed.root, itemNode.startByte, itemNode.byteLength);
	assert(doir.core.strings.text(strings, sliced) == "{alpha}", "Level-0 syntaxText reads mirrored SyntaxSource");
	assert(doir.core.strings.text(strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(store, firstItem).value) == "item", "mirrored CST node carries rule Name");

	ecrs.registry.EntityId root = parsed.root;
	immutable incremental = reparseIncrementalFrontendEcrs(*entry, store, strings, root, parse.cst.SourceEdit(1, 6, "gamma"), SourceOrigin("dir/sample.mini", 10, 3, 5));
	assert(incremental.ok, "incremental reparse succeeds");
	assert(!incremental.stats.fellBackToFull, "incremental reparse stayed inside balanced braces");
	immutable updatedItem = doir.core.ir_builder.syntaxChildAt(store, root, 0);
	const updatedNode = ecrs.context.getComponent!(doir.core.components.types.SyntaxNode)(store, updatedItem);
	assert(doir.core.strings.text(strings, doir.core.ir_builder.syntaxText(eval, root, updatedNode.startByte, updatedNode.byteLength)) == "{gamma}", "mirrored SyntaxSource updated after incremental reparse");

	// Broken input records diagnostics in ECRS and forwards to libdiagnose.
	immutable badParsed = parseIntoFrontendEcrs(*entry, store, strings, "{123}", SourceOrigin("bad.mini"));
	assert(badParsed.ok, "broken input still produces a lossless CST");
	assert(badParsed.errorCount > 0, "broken input reports diagnostics");
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	assert(forwardCstDiagnostics(store, badParsed.root, "bad.mini", manager), "forwardCstDiagnostics populates libdiagnose");
	assert(diagnose.hasErrors(manager), "libdiagnose received syntax errors");
}
