/// The DOIR language server (`roadmap.md` Phase 3), `doir lsp`: one server for every editor, speaking LSP over a pair of file descriptors.
/// It keeps each open document as a file in the store, commits each edit with `doir.source.commitEdit`, so a keystroke costs in proportion to the block it is in, and publishes the file's diagnostics once a burst of edits has been drained.
/// Each request beyond the lifecycle and document sync is answered by a module of `doir.lsp.features`.
///
/// Positions are UTF-8 when the client offers it, as Neovim does, since the store counts bytes, and UTF-16 otherwise, the only encoding VS Code speaks (`doir.lsp.positions`).
///
/// Examples:
/// ---
/// static import fp.io;
/// static import bc.jsonrpc;
/// auto input = fp.io.createPipe().get, output = fp.io.createPipe().get;
/// assert(bc.jsonrpc.send(input.writing, `{"jsonrpc":"2.0","id":0,"method":"initialize","params":{}}`));
/// assert(bc.jsonrpc.send(input.writing, `{"jsonrpc":"2.0","id":1,"method":"shutdown"}`));
/// assert(bc.jsonrpc.send(input.writing, `{"jsonrpc":"2.0","method":"exit"}`));
/// assert(run(input.reading, output.writing) == 0);
/// assert(fp.io.close(input.reading));
/// assert(fp.io.close(input.writing));
/// assert(fp.io.close(output.reading));
/// assert(fp.io.close(output.writing));
/// ---
module doir.lsp.server;

static import bc.http.message;
static import bc.json;
static import bc.jsonrpc;
static import bc.threadpool;
static import diagnose;
static import doir.build;
static import doir.components.source;
static import doir.core.diagnostics;
static import doir.core.strings;
static import doir.frontend;
static import doir.lsp.features.actions;
static import doir.lsp.features.codelens;
static import doir.lsp.features.completion;
static import doir.lsp.features.definition;
static import doir.lsp.features.folding;
static import doir.lsp.features.formatting;
static import doir.lsp.features.highlights;
static import doir.lsp.features.hover;
static import doir.lsp.features.inlay;
static import doir.lsp.features.references;
static import doir.lsp.features.selection;
static import doir.lsp.features.semantic;
static import doir.lsp.features.signature;
static import doir.lsp.features.symbols;
static import doir.lsp.features.typedefinition;
static import doir.lsp.features.workspace;
static import doir.lsp.positions;
static import doir.lsp.semantics;
static import doir.lsp.session;
static import doir.lsp.tokens;
static import doir.parser;
static import doir.query;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.rope;
static import fp.string;
static import fp.string.ascii;
static import parse.cst;
static import parse.editor;
static import parse.vm;

@nogc nothrow:


// --- documents ---------------------------------------------------------------

// Percent-decoded path for a `file` URI (without host/query/fragment), or decoded URI otherwise; null on empty or refusal.
private fp.string.String pathOf(const(char)[] uri) {
	auto url = bc.http.message.parseUrl(uri);
	if (url.isNull || !fp.string.ascii.equalIgnoringCase(url.get.scheme, "file")) return bc.http.message.percentDecoded(uri).get(fp.string.String.init);
	auto path = url.get.target;
	immutable query = fp.string.find(path, '?');
	if (query != fp.pointer.notFound) path = path[0 .. query];
	assert(fp.string.startsWith(path, '/'), "a file URL whose path is not absolute");
	return bc.http.message.percentDecoded(path).get(fp.string.String.init);
}


// --- diagnostics -------------------------------------------------------------

// The byte offset of a libdiagnose position, 1-based with column 0 meaning the line's end.
private size_t offsetOf(const fp.rope.Rope text, diagnose.LineColumn at) {
	immutable total = fp.rope.size(text);
	if (at.line == 0) return 0;
	immutable start = fp.rope.lineStart(text, at.line - 1);
	if (start == fp.pointer.notFound) return total;
	if (at.column == 0) return fp.rope.lineEnd(text, start);
	immutable offset = start + at.column - 1;
	return offset > total ? total : offset;
}

// Resolved byte span and file name for either a line/column or byte-range libdiagnose Location.
private struct LocationSpan {
	const(char)[] file;
	size_t start;
	size_t end;
}

private LocationSpan locationSpan(const fp.rope.Rope text, const diagnose.Location location) {
	if (location.kind == diagnose.LocationKind.byteRange) {
		immutable total = fp.rope.size(text);
		immutable start = location.byteRange.startByte <= total ? location.byteRange.startByte : total;
		immutable end = location.byteRange.endByte <= total ? location.byteRange.endByte : total;
		return LocationSpan(location.byteRange.file, start, end >= start ? end : start);
	}
	immutable start = offsetOf(text, location.lineColumn.start);
	immutable end = location.lineColumn.end.line ? offsetOf(text, location.lineColumn.end) : start;
	return LocationSpan(location.lineColumn.file, start, end >= start ? end : start);
}

// Finds an opened document by its store file path, or null if not open.
private doir.lsp.session.Opened* openedByPath(ref doir.lsp.session.Session session, const(char)[] path) {
	foreach (ref item; fp.dynarray.slice(session.opened)) {
		const itemPath = doir.core.strings.text(*session.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*session.engine.store, item.file).path);
		if (itemPath == path) return &item;
	}
	return null;
}

// Emits `textDocument/publishDiagnostics` for `o` from `manager` (or an empty list if `o` is closed).
private void sendDiagnostics(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, ref const diagnose.Manager manager) {
	const text = doir.source.textOf(*session.engine, opened.file);
	bc.json.Document message;
	auto root = bc.json.setObject(message);
	bc.json.set(root, "jsonrpc", "2.0");
	bc.json.set(root, "method", "textDocument/publishDiagnostics");
	auto parameters = bc.json.setObject(root, "params");
	bc.json.set(parameters, "uri", fp.string.slice(opened.uri));
	if (opened.open) bc.json.set(parameters, "version", opened.version_);
	auto diagnostics = bc.json.setArray(parameters, "diagnostics");
	if (opened.open) {
		const path = doir.core.strings.text(*session.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*session.engine.store, opened.file).path);
		foreach (ref doc; fp.dynarray.slice(manager.diagnostics)) {
			const primary = locationSpan(text, doc.location);
			if (primary.file != path) continue;
			const messageText = fp.string.slice(doc.message);
			auto annotations = fp.dynarray.slice(doc.annotations);
			auto diagnostic = bc.json.appendObject(diagnostics);
			doir.lsp.session.range(session, bc.json.setObject(diagnostic, "range"), text, primary.start, primary.end);
			bc.json.set(diagnostic, "severity", doc.kind == diagnose.Kind.error ? 1 : doc.kind == diagnose.Kind.warning ? 2 : doc.kind == diagnose.Kind.note ? 3 : 4);
			bc.json.set(diagnostic, "source", "doir");
			if (doc.code.length) bc.json.set(diagnostic, "code", doc.code);
			else if (auto tag = doir.core.diagnostics.ruleCode(messageText)) bc.json.set(diagnostic, "code", tag);
			immutable hasHint = annotations.length && !annotations[0].message.isNull;
			const hint = hasHint ? fp.string.slice(annotations[0].message) : null;
			const note = fp.string.slice(doc.note);
			immutable hasExtra = hint !is null || note.length > 0;
			immutable hasBoth = hint !is null && note.length > 0;
			auto full = hasExtra ? fp.string.joined(messageText, "\n", hint is null ? note : hint, hasBoth ? "\n" : "", hint is null ? "" : note).get(fp.string.String.init) : fp.string.String.init;
			scope(exit) fp.string.free(full);
			bc.json.set(diagnostic, "message", !full.isNull ? fp.string.slice(full) : messageText);
			if (fp.dynarray.size(doc.fixes)) {
				auto fixes = bc.json.setArray(bc.json.setObject(diagnostic, "data"), "fixes");
				foreach (ref fileEntity; fp.dynarray.slice(doc.fixes)) {
					auto fix = bc.json.appendObject(fixes);
					bc.json.set(fix, "title", fp.string.slice(fileEntity.title));
					if (fileEntity.preferred) bc.json.set(fix, "isPreferred", true);
					const fixRange = locationSpan(text, fileEntity.range);
					doir.lsp.session.range(session, bc.json.setObject(fix, "range"), text, fixRange.start, fixRange.end);
					bc.json.set(fix, "newText", fp.string.slice(fileEntity.replacement));
				}
			}
			if (annotations.length > 1) {
				auto related = bc.json.setArray(diagnostic, "relatedInformation");
				foreach (ref annotation; annotations[1 .. $]) {
					const annFile = annotation.range.kind == diagnose.LocationKind.byteRange ? annotation.range.byteRange.file : annotation.range.lineColumn.file;
					auto targetDoc = annFile.length ? openedByPath(session, annFile) : &opened;
					if (targetDoc is null) continue;
					const targetText = doir.source.textOf(*session.engine, targetDoc.file);
					const annSpan = locationSpan(targetText, annotation.range);
					auto information = bc.json.appendObject(related);
					auto location = bc.json.setObject(information, "location");
					bc.json.set(location, "uri", fp.string.slice(targetDoc.uri));
					doir.lsp.session.range(session, bc.json.setObject(location, "range"), targetText, annSpan.start, annSpan.end);
					bc.json.set(information, "message", fp.string.slice(annotation.message));
				}
			}
		}
	}
	doir.lsp.session.send(session, message);
}

// Collects syntax (via `libparse` for foreign documents or `doir.source` for `.doir`) and semantic diagnostics for one open document.
private void collectDocumentDiagnostics(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, ref diagnose.Manager manager) {
	if (!opened.open) return;
	session.engine.refused = false;
	const prelude = doir.build.Prelude(session.prelude, session.moduleRoot, null, session.builtinOverlay);
	if (opened.foreign) {
		const path = doir.core.strings.text(*session.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*session.engine.store, opened.file).path);
		if (opened.hasCst && !parse.editor.populateDiagnoseManager(manager, path, opened.cstStore, opened.cstRoot))
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory gathering foreign diagnostics\n");
		if (session.workspace !is null) {
			if (!doir.lsp.semantics.checkForeignDocument(*session.workspace, *session.engine, *session.strings, prelude, opened.file, &manager))
				cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory checking a foreign document\n");
			else opened.foreignLowered = true;
		}
		return;
	}
	if (!doir.source.reportSyntaxErrors(*session.engine, opened.file, manager))
		cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory gathering diagnostics\n");
	if (session.workspace !is null) {
		if (!doir.lsp.semantics.checkDocument(*session.workspace, *session.engine, *session.strings, prelude, opened.file, manager))
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory checking a document\n");
	}
}

// Publishes diagnostics for every stale open document in one shared check pass so multi-document bursts do not drop diagnostics.
private void publishStale(ref doir.lsp.session.Session session) {
	bool anyStale = false;
	foreach (ref opened; fp.dynarray.slice(session.opened)) {
		if (opened.stale) {
			anyStale = true;
			break;
		}
	}
	if (!anyStale) return;
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	session.engine.diagnostics = &manager;
	scope(exit) session.engine.diagnostics = null;
	foreach (ref opened; fp.dynarray.slice(session.opened))
		if (opened.stale) collectDocumentDiagnostics(session, opened, manager);
	foreach (ref opened; fp.dynarray.slice(session.opened)) {
		if (!opened.stale) continue;
		opened.stale = false;
		sendDiagnostics(session, opened, manager);
	}
}

// Publishes diagnostics for one document (clears them when `!o.open`).
private void publish(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened) {
	opened.stale = false;
	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	if (opened.open) {
		session.engine.diagnostics = &manager;
		scope(exit) session.engine.diagnostics = null;
		collectDocumentDiagnostics(session, opened, manager);
	}
	sendDiagnostics(session, opened, manager);
}


// --- handlers ----------------------------------------------------------------

private void initialize(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	session.initialized = true;
	doir.lsp.features.formatting.readFormatSettings(session, parameters["initializationOptions"]["format"]);
	foreach (offered; bc.json.elements(parameters["capabilities"]["general"]["positionEncodings"]))
		if (bc.json.view(offered) == "utf-8") session.encoding = doir.lsp.positions.Encoding.utf8;
	bc.json.Document doc;
	auto result = bc.json.setObject(doir.lsp.session.response(doc, id), "result");
	auto capabilities = bc.json.setObject(result, "capabilities");
	bc.json.set(capabilities, "positionEncoding", session.encoding == doir.lsp.positions.Encoding.utf8 ? "utf-8" : "utf-16");
	auto sync = bc.json.setObject(capabilities, "textDocumentSync");
	bc.json.set(sync, "openClose", true);
	bc.json.set(sync, "change", 2); // incremental
	auto semantic = bc.json.setObject(capabilities, "semanticTokensProvider");
	auto legend = bc.json.setObject(semantic, "legend");
	auto types = bc.json.setArray(legend, "tokenTypes");
	bc.json.appendAll(types, doir.lsp.tokens.typeNames[]);
	auto modifiers = bc.json.setArray(legend, "tokenModifiers");
	bc.json.appendAll(modifiers, doir.lsp.tokens.modifierNames[]);
	bc.json.set(semantic, "full", true);
	bc.json.set(semantic, "range", true);
	bc.json.set(capabilities, "documentSymbolProvider", true);
	bc.json.set(capabilities, "foldingRangeProvider", true);
	bc.json.set(capabilities, "definitionProvider", true);
	bc.json.set(capabilities, "hoverProvider", true);
	bc.json.set(capabilities, "selectionRangeProvider", true);
	auto signature = bc.json.setArray(bc.json.setObject(capabilities, "signatureHelpProvider"), "triggerCharacters");
	bc.json.append(signature, "(");
	bc.json.append(signature, ",");
	bc.json.set(capabilities, "documentFormattingProvider", true);
	bc.json.set(capabilities, "documentRangeFormattingProvider", true);
	bc.json.set(bc.json.setObject(capabilities, "documentOnTypeFormattingProvider"), "firstTriggerCharacter", "}");
	bc.json.append(bc.json.setArray(bc.json.setObject(capabilities, "completionProvider"), "triggerCharacters"), ".");
	bc.json.set(capabilities, "inlayHintProvider", true);
	bc.json.set(capabilities, "documentHighlightProvider", true);
	bc.json.set(capabilities, "referencesProvider", true);
	bc.json.set(bc.json.setObject(capabilities, "renameProvider"), "prepareProvider", true);
	bc.json.set(capabilities, "typeDefinitionProvider", true);
	bc.json.set(capabilities, "workspaceSymbolProvider", true);
	bc.json.set(capabilities, "codeActionProvider", true);
	bc.json.set(bc.json.setObject(capabilities, "codeLensProvider"), "resolveProvider", false);
	bc.json.set(bc.json.setObject(result, "serverInfo"), "name", "doir");
	doir.lsp.session.send(session, doc);
}

// Marks `opened` as a foreign document when `path` matches a registered `I-Language` extension.
private void configureForeignDocument(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, const(char)[] path) {
	if (!doir.build.isForeignSourcePath(path) || session.workspace is null || session.prelude.length == 0) return;
	const prelude = doir.build.Prelude(session.prelude, session.moduleRoot, null, session.builtinOverlay);
	if (!doir.lsp.semantics.ensureSharedBase(*session.workspace, *session.engine, *session.strings, prelude)) return;
	auto entry = doir.frontend.findFrontendForPath(session.workspace.base.frontends, path);
	if (entry is null) return;
	const copied = fp.string.clone(fp.string.slice(entry.name));
	if (copied.isNull) return;
	fp.string.free(opened.frontendName);
	opened.frontendName = cast(fp.string.String) copied.get;
	opened.foreign = true;
}

// Replaces `opened`'s text and reparses its isolated `libparse` CST from scratch; false on allocation refusal.
private bool commitForeignWhole(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, const(char)[] text) @trusted {
	auto made = fp.rope.create(text);
	if (made.isNull) return false;
	auto rope = made.get;
	made.nullify();
	const path = doir.core.strings.text(*session.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*session.engine.store, opened.file).path);
	if (!ecrs.context.setComponent!(doir.components.source.SourceText)(*session.engine.store, opened.file, doir.components.source.SourceText(path, rope))) {
		fp.rope.free(rope);
		return false;
	}
	opened.foreignLowered = false;
	auto entry = doir.lsp.session.frontendEntryOf(session, opened);
	if (entry is null || (entry.kind != doir.frontend.FrontendKind.peg && entry.kind != doir.frontend.FrontendKind.builtinPeg) || !doir.frontend.ensureCompiled(*entry)) return true;
	if (opened.hasCst) {
		ecrs.context.free(opened.cstStore);
		opened.cstRoot = ecrs.registry.invalidEntity;
		opened.hasCst = false;
	}
	opened.cstStore = ecrs.context.create();
	auto options = doir.frontend.scaledParseOptions(text.length, doir.frontend.advisorOf(*entry));
	immutable parsed = parse.vm.parseInto(entry.compiledGrammar, opened.cstStore, text, entry.compiledGrammar.startRule, options);
	if (parsed.allocationFailed || parsed.root == ecrs.registry.invalidEntity) {
		ecrs.context.free(opened.cstStore);
		opened.cstStore = ecrs.context.Context.init;
		return false;
	}
	opened.cstRoot = parsed.root;
	opened.hasCst = true;
	return true;
}

// Applies an incremental byte-range edit to a foreign document's rope and `libparse` CST via `parse.vm.parseIncremental`.
private bool commitForeignEdit(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, size_t start, size_t end, const(char)[] replacement) @trusted {
	const oldRope = doir.source.textOf(*session.engine, opened.file);
	auto made = fp.rope.edit(oldRope, start, end, replacement);
	if (made.isNull) return false;
	auto rope = made.get;
	made.nullify();
	const path = doir.core.strings.text(*session.strings, ecrs.context.getComponent!(doir.components.source.SourceFile)(*session.engine.store, opened.file).path);
	if (!ecrs.context.setComponent!(doir.components.source.SourceText)(*session.engine.store, opened.file, doir.components.source.SourceText(path, rope))) {
		fp.rope.free(rope);
		return false;
	}
	opened.foreignLowered = false;
	auto entry = doir.lsp.session.frontendEntryOf(session, opened);
	if (entry is null || (entry.kind != doir.frontend.FrontendKind.peg && entry.kind != doir.frontend.FrontendKind.builtinPeg) || !doir.frontend.ensureCompiled(*entry)) return true;
	const newRope = doir.source.textOf(*session.engine, opened.file);
	if (opened.hasCst && opened.cstRoot != ecrs.registry.invalidEntity) {
		auto options = doir.frontend.scaledParseOptions(fp.rope.size(newRope), doir.frontend.advisorOf(*entry));
		immutable inc = parse.vm.parseIncremental(entry.compiledGrammar, opened.cstStore, opened.cstRoot, parse.cst.SourceEdit(start, end, replacement), options);
		if (!inc.allocationFailed && inc.root != ecrs.registry.invalidEntity) {
			opened.cstRoot = inc.root;
			return true;
		}
	}
	auto whole = fp.rope.text(newRope, 0, fp.rope.size(newRope));
	if (whole.isNull && fp.rope.size(newRope) != 0) return false;
	scope(exit) if (!whole.isNull) fp.string.free(whole.get);
	return commitForeignWhole(session, opened, whole.isNull ? "" : fp.string.slice(whole.get));
}

// Commits `text` whole as `o`'s new contents; false on refusal.
private bool commitWhole(ref doir.lsp.session.Session session, ref doir.lsp.session.Opened opened, const(char)[] text) {
	if (opened.foreign) {
		if (commitForeignWhole(session, opened, text)) return true;
		cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory committing a foreign document; it keeps its previous text\n");
		return false;
	}
	if (doir.source.commit(*session.engine, *session.strings, opened.file, text, doir.parser.LanguageMode.record) != fp.pointer.allocationRefused) return true;
	cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory committing a document; it keeps its previous text\n");
	return false;
}

private void didOpen(ref doir.lsp.session.Session session, bc.json.Value parameters) {
	auto document = parameters["textDocument"];
	auto decodedUri = bc.json.decode(document["uri"]), decodedText = bc.json.decode(document["text"]);
	auto uri = decodedUri.get(fp.string.String.init);
	auto text = decodedText.get(fp.string.String.init);
	scope(exit) fp.string.free(text);
	if (decodedUri.isNull || decodedText.isNull || uri.isNull) {
		fp.string.free(uri);
		cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory, or no URI, opening a document\n");
		return;
	}
	auto opened = doir.lsp.session.find(session, fp.string.slice(uri));
	bool added = false;
	if (opened !is null) fp.string.free(uri);
	else {
		auto path = pathOf(fp.string.slice(uri));
		scope(exit) fp.string.free(path);
		immutable file = path.isNull ? ecrs.registry.invalidEntity : doir.source.addFile(*session.engine, *session.strings, fp.string.slice(path));
		if (file == ecrs.registry.invalidEntity) {
			fp.string.free(uri);
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory opening a document\n");
			return;
		}
		if (!fp.dynarray.pushBack(session.opened, doir.lsp.session.Opened(uri, file))) {
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory opening a document\n");
			return;
		}
		opened = &session.opened[fp.dynarray.size(session.opened) - 1];
		configureForeignDocument(session, *opened, fp.string.slice(path));
		added = true;
	}
	immutable wasOpen = opened.open;
	immutable wasStale = opened.stale;
	immutable oldVersion = opened.version_;
	opened.open = opened.stale = true;
	opened.version_ = bc.json.integer(document["version"]).get(0);
	if (!commitWhole(session, *opened, fp.string.slice(text))) {
		if (added) {
			doir.lsp.session.freeOpened(*opened);
			cast(void) fp.dynarray.removeLast(session.opened);
		} else {
			opened.open = wasOpen;
			opened.stale = wasStale;
			opened.version_ = oldVersion;
		}
	}
}

private void didChange(ref doir.lsp.session.Session session, bc.json.Value parameters) {
	auto document = parameters["textDocument"];
	auto opened = doir.lsp.session.findJsonUri(session, document["uri"]);
	if (opened is null || !opened.open) {
		cast(void) fp.io.print(fp.io.Console.error, "doir lsp: a change to a document that is not open\n");
		return;
	}
	opened.version_ = bc.json.integer(document["version"]).get(opened.version_);
	opened.stale = true;
	foreach (change; bc.json.elements(parameters["contentChanges"])) {
		auto decoded = bc.json.decode(change["text"]);
		auto text = decoded.get(fp.string.String.init);
		scope(exit) fp.string.free(text);
		if (decoded.isNull) {
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory reading a change; the document is out of step until it is reopened\n");
			return;
		}
		auto range = change["range"];
		if (!bc.json.exists(range)) {
			cast(void) commitWhole(session, *opened, fp.string.slice(text));
			continue;
		}
		const current = doir.source.textOf(*session.engine, opened.file);
		size_t[2] at;
		static immutable string[2] ends = ["start", "end"];
		foreach (k, end; ends) {
			auto pos = range[end];
			immutable rawLine = bc.json.integer(pos["line"]).get(0);
			immutable rawChar = bc.json.integer(pos["character"]).get(0);
			at[k] = doir.lsp.positions.offsetOf(current, session.encoding, rawLine < 0 ? 0 : cast(size_t) rawLine, rawChar < 0 ? 0 : cast(size_t) rawChar);
		}
		if (at[1] < at[0]) at[1] = at[0];
		if (opened.foreign) {
			if (!commitForeignEdit(session, *opened, at[0], at[1], fp.string.slice(text)))
				cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory committing a foreign change; the document keeps its previous text\n");
		} else if (doir.source.commitEdit(*session.engine, *session.strings, opened.file, at[0], at[1], fp.string.slice(text), doir.parser.LanguageMode.record) == fp.pointer.allocationRefused)
			cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory committing a change; the document keeps its previous text\n");
	}
}

private void didClose(ref doir.lsp.session.Session session, bc.json.Value parameters) {
	auto opened = doir.lsp.session.findJsonUri(session, parameters["textDocument"]["uri"]);
	if (opened is null) return;
	opened.open = false;
	// A closed document's diagnostics are cleared: the client shows only open ones.
	publish(session, *opened);
}

// Ensures a foreign document's lowered DOIR AST is up to date before semantic LSP queries run on it.
private void ensureForeignLowered(ref doir.lsp.session.Session session, bc.json.Value parameters) {
	if (session.workspace is null || session.prelude.length == 0) return;
	auto opened = doir.lsp.session.findJsonUri(session, parameters["textDocument"]["uri"]);
	if (opened is null || !opened.open || !opened.foreign || opened.foreignLowered) return;
	const prelude = doir.build.Prelude(session.prelude, session.moduleRoot, null, session.builtinOverlay);
	if (doir.lsp.semantics.checkForeignDocument(*session.workspace, *session.engine, *session.strings, prelude, opened.file, null))
		opened.foreignLowered = true;
}

// Dispatches an LSP feature request; returns false if `method` is not a feature method.
private bool dispatchFeature(ref doir.lsp.session.Session session, const(char)[] method, bc.json.Value parameters, bc.json.Value id) {
	switch (method) {
		case "textDocument/semanticTokens/full":
			doir.lsp.features.semantic.semanticTokens(session, parameters, id, doir.lsp.features.semantic.TokenScope.full);
			return true;
		case "textDocument/semanticTokens/range":
			doir.lsp.features.semantic.semanticTokens(session, parameters, id, doir.lsp.features.semantic.TokenScope.range);
			return true;
		case "textDocument/documentSymbol":
			doir.lsp.features.symbols.documentSymbol(session, parameters, id);
			return true;
		case "textDocument/foldingRange":
			doir.lsp.features.folding.foldingRange(session, parameters, id);
			return true;
		case "textDocument/definition":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.definition.definition(session, parameters, id);
			return true;
		case "textDocument/typeDefinition":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.typedefinition.typeDefinition(session, parameters, id);
			return true;
		case "textDocument/hover":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.hover.hover(session, parameters, id);
			return true;
		case "textDocument/selectionRange":
			doir.lsp.features.selection.selectionRange(session, parameters, id);
			return true;
		case "textDocument/signatureHelp":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.signature.signatureHelp(session, parameters, id);
			return true;
		case "textDocument/completion":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.completion.completion(session, parameters, id);
			return true;
		case "textDocument/documentHighlight":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.highlights.documentHighlight(session, parameters, id);
			return true;
		case "textDocument/references":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.references.references(session, parameters, id);
			return true;
		case "textDocument/prepareRename":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.references.prepareRename(session, parameters, id);
			return true;
		case "textDocument/rename":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.references.rename(session, parameters, id);
			return true;
		case "workspace/symbol":
			doir.lsp.features.workspace.workspaceSymbol(session, parameters, id);
			return true;
		case "textDocument/codeAction":
			doir.lsp.features.actions.codeAction(session, parameters, id);
			return true;
		case "textDocument/codeLens":
			doir.lsp.features.codelens.codeLens(session, parameters, id);
			return true;
		case "textDocument/inlayHint":
			ensureForeignLowered(session, parameters);
			doir.lsp.features.inlay.inlayHint(session, parameters, id);
			return true;
		case "textDocument/formatting", "textDocument/rangeFormatting", "textDocument/onTypeFormatting":
			doir.lsp.features.formatting.formatting(session, parameters, id);
			return true;
		default: return false;
	}
}

// Handles one message; returns true when the client asks to exit.
private bool handle(ref doir.lsp.session.Session session, const(char)[] message) {
	session.lines = doir.lsp.positions.LineCache.init;
	session.refused = session.engine.refused = false;
	auto parsed = bc.json.parse(message);
	scope(exit) bc.json.free(parsed.document);
	if (parsed.error.kind != bc.json.Status.ok) {
		if (parsed.error.kind != bc.json.Status.outOfMemory) doir.lsp.session.respondError(session, bc.json.Value.init, -32_700, "the message is not JSON");
		else cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory parsing a message\n");
		return false;
	}
	auto request = bc.json.root(parsed.document);
	const method = bc.json.view(request["method"]);
	auto id = request["id"], parameters = request["params"];
	if (method == "exit") return true;
	if (session.shutdown) {
		if (bc.json.exists(id)) doir.lsp.session.respondError(session, id, -32_600, "the DOIR server is shutting down");
		return false;
	}
	if (!session.initialized && method != "initialize") {
		if (bc.json.exists(id)) doir.lsp.session.respondError(session, id, -32_002, "the DOIR server is not initialized; send initialize first");
		return false;
	}
	switch (method) {
		case "initialize":
			initialize(session, parameters, id);
			break;
		case "initialized", "$/cancelRequest": break;
		case "shutdown":
			session.shutdown = true;
			doir.lsp.session.respondNull(session, id);
			break;
		case "textDocument/didOpen":
			didOpen(session, parameters);
			break;
		case "textDocument/didChange":
			didChange(session, parameters);
			break;
		case "textDocument/didClose":
			didClose(session, parameters);
			break;
		case "workspace/didChangeConfiguration":
			doir.lsp.features.formatting.readFormatSettings(session, parameters["settings"]["doir"]["format"]);
			break;
		default:
			if (!dispatchFeature(session, method, parameters, id) && bc.json.exists(id))
				doir.lsp.session.respondError(session, id, -32_601, "the DOIR server does not handle this method");
	}
	return false;
}


// --- running -----------------------------------------------------------------

/// Serves LSP: reads messages from `input` and writes responses and notifications to `output` until the client sends `exit` or `input` ends.
/// It keeps its own store, and skims large files on a thread pool if one can be started.
///
/// Returns 0 if the client asked to shut down before it exited, 1 otherwise, as LSP's `exit` asks.
///
/// Params:
///   input = Input `input`.
///   output = Input `output`.
///   prelude = Where `builtin.doir`, `std/standard.doir`, and `reference/` are, so hover can build a document; null builds nothing.
///   moduleRoot = Optional root directory for mirrored `.bin.doir` cache lookup; null disables cache writes.
///   builtinOverlay = Optional user `builtin.doir` overlay path; null disables user overlay.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import fp.io;
/// auto input = fp.io.createPipe().get, output = fp.io.createPipe().get;
/// assert(fp.io.close(input.writing));
/// assert(run(input.reading, output.writing) == 1); // input ended without a shutdown
/// assert(fp.io.close(input.reading));
/// assert(fp.io.close(output.reading));
/// assert(fp.io.close(output.writing));
/// ---
int run(fp.io.Descriptor input, fp.io.Descriptor output, const(char)[] prelude = null, const(char)[] moduleRoot = null, const(char)[] builtinOverlay = null) {
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = doir.query.create(store);
	scope(exit) doir.query.free(engine);
	// Opening a file need not wait for the reverse edges; they are built once its first diagnostics are out.
	engine.edgesMissing = true;
	engine.workers = bc.threadpool.create();
	scope(exit) bc.threadpool.free(engine.workers);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	engine.strings = &strings;
	doir.lsp.semantics.Workspace workspace;
	scope(exit) doir.lsp.semantics.free(workspace);
	auto session = doir.lsp.session.Session(&engine, &strings, output);
	session.prelude = prelude;
	session.moduleRoot = moduleRoot;
	session.builtinOverlay = builtinOverlay;
	session.workspace = &workspace;
	scope(exit) {
		doir.lsp.session.freeImported(session);
		foreach (ref opened; fp.dynarray.slice(session.opened)) doir.lsp.session.freeOpened(opened);
		fp.dynarray.free(session.opened);
	}

	auto reader = bc.jsonrpc.Reader(input);
	scope(exit) bc.jsonrpc.free(reader);
	for (;;) {
		auto message = bc.jsonrpc.next(reader);
		if (message is null) break;
		if (handle(session, message)) return session.shutdown ? 0 : 1;
		// A burst of edits is drained before any diagnostics go out, so typing commits each keystroke but publishes once.
		if (!bc.jsonrpc.buffered(reader)) publishStale(session);
		if (engine.edgesMissing && !bc.jsonrpc.buffered(reader) && !doir.query.buildDependents(engine)) cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory building reverse dependency edges; edits re-check by walking dependencies\n");
	}
	return session.shutdown ? 0 : 1;
}


@system unittest { // a `file` URI's path is percent-decoded without its host, query or fragment; any other URI is its own path
	static import fp.testing;
	static immutable string[2][8] paths = [["file:///a%20b%2Fc.doir", "/a b/c.doir"], ["file:///odd%2g%2", "/odd%2g%2"], ["untitled:x", "untitled:x"], ["file:///%41%62", "/Ab"], ["FILE://localhost/t.doir?v=2#top", "/t.doir"], ["file:///C:/a%3Fb.doir", "/C:/a?b.doir"], ["file://", "file://"], ["untitled:a%20b", "untitled:a b"]];
	foreach (pair; paths) {
		auto path = pathOf(pair[0]);
		scope(exit) fp.string.free(path);
		assert(fp.string.slice(path) == pair[1], "fp.string.slice(path) == pair[1]");
	}
	assert(pathOf("").isNull, "pathOf(\"\").isNull");
	auto previous = fp.testing.limitAllocations(0);
	const refused = pathOf("file:///x");
	fp.testing.restoreAllocator(previous);
	assert(refused.isNull, "refused.isNull");
}

@system unittest { // under any refused allocation, every message either succeeds, returns an internal error, or stays silent, preserving document text
	static import fp.testing;
	static immutable sample = "// a comment\nmath : namespace = {\n\tpi : f64 = 3.14 // the circle constant\n\ttwice : (x: f64) -> f64\n\tuse : f64 = pi\n\tdoubled : f64 = twice(twice(pi))\n\tx : f64 = 1\n\ty : f64 = x\n}\nx : f64 = 2\nouter : f64 = math.pi\n"
		~ "point : type = { px : f64 ; }\np : point = 1\npp : f64 = p\nexport s : string = \"text\" <\"gen.doir\":1:1>\ntwice_t : type = (x: f64) -> f64\nagain : twice_t\nh : unknown_t\nr : f64 = again(math.twice(math.pi), math.x, x)\nq : f64 = h(x, x)\n"
		~ "f : () -> void = {\n\tv : f64 = 1\n\tw : f64 = v\n\t_ : _ = std.return(w)\n}\n";
	enum request(string method, string parameters) = `{"jsonrpc":"2.0","id":2,"method":"` ~ method ~ `","params":` ~ parameters ~ `}`;
	enum at(string line, string character) = `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":` ~ line ~ `,"character":` ~ character ~ `}}`;
	enum whole = `{"textDocument":{"uri":"file:///t.doir"},"range":{"start":{"line":0,"character":0},"end":{"line":26,"character":0}},"options":{"tabSize":4,"insertSpaces":false}}`;
	static struct Step {
		string message;
		string uri; // a document whose text the message may change, or null
		string after; // that text once it has
		string before = null; // its text before, for a document that is not `sample`
		string shows = null; // what the answer contains, when the step tests it
	}
	enum diagnosed(string data) = `{"textDocument":{"uri":"file:///t.doir"},"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"context":{"diagnostics":[{"range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"message":"m"` ~ data ~ `}]}}`;
	static immutable Step[] steps = [
		Step(request!("textDocument/semanticTokens/full", `{"textDocument":{"uri":"file:///t.doir"}}`)),
		Step(request!("textDocument/semanticTokens/range", `{"textDocument":{"uri":"file:///t.doir"},"range":{"start":{"line":2,"character":0},"end":{"line":15,"character":0}}}`)),
		Step(request!("textDocument/documentSymbol", `{"textDocument":{"uri":"file:///t.doir"}}`)),
		Step(request!("textDocument/foldingRange", `{"textDocument":{"uri":"file:///t.doir"}}`)),
		Step(request!("textDocument/definition", at!("4", "13"))),
		Step(request!("textDocument/typeDefinition", at!("13", "11"))),
		Step(request!("textDocument/hover", at!("4", "13"))),
		Step(request!("textDocument/hover", at!("2", "13"))), // a number names nothing
		Step(request!("textDocument/selectionRange", `{"textDocument":{"uri":"file:///t.doir"},"positions":[{"line":4,"character":13}]}`)),
		Step(request!("textDocument/signatureHelp", at!("18", "37"))), // after a closed call, through a function type alias
		Step(request!("textDocument/signatureHelp", at!("19", "12"))), // a function type that does not resolve
		Step(request!("textDocument/completion", at!("7", "12"))), // `x` both inside math and at the root
		Step(request!("textDocument/completion", at!("12", "6"))), // `po`, a type
		Step(request!("textDocument/documentHighlight", at!("22", "11"))), // inside a function's block
		Step(request!("workspace/symbol", `{"query":"PI"}`)),
		Step(request!("textDocument/inlayHint", whole)), // a nested call, and arguments past the parameters
		Step(request!("textDocument/formatting", whole)),
		Step(request!("textDocument/rangeFormatting", whole)),
		Step(`{"jsonrpc":"2.0","method":"workspace/didChangeConfiguration","params":{"settings":{"doir":{"format":{"semicolons":"kept","braces":"sameLine"}}}}}`),
		Step(request!("textDocument/hover", `{"textDocument":{"uri":"file:///none.doir"},"position":{"line":0,"character":0}}`)), // not open
		Step(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///a%20b.doir","version":1,"text":"x : T = 1\n"}}}`, "file:///a%20b.doir", "x : T = 1\n", ""),
		Step(`{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":"file:///t.doir","version":2,"text":"y : T = 2\n"}}}`, "file:///t.doir", "y : T = 2\n"),
		Step(`{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///t.doir","version":2},"contentChanges":[{"text":"z : T = 3\n"}]}}`, "file:///t.doir", "z : T = 3\n"),
		Step(`{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///t.doir","version":3},"contentChanges":[{"range":{"start":{"line":9,"character":10},"end":{"line":9,"character":11}},"text":"5"}]}}`, "file:///t.doir",
			"// a comment\nmath : namespace = {\n\tpi : f64 = 3.14 // the circle constant\n\ttwice : (x: f64) -> f64\n\tuse : f64 = pi\n\tdoubled : f64 = twice(twice(pi))\n\tx : f64 = 1\n\ty : f64 = x\n}\nx : f64 = 5\nouter : f64 = math.pi\n"
			~ "point : type = { px : f64 ; }\np : point = 1\npp : f64 = p\nexport s : string = \"text\" <\"gen.doir\":1:1>\ntwice_t : type = (x: f64) -> f64\nagain : twice_t\nh : unknown_t\nr : f64 = again(math.twice(math.pi), math.x, x)\nq : f64 = h(x, x)\n"
			~ "f : () -> void = {\n\tv : f64 = 1\n\tw : f64 = v\n\t_ : _ = std.return(w)\n}\n"),
		Step(request!("textDocument/codeAction", diagnosed!(`,"data":{"fixes":[{"title":"Insert","range":{"start":{"line":0,"character":2},"end":{"line":0,"character":2}},"newText":"="},{"title":"Torn"}]}`)), null, null, null, `"result":[{"title":"Insert","kind":"quickfix","diagnostics":`), // a fix missing its edit is skipped
		Step(request!("textDocument/codeAction", diagnosed!(``)), null, null, null, `"result":[]`), // a diagnostic with no fixes, as a check's
		Step(request!("textDocument/codeLens", `{"textDocument":{"uri":"file:///t.doir"}}`), null, null, null, `"result":[]`),
		Step(`{"jsonrpc":"2.0","method":"textDocument/didChange","params":{"textDocument":{"uri":"file:///none.doir","version":1},"contentChanges":[{"text":"x\n"}]}}`),
		Step(`{"jsonrpc":"2.0","method":"textDocument/didClose","params":{"textDocument":{"uri":"file:///t.doir"}}}`),
		Step(`{not json`),
		Step(request!("textDocument/unknown", `{}`)),
		Step(request!("shutdown", `null`)),
	];

	// The handlers log each refusal; the test sends what they log to a scratch file while it makes them.
	auto log = fp.testing.openScratchFile().get;
	scope(exit) fp.testing.free(log);

	// What a step sent, joined, until the sentinel response to id 1 that the test sends after it.
	static fp.string.String sent(ref doir.lsp.session.Fixture fileEntity) {
		fileEntity.session.refused = fileEntity.engine.refused = false;
		doir.lsp.session.respondNull(fileEntity.session, doir.lsp.session.id(fileEntity));
		fp.string.String joined;
		for (;;) {
			const messageText = doir.lsp.session.message(fileEntity);
			if (messageText == `{"jsonrpc":"2.0","id":1,"result":null}`) return joined;
			assert(fp.string.append(joined, messageText, '\n'), "fp.string.append(joined, m, '\\n')");
		}
	}
	static bool textIs(ref doir.lsp.session.Fixture fileEntity, string uri, string text) {
		auto opened = doir.lsp.session.find(fileEntity.session, uri);
		return opened !is null && fp.rope.equal(doir.source.textOf(fileEntity.engine, opened.file), text);
	}

	foreach (step; steps) {
		doir.lsp.session.Fixture clean;
		scope(exit) doir.lsp.session.free(clean);
		assert(doir.lsp.session.open(clean, sample), "doir.lsp.session.open(clean, sample)");
		auto quiet = fp.testing.redirect(fp.io.Console.error, log.descriptor).get;
		cast(void) handle(clean.session, step.message);
		fp.testing.restore(quiet);
		auto expected = sent(clean);
		scope(exit) fp.string.free(expected);
		assert(step.uri is null || textIs(clean, step.uri, step.after), "step.uri is null || textIs(clean, step.uri, step.after)");
		assert(step.shows is null || fp.string.contains(fp.string.slice(expected), step.shows, 0), "step.shows is null || fp.string.contains(fp.string.slice(...");
		for (size_t budget = 0;; ++budget) {
			doir.lsp.session.Fixture fileEntity;
			scope(exit) doir.lsp.session.free(fileEntity);
			assert(doir.lsp.session.open(fileEntity, sample), "doir.lsp.session.open(f, sample)");
			quiet = fp.testing.redirect(fp.io.Console.error, log.descriptor).get;
			auto allocator = fp.testing.limitAllocations(budget);
			cast(void) handle(fileEntity.session, step.message);
			fp.testing.restoreAllocator(allocator);
			fp.testing.restore(quiet);
			auto got = sent(fileEntity);
			scope(exit) fp.string.free(got);
			immutable same = fp.string.slice(got) == fp.string.slice(expected);
			immutable changed = step.uri is null || textIs(fileEntity, step.uri, step.after);
			if (same && changed) break;
			assert(same || fp.string.size(got) == 0 || fp.string.contains(fp.string.slice(got), `"code":-32603`, 0), "same || fp.string.size(got) == 0 || fp.string.contains(fp...");
			assert(changed || doir.lsp.session.find(fileEntity.session, step.uri) is null || textIs(fileEntity, step.uri, step.before is null ? sample : step.before), "changed || doir.lsp.session.find(f.s, step.uri) is null |...");
		}
	}
}

@system unittest { // a syntax error's fixes go out in its diagnostic's `data`, for `codeAction` to read back; a diagnostic without fixes has no `data`
	static immutable string[2][3] published = [
		["f : (a: T\n", `"data":{"fixes":[{"title":"Insert ` ~ "`)`" ~ `","isPreferred":true,"range":{"start":{"line":1,"character":0},"end":{"line":1,"character":0}},"newText":")"}]}`],
		["x : T = \n", `"message":"syntax error, the file ends where the value after ` ~ "`=`" ~ ` should be`],
		["f : T = 5;;\n", `"data":{"fixes":[{"title":"Remove ` ~ "`;`" ~ `","isPreferred":true,"range":{"start":{"line":0,"character":10},"end":{"line":0,"character":11}},"newText":""}]}`], // a removal's empty replacement is not a refusal
	];
	foreach (pair; published) {
		doir.lsp.session.Fixture fileEntity;
		scope(exit) doir.lsp.session.free(fileEntity);
		assert(doir.lsp.session.open(fileEntity, pair[0]), "doir.lsp.session.open(f, pair[0])");
		publish(fileEntity.session, *doir.lsp.session.find(fileEntity.session, "file:///t.doir"));
		const messageText = doir.lsp.session.message(fileEntity);
		assert(fp.string.contains(messageText, pair[1], 0), "fp.string.contains(m, pair[1], 0)");
		assert(fp.string.contains(messageText, `"data"`, 0) == (pair[0][0] == 'f'), "fp.string.contains(m, `\"data\"`, 0) == (pair[0][0] == 'f')");
	}
}

@system unittest { // the test fixture: set up under a refused allocation it reports failure and still frees; a handler reads its params and answers its id
	static import fp.testing;
	for (size_t budget = 0;; ++budget) {
		doir.lsp.session.Fixture fileEntity;
		scope(exit) doir.lsp.session.free(fileEntity);
		auto allocator = fp.testing.limitAllocations(budget);
		immutable opened = doir.lsp.session.open(fileEntity, "x : T = 1\ny : T = x\n");
		fp.testing.restoreAllocator(allocator);
		if (!opened) continue;
		assert(!doir.lsp.session.parse(fileEntity, "{"), "!doir.lsp.session.parse(f, \"{\")");
		assert(doir.lsp.session.parse(fileEntity, `{"textDocument":{"uri":"file:///t.doir"},"position":{"line":1,"character":8}}`), "doir.lsp.session.parse(f, `{\"textDocument\":{\"uri\":\"file:/...");
		doir.lsp.features.definition.definition(fileEntity.session, doir.lsp.session.parameters(fileEntity), doir.lsp.session.id(fileEntity));
		assert(doir.lsp.session.responds(fileEntity, `"range":{"start":{"line":0,"character":0}`), "doir.lsp.session.responds(f, `\"range\":{\"start\":{\"line\":0,...");
		doir.lsp.session.respondNull(fileEntity.session, doir.lsp.session.id(fileEntity));
		assert(!doir.lsp.session.responds(fileEntity, `"error"`), "!doir.lsp.session.responds(f, `\"error\"`)");
		break;
	}
}

@system unittest { // the server exits 0 when input ends after a shutdown, and 1 when it ends before one
	static immutable bool[2] shutdowns = [false, true];
	foreach (shutdown; shutdowns) {
		auto input = fp.io.createPipe().get, output = fp.io.createPipe().get;
		static immutable init_ = "Content-Length: 58\r\n\r\n{\"jsonrpc\":\"2.0\",\"id\":0,\"method\":\"initialize\",\"params\":{}}";
		static immutable message = "Content-Length: 46\r\n\r\n{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"shutdown\"}  ";
		if (shutdown) {
			assert(fp.io.writeAll(input.writing, init_), "fp.io.writeAll(input.writing, init_)");
			assert(fp.io.writeAll(input.writing, message), "fp.io.writeAll(input.writing, message)");
		}
		assert(fp.io.close(input.writing), "fp.io.close(input.writing)");
		assert(run(input.reading, output.writing) == (shutdown ? 0 : 1), "run(input.reading, output.writing) == (shutdown ? 0 : 1)");
		assert(fp.io.close(input.reading), "fp.io.close(input.reading)");
		assert(fp.io.close(output.reading), "fp.io.close(output.reading)");
		assert(fp.io.close(output.writing), "fp.io.close(output.writing)");
	}
}

@system unittest { // lifecycle errors (-32002 before initialize, -32600 after shutdown) and $/cancelRequest
	doir.lsp.session.Fixture fileEntity;
	scope(exit) doir.lsp.session.free(fileEntity);
	assert(doir.lsp.session.open(fileEntity, "x : T = 1\n"), "doir.lsp.session.open(f, \"x : T = 1\\n\")");
	fileEntity.session.initialized = false;
	assert(!handle(fileEntity.session, `{"jsonrpc":"2.0","id":1,"method":"textDocument/hover","params":{}}`), "did not exit");
	assert(fp.string.contains(doir.lsp.session.message(fileEntity), `-32002`, 0), "rejected before initialize");
	assert(!handle(fileEntity.session, `{"jsonrpc":"2.0","id":2,"method":"initialize","params":{}}`), "did not exit");
	assert(fileEntity.session.initialized, "f.s.initialized");
	assert(fp.string.contains(doir.lsp.session.message(fileEntity), `"capabilities"`, 0), "returned capabilities");
	assert(!handle(fileEntity.session, `{"jsonrpc":"2.0","method":"$/cancelRequest","params":{"id":99}}`), "did not exit");
	assert(!handle(fileEntity.session, `{"jsonrpc":"2.0","id":3,"method":"shutdown"}`), "did not exit");
	assert(fileEntity.session.shutdown, "f.s.shutdown");
	assert(fp.string.contains(doir.lsp.session.message(fileEntity), `"result":null`, 0), "returned null result");
	assert(!handle(fileEntity.session, `{"jsonrpc":"2.0","id":4,"method":"textDocument/hover","params":{}}`), "did not exit");
	assert(fp.string.contains(doir.lsp.session.message(fileEntity), `-32600`, 0), "rejected after shutdown");
}
