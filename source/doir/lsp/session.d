/// What every handler of the DOIR language server (`doir.lsp.server`) shares: the session, its open documents, and writing responses with their positions in the client's encoding (`roadmap.md` Phase 3).
module doir.lsp.session;

static import bc.json;
static import bc.jsonrpc;
static import doir.components.source;
static import doir.core.imports;
static import doir.core.strings;
static import doir.format;
static import doir.frontend;
static import doir.lsp.positions;
static import doir.lsp.semantics;
static import doir.parser;
static import doir.query;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.rope;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- state -------------------------------------------------------------------

/// A document the client opened, by its URI, and the file it is in the store.
package(doir) struct Opened {
	fp.string.String uri; /// An fp string.
	ecrs.registry.EntityId file; ///
	long version_; ///
	bool open; /// Closed documents keep their file, so reopening one finds it.
	bool stale; /// Changed since its diagnostics were last published.
	bool foreign; /// True when the document is handled by a non-`.doir` `I-Language` frontend.
	bool foreignLowered; /// True once the current foreign text has been lowered into `file`'s `FileRoot`.
	fp.string.String frontendName; /// Registered frontend name for foreign documents; owned.
	ecrs.context.Context cstStore; /// Isolated ECRS store holding a foreign document's live `libparse` CST.
	ecrs.registry.EntityId cstRoot = ecrs.registry.invalidEntity; /// Live CST root inside `cstStore`.
	bool hasCst; /// True when `cstStore` was initialized and holds a live CST.
}

/// Releases owned strings and live `libparse` CST storage belonging to `opened`.
///
/// Params:
///   opened = Opened document entry to clean up.
///
/// Examples:
/// ---
/// Opened item;
/// freeOpened(item);
/// assert(!item.hasCst);
/// ---
package(doir) void freeOpened(ref Opened opened) @trusted {
	fp.string.free(opened.uri);
	fp.string.free(opened.frontendName);
	if (opened.hasCst) {
		ecrs.context.free(opened.cstStore);
		opened.cstStore = ecrs.context.Context.init;
		opened.cstRoot = ecrs.registry.invalidEntity;
		opened.hasCst = false;
	}
}

/// Returns the registered `FrontendEntry` for a foreign `opened` document, or null if not foreign or unavailable.
///
/// Params:
///   session = Active LSP session.
///   opened = Opened document entry.
///
/// Returns: Pointer to the matching `FrontendEntry`, or null.
///
/// Examples:
/// ---
/// Session session;
/// Opened item;
/// assert(frontendEntryOf(session, item) is null);
/// ---
package(doir) doir.frontend.FrontendEntry* frontendEntryOf(ref Session session, ref const Opened opened) @trusted {
	if (!opened.foreign || session.workspace is null || !session.workspace.opened) return null;
	const name = fp.string.slice(opened.frontendName);
	if (name.length == 0) return null;
	return doir.frontend.findFrontend(session.workspace.base.frontends, name);
}

/// Returns the compiled `libparse` grammar for `opened` (DOIR's singleton grammar or its registered PEG frontend), or null if none applies.
///
/// Params:
///   session = Active LSP session.
///   opened = Opened document entry.
///
/// Returns: Pointer to the active `parse.grammar.CompiledGrammar`, or null.
///
/// Examples:
/// ---
/// Session session;
/// Opened item;
/// assert(grammarOf(session, item) !is null);
/// ---
package(doir) const(doir.frontend.CompiledGrammar)* grammarOf(ref Session session, ref const Opened opened) @trusted {
	if (!opened.foreign) {
		const grammar = doir.parser.doirGrammar();
		return grammar is null ? null : &grammar.compiled;
	}
	auto entry = frontendEntryOf(session, opened);
	if (entry is null || !doir.frontend.ensureCompiled(*entry)) return null;
	return &entry.compiledGrammar;
}

/// A background imported `.doir` file loaded from disk into the server's store for cross-file navigation.
package(doir) struct ImportedFile {
	fp.string.String path; /// Normalized canonical file path; owned.
	fp.string.String uri; /// Synthesized `file://` URI for LSP locations; owned.
	ecrs.registry.EntityId file = ecrs.registry.invalidEntity; /// `SourceFile` entity in `Session.engine`.
	ulong textHash = 0; /// Content hash last committed from disk so edits on disk refresh automatically.
}

/// A source-less `.bin.doir` Tier 1 interface cached in the session for cross-file hover.
package(doir) struct LoadedBinary {
	fp.string.String path; /// Normalized canonical `.bin.doir` path; owned.
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity; /// Loaded Tier 1 module root entity in `Session.workspace`.
	ulong rawHash = 0; /// Byte hash of the `.bin.doir` file when loaded.
}

/// The server's state between messages.
package(doir) struct Session {
	doir.query.QueryEngine* engine; ///
	doir.core.strings.Strings* strings; ///
	fp.io.Descriptor output; /// Where messages to the client go.
	doir.lsp.positions.Encoding encoding = doir.lsp.positions.Encoding.utf16; ///
	doir.lsp.positions.LineCache lines; /// Reset before each message, since an edit may free the text it describes.
	fp.dynarray.DynamicArray!Opened opened; /// An fp dynarray.
	fp.dynarray.DynamicArray!ImportedFile imported; /// Background imported `.doir` files read from disk; owned.
	fp.dynarray.DynamicArray!LoadedBinary binaries; /// Source-less `.bin.doir` Tier 1 roots loaded on demand; owned.
	bool initialized; /// True after `initialize` has been handled.
	bool shutdown; /// True after `shutdown` has been handled.
	doir.format.Options format; /// From the client's `doir.format` settings.
	const(char)[] prelude; /// Where `builtin.doir`, `std/standard.doir`, and `reference/` are, for the builds hover makes (`doir.lsp.semantics`), borrowed; null for none.
	const(char)[] moduleRoot; /// Optional `--module-root` directory for mirrored `.bin.doir` caches, borrowed; null for none.
	const(char)[] builtinOverlay; /// Optional user `builtin.doir` overlay path, borrowed; null for none.
	doir.lsp.semantics.Workspace* workspace; /// Shared incremental semantic workspace over `engine`, borrowed; null for standalone builds.
	/// A lookup for the current message met a refused allocation, so its result may be incomplete; `send` answers an internal error instead.
	/// Cleared before each message with the engine's `refused`.
	bool refused;
}

/// Checks structural invariants of `session`.
///
/// Params:
///   session = LSP session to inspect.
///
/// Returns: True when `session` holds valid engine, string table, and opened document entries.
///
/// Examples:
/// ---
/// Session session;
/// assert(!validateInvariants(session));
/// ---
package(doir) bool validateInvariants(ref const Session session) @trusted {
	if (session.engine is null || session.strings is null) return false;
	if (!session.opened.isNull && !fp.dynarray.valid(session.opened)) return false;
	foreach (ref item; fp.dynarray.slice(session.opened)) {
		if (item.file == ecrs.registry.invalidEntity) return false;
		if (!item.uri.isNull && !fp.string.validateInvariants(item.uri)) return false;
	}
	return true;
}

// --- messages ----------------------------------------------------------------

// bounded: one call, since the error it sends instead has no `"result"`
/// Sends message `document` to the client and frees it; a message an edit could not finish, or the client cannot take, is logged and dropped.
/// A result built while a lookup was refused (`session.refused`, or the engine's `refused`) may be incomplete, so the request is answered with an internal error instead.
///
/// Examples:
/// ---
/// static import bc.json;
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// bc.json.Document document;
/// cast(void) bc.json.setObject(document);
/// send(fixture.session, document);
/// assert(responds(fixture, "{}"));
/// fixture.session.refused = true;
/// respondNull(fixture.session, id(fixture));
/// assert(responds(fixture, `"code":-32603`));
/// ---
package(doir) void send(ref Session session, ref bc.json.Document document) {
	scope(exit) bc.json.free(document);
	if (document.refused) cast(void) fp.io.print(fp.io.Console.error, "doir lsp: out of memory writing a message; it was dropped\n");
	else if ((session.refused || session.engine.refused) && bc.json.exists(bc.json.root(document)["result"])) {
		auto id = bc.json.root(document)["id"];
		bc.json.Document error;
		auto body = bc.json.setObject(response(error, id), "error");
		bc.json.set(body, "code", -32_603);
		bc.json.set(body, "message", "out of memory answering the request; close some documents, then send it again");
		send(session, error);
	} else if (!bc.jsonrpc.send(session.output, bc.json.json(document))) cast(void) fp.io.print(fp.io.Console.error, "doir lsp: cannot write to the client\n");
}

/// Makes `document` a response to the request `id`, `null` if it is missing, and returns it for the caller to set its `"result"` and `send` it.
///
/// Examples:
/// ---
/// static import bc.json;
/// bc.json.Document document;
/// scope(exit) bc.json.free(document);
/// auto request = bc.json.parse(`{"id":7}`);
/// scope(exit) bc.json.free(request.document);
/// bc.json.set(response(document, bc.json.root(request.document)["id"]), "result", null);
/// assert(bc.json.json(document) == `{"jsonrpc":"2.0","id":7,"result":null}`);
/// ---
package(doir) bc.json.Value response(ref bc.json.Document document, bc.json.Value id) {
	auto opened = bc.json.setObject(document);
	bc.json.set(opened, "jsonrpc", "2.0");
	if (bc.json.exists(id)) bc.json.set(opened, "id", id);
	else bc.json.set(opened, "id", null);
	return opened;
}

/// Answers the request `id` with a null result.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// respondNull(fixture.session, id(fixture));
/// assert(responds(fixture, `"result":null`));
/// ---
package(doir) void respondNull(ref Session session, bc.json.Value id) {
	bc.json.Document document;
	bc.json.set(response(document, id), "result", null);
	send(session, document);
}

/// Answers the request `id` with the JSON-RPC error `code` and `message`, which should say how to fix what went wrong.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// respondError(fixture.session, id(fixture), -32_601, "the DOIR server does not handle this method");
/// assert(responds(fixture, `"code":-32601`));
/// ---
package(doir) void respondError(ref Session session, bc.json.Value id, long code, const(char)[] message) {
	bc.json.Document document;
	auto error = bc.json.setObject(response(document, id), "error");
	bc.json.set(error, "code", code);
	bc.json.set(error, "message", message);
	send(session, document);
}


// --- documents ---------------------------------------------------------------

/// Releases background imported `.doir` files and loaded `.bin.doir` records owned by `session`.
///
/// Params:
///   session = LSP session being torn down.
///
/// Examples:
/// ---
/// Session session;
/// freeImported(session);
/// assert(session.imported.isNull);
/// ---
package(doir) void freeImported(ref Session session) {
	foreach (ref item; fp.dynarray.slice(session.imported)) {
		fp.string.free(item.path);
		fp.string.free(item.uri);
	}
	fp.dynarray.free(session.imported);
	foreach (ref item; fp.dynarray.slice(session.binaries))
		fp.string.free(item.path);
	fp.dynarray.free(session.binaries);
}

/// Finds an open document whose normalized `SourceFile.path` matches `path`, or null if not currently open.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// assert(findOpenByPath(fixture.session, "/t.doir") !is null);
/// assert(findOpenByPath(fixture.session, "/missing.doir") is null);
/// ---
package(doir) Opened* findOpenByPath(ref Session session, const(char)[] path) {
	const normOpt = doir.core.imports.normalizePath("", path);
	if (normOpt.isNull) return null;
	auto normalized = cast(fp.string.String) normOpt.get;
	scope(exit) fp.string.free(normalized);
	const wanted = fp.string.slice(normalized);
	foreach (ref item; fp.dynarray.slice(session.opened)) {
		if (!item.open) continue;
		const source = ecrs.context.findComponent!(doir.components.source.SourceFile)(*session.engine.store, item.file);
		if (source is null) continue;
		const rawPath = doir.core.strings.text(*session.strings, source.path);
		if (rawPath == wanted || rawPath == path) return &item;
		const itemNormOpt = doir.core.imports.normalizePath("", rawPath);
		if (itemNormOpt.isNull) continue;
		auto itemNorm = cast(fp.string.String) itemNormOpt.get;
		immutable matches = fp.string.slice(itemNorm) == wanted;
		fp.string.free(itemNorm);
		if (matches) return &item;
	}
	return null;
}

/// Returns the LSP URI for `file`, whether opened by the client or loaded as a background imported file; empty if unknown.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// assert(uriOf(fixture.session, fixture.session.opened[0].file) == "file:///t.doir");
/// ---
package(doir) const(char)[] uriOf(ref const Session session, ecrs.registry.EntityId file) {
	foreach (ref item; fp.dynarray.slice(session.opened))
		if (item.file == file) return fp.string.slice(item.uri);
	foreach (ref item; fp.dynarray.slice(session.imported))
		if (item.file == file) return fp.string.slice(item.uri);
	return null;
}

/// `doir.core.evaluation.ReadFileHook` callback implementing open-document shadowing: serves live unsaved ropes from `Session.opened` before falling back to disk.
///
/// Examples:
/// ---
/// static import fp.string;
/// Fixture fixture;
/// assert(open(fixture, "x : std.u8 = 7\n"));
/// scope(exit) free(fixture);
/// auto live = readShadowedFile(&fixture.session, "/t.doir");
/// assert(!live.isNull);
/// scope(exit) fp.string.free(live.get);
/// assert(fp.string.slice(live.get) == "x : std.u8 = 7\n");
/// ---
package(doir) std.typecons.Nullable!(fp.string.String) readShadowedFile(void* context, const(char)[] path) @trusted {
	auto session = cast(Session*) context;
	if (session !is null && session.engine !is null) {
		if (auto opened = findOpenByPath(*session, path)) {
			const rope = doir.source.textOf(*session.engine, opened.file);
			immutable total = fp.rope.size(rope);
			if (total == 0) return typeof(return)(fp.string.String.init);
			const flat = fp.rope.text(rope, 0, total);
			return flat.isNull ? typeof(return).init : typeof(return)(cast(fp.string.String) flat.get);
		}
	}
	return fp.io.readFile(path);
}

/// The document the client knows as `uri`, open or closed, or null if it never opened one.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// assert(find(fixture.session, "file:///t.doir").open);
/// assert(find(fixture.session, "file:///u.doir") is null);
/// ---
package(doir) Opened* find(ref Session session, const(char)[] uri) {
	foreach (ref opened; fp.dynarray.slice(session.opened))
		if (fp.string.slice(opened.uri) == uri) return &opened;
	return null;
}

/// Decodes the JSON URI value `uriValue` and looks up the matching opened document in `session`, setting `session.refused` on OOM.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// assert(parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// assert(findJsonUri(fixture.session, parameters(fixture)["textDocument"]["uri"]) !is null);
/// ---
package(doir) Opened* findJsonUri(ref Session session, bc.json.Value uriValue) {
	const decoded = bc.json.decode(uriValue);
	if (decoded.isNull) {
		if (bc.json.exists(uriValue)) session.refused = true;
		return null;
	}
	auto uri = decoded.get;
	scope(exit) fp.string.free(uri);
	return find(session, fp.string.slice(uri));
}

/// The open document a request's `parameters.textDocument.uri` names, or null after answering the request with an error.
///
/// Examples:
/// ---
/// Fixture fixture;
/// assert(open(fixture, ""));
/// scope(exit) free(fixture);
/// assert(parse(fixture, `{"textDocument":{"uri":"file:///t.doir"}}`));
/// assert(documentOf(fixture.session, parameters(fixture), id(fixture)) !is null);
/// assert(parse(fixture, `{"textDocument":{"uri":"file:///u.doir"}}`));
/// assert(documentOf(fixture.session, parameters(fixture), id(fixture)) is null);
/// assert(responds(fixture, `"code":-32602`));
/// ---
package(doir) Opened* documentOf(ref Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = findJsonUri(session, parameters["textDocument"]["uri"]);
	if (opened !is null && opened.open) return opened;
	if (session.refused) respondError(session, id, -32_603, "out of memory reading the document URI");
	else respondError(session, id, -32_602, "the document is not open; send textDocument/didOpen first");
	return null;
}

/// The byte offset in `text` of the LSP position `pos`, counted in the session's encoding.
///
/// Examples:
/// ---
/// static import doir.source;
/// Fixture fixture;
/// assert(open(fixture, "x : T = 1\ny : T = 2\n"));
/// scope(exit) free(fixture);
/// assert(parse(fixture, `{"line":1,"character":4}`));
/// assert(offsetAt(fixture.session, parameters(fixture), doir.source.textOf(fixture.engine, fixture.session.opened[0].file)) == 14);
/// ---
package(doir) size_t offsetAt(ref Session session, bc.json.Value pos, const fp.rope.Rope text) {
	immutable rawLine = bc.json.integer(pos["line"]).get(0);
	immutable rawChar = bc.json.integer(pos["character"]).get(0);
	return doir.lsp.positions.offsetOf(text, session.encoding, rawLine < 0 ? 0 : cast(size_t) rawLine, rawChar < 0 ? 0 : cast(size_t) rawChar);
}


// --- positions ---------------------------------------------------------------

/// Fills object `into` with byte `at` of `text` as an LSP position in the session's encoding.
///
/// Examples:
/// ---
/// static import bc.json;
/// static import doir.source;
/// Fixture fixture;
/// assert(open(fixture, "x : T = 1\ny\n"));
/// scope(exit) free(fixture);
/// bc.json.Document document;
/// scope(exit) bc.json.free(document);
/// position(fixture.session, bc.json.setObject(document), doir.source.textOf(fixture.engine, fixture.session.opened[0].file), 10);
/// assert(bc.json.json(document) == `{"line":1,"character":0}`);
/// ---
package(doir) void position(ref Session session, bc.json.Value into, const fp.rope.Rope text, size_t at) {
	immutable pos = doir.lsp.positions.positionOf(session.lines, text, session.encoding, at);
	bc.json.set(into, "line", pos.line);
	bc.json.set(into, "character", pos.character);
}

/// Fills object `into` with bytes `start` to `end` of `text` as an LSP range; an `end` before `start` is taken as `start`.
///
/// Examples:
/// ---
/// static import bc.json;
/// static import doir.source;
/// Fixture fixture;
/// assert(open(fixture, "x : T = 1\n"));
/// scope(exit) free(fixture);
/// bc.json.Document document;
/// scope(exit) bc.json.free(document);
/// range(fixture.session, bc.json.setObject(document), doir.source.textOf(fixture.engine, fixture.session.opened[0].file), 4, 5);
/// assert(bc.json.json(document) == `{"start":{"line":0,"character":4},"end":{"line":0,"character":5}}`);
/// ---
package(doir) void range(ref Session session, bc.json.Value into, const fp.rope.Rope text, size_t start, size_t end) {
	position(session, bc.json.setObject(into, "start"), text, start);
	position(session, bc.json.setObject(into, "end"), text, end > start ? end : start);
}


// --- testing -----------------------------------------------------------------

version (unittest) {
	static import fp.pointer;

	/// A session with one open document, `file:///t.doir`, for examples and tests: a request's params are parsed into `request` by `parse` and given by `parameters`, its id is `id`, and what the session sends is read back by `responds`.
	/// Set it up in place with `open`, since the session points into it.
	package(doir) struct Fixture {
		ecrs.context.Context store; ///
		doir.query.QueryEngine engine; ///
		doir.core.strings.Strings strings; ///
		doir.lsp.semantics.Workspace workspace; /// Shared semantic workspace for tests with a prelude.
		Session session; ///
		bc.json.Document request; /// The params `parse` read last.
		bc.json.Document requestId; /// The id `id` gives: `1`.
		bool live; /// Whether `open` made the store and engine, which only it may free.
		fp.io.Pipe pipe; /// Pipe backing the fixture's session output.
		bc.jsonrpc.Reader reader; /// Reader draining responses from `pipe`.
	}

	/// Sets up `fixture` with `text` committed as its open document.
	/// False if a pipe or an allocation is refused; `fixture` must still be freed.
	///
	/// Examples:
	/// ---
	/// Fixture fixture;
	/// assert(open(fixture, "x : T = 1\n"));
	/// free(fixture);
	/// ---
	package(doir) bool open(ref Fixture fixture, const(char)[] text) @trusted {
		fixture.store = ecrs.context.create();
		fixture.engine = doir.query.create(fixture.store);
		fixture.engine.strings = &fixture.strings;
		fixture.engine.edgesMissing = true;
		fixture.live = true;
		auto pipe = fp.io.createPipe();
		if (pipe.isNull) return false;
		fixture.pipe = pipe.get;
		fixture.session = Session(&fixture.engine, &fixture.strings, fixture.pipe.writing);
		fixture.session.workspace = &fixture.workspace;
		fixture.session.initialized = true;
		fixture.reader = bc.jsonrpc.Reader(fixture.pipe.reading);
		fixture.requestId = bc.json.parse("1").document;
		if (!bc.json.exists(bc.json.root(fixture.requestId))) return false;
		immutable file = doir.source.addFile(fixture.engine, fixture.strings, "/t.doir");
		auto uri = fp.string.clone("file:///t.doir").get(fp.string.String.init);
		if (file == ecrs.registry.invalidEntity || uri.isNull) {
			fp.string.free(uri);
			return false;
		}
		if (!fp.dynarray.pushBack(fixture.session.opened, Opened(uri, file, 1, true))) return false;
		return doir.source.commit(fixture.engine, fixture.strings, file, text) != fp.pointer.allocationRefused;
	}

	/// Parses `json` into `fixture.request`, whose root a handler then takes as its params from `parameters`.
	/// False, leaving `fixture.request` empty, if it is not JSON or on refusal.
	///
	/// Examples:
	/// ---
	/// Fixture fixture;
	/// assert(open(fixture, ""));
	/// scope(exit) free(fixture);
	/// assert(parse(fixture, `{"query":"x"}`));
	/// assert(!parse(fixture, "{"));
	/// ---
	package(doir) bool parse(ref Fixture fixture, const(char)[] json) {
		bc.json.free(fixture.request);
		auto parsed = bc.json.parse(json);
		fixture.request = parsed.document;
		return parsed.error.kind == bc.json.Status.ok;
	}

	/// The params `parse` read last: `fixture.request`'s root.
	///
	/// Examples:
	/// ---
	/// static import bc.json;
	/// Fixture fixture;
	/// assert(open(fixture, ""));
	/// scope(exit) free(fixture);
	/// assert(parse(fixture, `{"query":"x"}`));
	/// assert(bc.json.view(parameters(fixture)["query"]) == "x");
	/// ---
	package(doir) bc.json.Value parameters(ref Fixture fixture) {
		return bc.json.root(fixture.request);
	}

	/// The id of the request a test makes: `1`.
	///
	/// Examples:
	/// ---
	/// static import bc.json;
	/// Fixture fixture;
	/// assert(open(fixture, ""));
	/// scope(exit) free(fixture);
	/// assert(bc.json.integer(id(fixture)).get == 1);
	/// ---
	package(doir) bc.json.Value id(ref Fixture fixture) {
		return bc.json.root(fixture.requestId);
	}

	/// Reads the next message the session sent, which must have been sent; it lasts until the next read.
	///
	/// Examples:
	/// ---
	/// Fixture fixture;
	/// assert(open(fixture, ""));
	/// scope(exit) free(fixture);
	/// respondNull(fixture.session, id(fixture));
	/// assert(message(fixture) == `{"jsonrpc":"2.0","id":1,"result":null}`);
	/// ---
	package(doir) const(char)[] message(ref Fixture fixture) {
		return bc.jsonrpc.next(fixture.reader);
	}

	/// Reads the next message the session sent, which must have been sent, and whether it contains `expected`.
	///
	/// Examples:
	/// ---
	/// Fixture fixture;
	/// assert(open(fixture, ""));
	/// scope(exit) free(fixture);
	/// respondNull(fixture.session, id(fixture));
	/// assert(responds(fixture, `"id":1`));
	/// ---
	package(doir) bool responds(ref Fixture fixture, const(char)[] expected) {
		return fp.string.contains(message(fixture), expected);
	}

	/// Releases everything `fixture` holds, set up or not.
	///
	/// Examples:
	/// ---
	/// Fixture fixture;
	/// free(fixture);
	/// ---
	package(doir) void free(ref Fixture fixture) @trusted {
		freeImported(fixture.session);
		foreach (ref opened; fp.dynarray.slice(fixture.session.opened)) freeOpened(opened);
		fp.dynarray.free(fixture.session.opened);
		bc.json.free(fixture.request);
		bc.json.free(fixture.requestId);
		bc.jsonrpc.free(fixture.reader);
		immutable fp.io.Descriptor[2] descriptors = [fixture.pipe.reading, fixture.pipe.writing];
		foreach (descriptor; descriptors)
			if (descriptor.raw >= 0) cast(void) fp.io.close(descriptor); // a test's pipe; nothing to recover
		fixture.pipe = fp.io.Pipe.init;
		if (fixture.live) {
			doir.lsp.semantics.free(fixture.workspace);
			doir.query.free(fixture.engine);
			doir.core.strings.free(fixture.strings);
			ecrs.context.free(fixture.store);
			fixture.live = false;
		}
	}
}
