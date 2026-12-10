/// What every handler of the DOIR language server (`doir.lsp.server`) shares: the session, its open documents, and writing responses with their positions in the client's encoding (`roadmap.md` Phase 3).
module doir.lsp.session;

static import bc.json;
static import bc.jsonrpc;
static import doir.core.strings;
static import doir.format;
static import doir.lsp.positions;
static import doir.lsp.semantics;
static import doir.query;
static import doir.source;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.rope;
static import fp.string;

@nogc nothrow:


// --- state -------------------------------------------------------------------

/// A document the client opened, by its URI, and the file it is in the store.
package(doir) struct Opened {
	fp.string.String uri; /// An fp string.
	ecrs.registry.EntityId file; ///
	long version_; ///
	bool open; /// Closed documents keep their file, so reopening one finds it.
	bool stale; /// Changed since its diagnostics were last published.
}

/// The server's state between messages.
package(doir) struct Session {
	doir.query.QueryEngine* engine; ///
	doir.core.strings.Strings* strings; ///
	fp.io.Descriptor output; /// Where messages to the client go.
	doir.lsp.positions.Encoding encoding = doir.lsp.positions.Encoding.utf16; ///
	doir.lsp.positions.LineCache lines; /// Reset before each message, since an edit may free the text it describes.
	fp.dynarray.DynamicArray!Opened opened; /// An fp dynarray.
	bool initialized; /// True after `initialize` has been handled.
	bool shutdown; /// True after `shutdown` has been handled.
	doir.format.Options format; /// From the client's `doir.format` settings.
	const(char)[] prelude; /// Where `standard.doir` and `reference/` are, for the builds hover makes (`doir.lsp.semantics`), borrowed; null for none.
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
/// Decodes the JSON URI value `uriValue` and looks up the matching opened document in `session`, setting `session.refused` on OOM.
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

/// Looks up the open document named by `params["textDocument"]["uri"]`, answering `id` with `-32602` or `-32603` if absent or refused.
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
		foreach (ref opened; fp.dynarray.slice(fixture.session.opened)) fp.string.free(opened.uri);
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
