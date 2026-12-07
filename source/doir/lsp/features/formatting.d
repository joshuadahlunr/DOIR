/// Formatting for the language server (`roadmap.md` Phase 3): `doir.format`'s edits for the whole file, a range, or the line of a `}` just typed, laid out as the client's `doir.format` settings say.
module doir.lsp.features.formatting;

static import bc.json;
static import doir.format;
static import doir.lsp.positions;
static import doir.lsp.session;
static import doir.lsp.store;
static import doir.source;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.rope;
static import fp.string;

@nogc nothrow:

/// Reads the `doir.format` settings object `settings` into `session.format`: `minify`, a boolean, `semicolons`, one of `kept`, `newlines` and `newlinesAfterBraces`, `definitionColons` and `parameterColons`, each `spaced` or `attached`, and `braces`, one of `kept`, `sameLine` and `nextLine`.
/// A member that is absent, or not one of those, leaves its option as it was.
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture formatted;
/// assert(doir.lsp.session.open(formatted, ""));
/// scope(exit) doir.lsp.session.free(formatted);
/// assert(doir.lsp.session.parse(formatted, `{"minify":true,"braces":"sideways"}`));
/// readFormatSettings(formatted.session, doir.lsp.session.parameters(formatted));
/// assert(formatted.session.format.minify);
/// assert(formatted.session.format.braces == doir.format.Braces.kept);
/// ---
package(doir) void readFormatSettings(ref doir.lsp.session.Session session, bc.json.Value settings) {
	session.format.minify = bc.json.boolean(settings["minify"]).get(session.format.minify);
	switch (bc.json.view(settings["semicolons"])) {
		case "kept":
			session.format.semicolons = doir.format.Semicolons.kept;
			break;
		case "newlines":
			session.format.semicolons = doir.format.Semicolons.newlines;
			break;
		case "newlinesAfterBraces":
			session.format.semicolons = doir.format.Semicolons.newlinesAfterBraces;
			break;
		default: break;
	}
	switch (bc.json.view(settings["definitionColons"])) {
		case "spaced":
			session.format.definitionColons = doir.format.Colons.spaced;
			break;
		case "attached":
			session.format.definitionColons = doir.format.Colons.attached;
			break;
		default: break;
	}
	switch (bc.json.view(settings["parameterColons"])) {
		case "spaced":
			session.format.parameterColons = doir.format.Colons.spaced;
			break;
		case "attached":
			session.format.parameterColons = doir.format.Colons.attached;
			break;
		default: break;
	}
	switch (bc.json.view(settings["braces"])) {
		case "kept":
			session.format.braces = doir.format.Braces.kept;
			break;
		case "sameLine":
			session.format.braces = doir.format.Braces.sameLine;
			break;
		case "nextLine":
			session.format.braces = doir.format.Braces.nextLine;
			break;
		default: break;
	}
}

// Shows `message` to the user as a `window/showMessage` of LSP MessageType `type` (1 error, 2 warning, 3 info).
private void showMessage(ref doir.lsp.session.Session session, long type, const(char)[] message) {
	bc.json.Document doc;
	auto root = bc.json.setObject(doc);
	bc.json.set(root, "jsonrpc", "2.0");
	bc.json.set(root, "method", "window/showMessage");
	auto parameters = bc.json.setObject(root, "params");
	bc.json.set(parameters, "type", type);
	bc.json.set(parameters, "message", message);
	doir.lsp.session.send(session, doc);
}

// Start offset for formatting an edit at `at`: the enclosing root declaration's line start if alone on its line, else 0.
private size_t formatStart(ref doir.lsp.session.Session session, const fp.rope.Rope text, ecrs.registry.EntityId file, size_t at) {
	immutable found = doir.lsp.store.childAt(session, doir.source.rootOf(*session.engine, file), 0, at);
	if (found.entity == ecrs.registry.invalidEntity) return 0;
	immutable pos = doir.lsp.positions.positionOf(text, doir.lsp.positions.Encoding.utf8, found.start);
	immutable character = pos.character;
	auto before = fp.rope.text(text, found.start - character, found.start).get(fp.string.String.init);
	scope(exit) fp.string.free(before);
	if (character && before.isNull) return 0;
	return fp.string.trimStart(fp.string.slice(before), " \t").length == 0 ? found.start - character : 0;
}

/// Answers a `textDocument/formatting`, `rangeFormatting` or `onTypeFormatting` request with `doir.format`'s edits: for the whole file, or for the lines of `parameters.range`, or for the line of `parameters.position` (on typing `}`).
///
/// Examples:
/// ---
/// doir.lsp.session.Fixture formatted;
/// assert(doir.lsp.session.open(formatted, "x:T=1\n"));
/// scope(exit) doir.lsp.session.free(formatted);
/// assert(doir.lsp.session.parse(formatted, `{"textDocument":{"uri":"file:///t.doir"},"options":{"tabSize":4,"insertSpaces":false}}`));
/// formatting(formatted.session, doir.lsp.session.parameters(formatted), doir.lsp.session.id(formatted));
/// assert(doir.lsp.session.responds(formatted, `"newText":"x : T = 1"`));
/// ---
package(doir) void formatting(ref doir.lsp.session.Session session, bc.json.Value parameters, bc.json.Value id) {
	auto opened = doir.lsp.session.documentOf(session, parameters, id);
	if (opened is null) return;
	const text = doir.source.textOf(*session.engine, opened.file);
	immutable length = fp.rope.size(text);
	size_t low = 0, high = length;
	auto range = parameters["range"], p = parameters["position"];
	if (bc.json.exists(range) || bc.json.exists(p)) {
		immutable start = doir.lsp.session.offsetAt(session, bc.json.exists(range) ? range["start"] : p, text);
		immutable rawEnd = bc.json.exists(range) ? doir.lsp.session.offsetAt(session, range["end"], text) : start;
		immutable end = rawEnd < start ? start : rawEnd;
		immutable pos = doir.lsp.positions.positionOf(text, doir.lsp.positions.Encoding.utf8, start);
		low = start - pos.character;
		high = fp.rope.lineEnd(text, end);
	}
	immutable from = formatStart(session, text, opened.file, low);
	// The text reaches to the end of the root declaration `high` is in, so no token is cut.
	immutable last = doir.lsp.store.childAt(session, doir.source.rootOf(*session.engine, opened.file), 0, high);
	size_t to = length;
	if (last.entity != ecrs.registry.invalidEntity && high < last.end) {
		to = fp.rope.lineEnd(text, last.end);
	}
	auto copied = fp.rope.text(text, from, to);
	auto bytes = copied.get(fp.string.String.init);
	scope(exit) fp.string.free(bytes);
	doir.format.Formatted formatted;
	scope(exit) doir.format.free(formatted);
	// Minifying puts the file on one line, which only means something for the whole file.
	doir.format.Options options = session.format;
	options.minify = options.minify && low == 0 && high == length;
	if (copied.isNull || !doir.format.format(fp.string.slice(bytes), 0, formatted, options)) {
		doir.lsp.session.respondError(session, id, -32_603, "out of memory formatting the document");
		return;
	}
	if (formatted.unlexed != fp.pointer.notFound) {
		// Formatting changes nothing then, so without a word the request would seem ignored.
		auto message = fp.string.joined("DOIR cannot format this file: line ", fp.rope.lineOf(text, from + formatted.unlexed) + 1, " has a string or comment that never closes, or a character no token starts with; fix it and format again").get(fp.string.String.init);
		scope(exit) fp.string.free(message);
		if (!message.isNull) showMessage(session, 2, fp.string.slice(message));
	}
	bc.json.Document doc;
	auto edits = bc.json.setArray(doir.lsp.session.response(doc, id), "result");
	foreach (ref item; fp.dynarray.slice(formatted.edits)) {
		if (from + item.start < low || from + item.start > high) continue;
		auto edit = bc.json.appendObject(edits);
		doir.lsp.session.range(session, bc.json.setObject(edit, "range"), text, from + item.start, from + item.end);
		bc.json.set(edit, "newText", item.length ? formatted.text[item.from .. item.from + item.length] : "");
	}
	doir.lsp.session.send(session, doc);
}
