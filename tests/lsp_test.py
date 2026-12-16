"""Drives `bin/doir lsp` over the Language Server Protocol and checks what it answers (roadmap.md Phase 3): position encodings, diagnostics on open and after incremental edits, the store-backed requests, lifecycle and errors.

	uv run tests/lsp_test.py [path/to/doir]    # default bin/doir; exits 1 on the first failure
"""

import json
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent


class Client:
	"""One `doir lsp` process and the messages it sent that no check has consumed yet."""

	def __init__(self, server, encodings, initialization_options=None, extra_args=None):
		cmd = [str(server), "lsp"] + (list(extra_args) if extra_args else [])
		self.process = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
		self.pending = []
		self.next_id = 1
		result = self.request("initialize", {"processId": None, "rootUri": None, "capabilities": {"general": {"positionEncodings": encodings}}, "initializationOptions": initialization_options})
		self.encoding = result["capabilities"]["positionEncoding"]
		self.capabilities = result["capabilities"]
		self.notify("initialized", {})

	def send(self, message):
		"""Writes `message`, a dict or already-encoded bytes, framed."""
		body = message if isinstance(message, bytes) else json.dumps(message).encode()
		self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
		self.process.stdin.flush()

	def receive(self):
		"""Reads the next message the server sent."""
		length = None
		while True:
			line = self.process.stdout.readline()
			if not line:
				raise AssertionError("the server closed its output; check its stderr for why")
			if line in (b"\r\n", b"\n"):
				break
			name, _, value = line.decode().partition(":")
			if name.strip().lower() == "content-length":
				length = int(value)
		return json.loads(self.process.stdout.read(length))

	def wait(self, predicate):
		"""The first message, pending or new, that `predicate` accepts; messages it skips stay pending."""
		for i, message in enumerate(self.pending):
			if predicate(message):
				return self.pending.pop(i)
		while True:
			message = self.receive()
			if predicate(message):
				return message
			self.pending.append(message)

	def request(self, method, params):
		"""Sends a request and returns its result, failing on an error response."""
		id_ = self.next_id
		self.next_id += 1
		self.send({"jsonrpc": "2.0", "id": id_, "method": method, "params": params})
		response = self.wait(lambda m: m.get("id") == id_)
		if "error" in response:
			raise AssertionError(f"{method} failed: {response['error']}")
		return response["result"]

	def notify(self, method, params):
		"""Sends a notification."""
		self.send({"jsonrpc": "2.0", "method": method, "params": params})

	def diagnostics(self, uri, version=None):
		"""The next diagnostics published for `uri`, at `version` if given."""
		message = self.wait(lambda m: m.get("method") == "textDocument/publishDiagnostics" and m["params"]["uri"] == uri and (version is None or m["params"].get("version") == version))
		return message["params"]["diagnostics"]

	def close(self):
		"""Shuts down and exits; returns the server's exit code."""
		self.request("shutdown", None)
		self.notify("exit", None)
		return self.process.wait(timeout=10)


def check(condition, what, hint):
	"""Fails with what went wrong and how to look into it."""
	if not condition:
		raise AssertionError(f"{what}; {hint}")


def open_document(client, uri, text, version=1):
	"""Opens `text` as `uri` and returns its first diagnostics."""
	client.notify("textDocument/didOpen", {"textDocument": {"uri": uri, "languageId": "doir", "version": version, "text": text}})
	return client.diagnostics(uri, version)


def change(client, uri, version, start, end, text):
	"""Sends one incremental change replacing `start` to `end`, each (line, character), with `text`."""
	client.notify("textDocument/didChange", {"textDocument": {"uri": uri, "version": version}, "contentChanges": [{"range": {"start": {"line": start[0], "character": start[1]}, "end": {"line": end[0], "character": end[1]}}, "text": text}]})


def test_encodings_and_diagnostics(server):
	"""The error after an astral character is at the column its encoding counts, with the parser's hint in the message."""
	text = 'ok : T = 1\ns : T = "\U0001F600"; bad : = 2\n'
	for offered, expected, column in ((["utf-16"], "utf-16", 20), (["utf-8", "utf-16"], "utf-8", 22)):
		client = Client(server, offered)
		check(client.encoding == expected, f"offered {offered}, the server chose {client.encoding}", "it should take utf-8 when offered and fall back to utf-16")
		check(client.capabilities["textDocumentSync"]["change"] == 2, "sync is not incremental", "initialize should answer textDocumentSync.change 2")
		diagnostics = open_document(client, "file:///tmp/enc.doir", text)
		check(len(diagnostics) == 1, f"expected one diagnostic, got {diagnostics}", "the second statement has no type")
		d = diagnostics[0]
		check(d["range"]["start"] == {"line": 1, "character": column}, f"{expected}: the error is at {d['range']['start']}, not line 1 character {column}", "positions after the emoji must count it as the encoding does")
		check(d["source"] == "doir" and d["severity"] == 1 and "\n" in d["message"], f"diagnostic lacks its source, severity or hint: {d}", "publish should append the parser's hint to the message")
		check(client.close() == 0, "the server did not exit cleanly after shutdown", "exit after shutdown should return 0")


def test_incremental_edits(server):
	"""Incremental edits fix and break a file as committing its whole text would."""
	client = Client(server, ["utf-16"])
	uri = "file:///tmp/edit.doir"
	text = "ns : namespace = {\n\tx : = 1\n\ty : T = 2\n}\nz : T = 3\nT : alias = std.u8\n"
	check(len(open_document(client, uri, text)) == 1, "the missing type was not reported", "x has no type")
	change(client, uri, 2, (1, 5), (1, 5), "T ")
	check(client.diagnostics(uri, 2) == [], "fixing the type left a diagnostic", "commitEdit must replace the block's errors")
	# Semantic checks publish incrementally: WF-Order clears when reordered, and WF-Term clears when a terminator is added.
	order_uri = "file:///tmp/order.doir"
	order = open_document(client, order_uri, "y : std.u8 = std.copy(std.u8, v)\nv : std.u8 = 5\n")
	check(len(order) == 1 and order[0].get("code") == "WF-Order" and order[0]["range"]["start"]["line"] == 0, f"the read above its binding published {order}", "WF-Order should be reported at the reading declaration, its tag as the code")
	change(client, order_uri, 2, (0, 0), (0, 0), "v : std.u8 = 5\n")
	change(client, order_uri, 3, (2, 0), (3, 0), "")
	check(client.diagnostics(order_uri, 3) == [], "moving the binding up left a diagnostic", "the checks must re-run when the block's entries change")
	term_uri = "file:///tmp/term.doir"
	missing_term = open_document(client, term_uri, "f : () -> void = {\n\tx : std.u8 = 1\n}\n")
	check(len(missing_term) == 1 and missing_term[0].get("code") == "WF-Term", f"missing terminator published {missing_term}", "WF-Term should be reported on a function body lacking a terminator")
	change(client, term_uri, 2, (2, 0), (2, 0), "\t_ : _ = std.return(std.nothing)\n")
	check(client.diagnostics(term_uri, 2) == [], "adding a terminator left a WF-Term diagnostic", "CheckBlockTerm must clear once the block ends with a Flags.Terminator call")
	change(client, term_uri, 3, (3, 0), (3, 0), "\ty : std.u8 = 2\n")
	unreachable = client.diagnostics(term_uri, 3)
	check(any(d.get("code") == "WF-Term" for d in unreachable), f"unreachable statement after terminator published {unreachable}", "WF-Term must reject non-label statements after a terminator")
	change(client, term_uri, 4, (3, 0), (4, 0), "")
	check(client.diagnostics(term_uri, 4) == [], "removing the unreachable statement left a diagnostic", "CheckBlockTerm must clear once unreachable statements are removed")
	change(client, uri, 3, (2, 4), (2, 6), "")
	after = client.diagnostics(uri, 3)
	fresh = open_document(client, "file:///tmp/fresh.doir", "ns : namespace = {\n\tx : T = 1\n\ty : = 2\n}\nz : T = 3\nT : alias = std.u8\n")
	check(after == fresh, f"an edit published {after}, opening the same text {fresh}", "incremental and whole commits must agree")
	# A burst of edits ends on the last version's diagnostics.
	for version, at in ((4, 0), (5, 1), (6, 2)):
		change(client, uri, version, (4, at), (4, at), "q")
	check(client.diagnostics(uri, 6) is not None, "no diagnostics for the burst's last version", "publish once the burst is drained")
	client.notify("textDocument/didClose", {"textDocument": {"uri": uri}})
	# A closed document's diagnostics carry no version, which tells them from any the burst left pending.
	closed = client.wait(lambda m: m.get("method") == "textDocument/publishDiagnostics" and m["params"]["uri"] == uri and "version" not in m["params"])
	check(closed["params"]["diagnostics"] == [], "closing did not clear the document's diagnostics", "didClose should publish an empty list")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def decode(data):
	"""LSP's relative semantic-token integers as absolute (line, character, length, type) tuples."""
	tokens, line, character = [], 0, 0
	for i in range(0, len(data), 5):
		delta_line, delta_start, length, kind = data[i:i + 4]
		character = delta_start if delta_line else character + delta_start
		line += delta_line
		tokens.append((line, character, length, kind))
	return tokens


def apply_edits(text, edits):
	"""`text`, ASCII, with LSP text edits applied, last first so earlier ranges stay put."""
	lines = text.split("\n")
	starts = [0]
	for line in lines:
		starts.append(starts[-1] + len(line) + 1)
	offset = lambda p: starts[p["line"]] + p["character"]
	for edit in sorted(edits, key=lambda e: offset(e["range"]["start"]), reverse=True):
		text = text[:offset(edit["range"]["start"])] + edit["newText"] + text[offset(edit["range"]["end"]):]
	return text


def test_features(server):
	"""Highlighting by range agrees with the whole file's; outline, folding, definition, hover, selection ranges, signature help, completion, inlay hints, highlights, type definitions and workspace symbols read the store; comments fold; formatting lays out the whole file, a range or a line, as the doir.format settings say."""
	client = Client(server, ["utf-16"])
	uri = "file:///tmp/features.doir"
	text = "// a comment\nmath : namespace = {\n\tpi : f64 = 3.14 // the circle constant\n\ttwice : (x: f64) -> f64\n\tuse : f64 = pi\n\tdoubled : f64 = twice(pi)\n}\nouter : f64 = math.pi\nf64 : alias = std.numbers.f64\n"
	check(open_document(client, uri, text) == [], "the sample has errors", "it should parse cleanly")
	legend = client.capabilities["semanticTokensProvider"]["legend"]["tokenTypes"]
	full = decode(client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": uri}})["data"])
	ranged = decode(client.request("textDocument/semanticTokens/range", {"textDocument": {"uri": uri}, "range": {"start": {"line": 2, "character": 0}, "end": {"line": 4, "character": 0}}})["data"])
	check(ranged == [t for t in full if 2 <= t[0] <= 4], f"range tokens {ranged} differ from the full file's on lines 2-4", "range highlighting must lex from a token boundary")
	kinds = {(t[0], t[1]): legend[t[3]] for t in full}
	check(kinds[(0, 0)] == "comment" and kinds[(2, 1)] == "variable" and kinds[(2, 6)] == "type" and kinds[(2, 12)] == "number", f"tokens classified wrong: {kinds}", "names before `:`, types after it")
	symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
	check([s["name"] for s in symbols] == ["math", "outer", "f64"] and symbols[0]["kind"] == 3, f"outline {symbols}", "math is a namespace with outer and f64 after it")
	check([c["name"] for c in symbols[0]["children"]] == ["pi", "twice", "use", "doubled"] and symbols[0]["children"][1]["kind"] == 12, "math's children are wrong", "twice is a function")
	folds = client.request("textDocument/foldingRange", {"textDocument": {"uri": uri}})
	check(folds == [{"startLine": 1, "endLine": 6}], f"folding ranges {folds}", "the namespace folds from its first line to its `}`")
	target = client.request("textDocument/definition", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 14}})
	check(target and target["range"]["start"] == {"line": 2, "character": 1}, f"pi at use resolved to {target}", "a read inside math finds math's pi")
	target = client.request("textDocument/definition", {"textDocument": {"uri": uri}, "position": {"line": 7, "character": 18}})
	check(target and target["range"]["start"] == {"line": 2, "character": 1}, f"math.pi resolved to {target}", "a dotted name descends into math")
	hover = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 14}})
	check(hover and hover["contents"]["value"].startswith("```doir\npi : f64 = 3.14\n```\n\nthe circle constant"), f"hover {hover}", "hover shows the declaration and its trailing comment")
	hover = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 1, "character": 0}})
	check(hover and hover["contents"]["value"].startswith("```doir\nmath : namespace = { … }\n```\n\na comment"), f"hover {hover}", "hover shows a block's header, not its body, and the comment directly above it")
	ranges = client.request("textDocument/selectionRange", {"textDocument": {"uri": uri}, "positions": [{"line": 4, "character": 14}]})
	starts, level = [], ranges[0]
	while level:
		starts.append((level["range"]["start"]["line"], level["range"]["start"]["character"]))
		level = level.get("parent")
	check(starts == [(4, 13), (4, 1), (1, 0), (0, 0)], f"selection ranges start at {starts}", "pi, then use, then math, then the file")
	help_ = client.request("textDocument/signatureHelp", {"textDocument": {"uri": uri}, "position": {"line": 5, "character": 23}})
	check(help_ and help_["signatures"][0]["label"] == "twice(x: f64) -> f64" and help_["signatures"][0]["parameters"] == [{"label": "x: f64"}] and help_["activeParameter"] == 0, f"signature help {help_}", "inside twice( the signature comes from twice's function type")
	check(client.request("textDocument/signatureHelp", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 14}}) is None, "signature help outside a call", "a position in no call gets null")
	labels = lambda result: [item["label"] for item in result["items"]]
	near = client.request("textDocument/completion", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 14}})
	check(labels(near) == ["pi"], f"completing `p` inside math offered {labels(near)}", "names visible there starting with what is typed")
	members = client.request("textDocument/completion", {"textDocument": {"uri": uri}, "position": {"line": 7, "character": 19}})
	check(sorted(labels(members)) == ["doubled", "pi", "twice", "use"], f"completing `math.` offered {labels(members)}", "after a dot, the entries of the block the name before it resolves to")
	top = labels(client.request("textDocument/completion", {"textDocument": {"uri": uri}, "position": {"line": 7, "character": 14}}))
	check("math" in top and "outer" in top and "export" in top and "pi" not in top, f"completing at the root offered {top}", "the root's names and the keywords, not math's members")
	# A deduced parameter is never written at a call (D-Deduce), so arguments bind the parameters after it.
	deduce_uri = "file:///tmp/deduce.doir"
	open_document(client, deduce_uri, "pick : (T: deduced type, a: T, b: T) -> T\nr : f64 = pick(one, b)\none : f64 = 1\n")
	hints = client.request("textDocument/inlayHint", {"textDocument": {"uri": deduce_uri}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 3, "character": 0}}})
	check([(h["position"]["line"], h["position"]["character"], h["label"]) for h in hints] == [(1, 15, "a")], f"inlay hints {hints}", "each argument named after the parameter it binds, skipping T and arguments already named so")
	active = client.request("textDocument/signatureHelp", {"textDocument": {"uri": deduce_uri}, "position": {"line": 1, "character": 20}})
	check(active and active["activeParameter"] == 2, f"signature help {active}", "the second argument binds b, the third parameter")
	spots = lambda result: [(h["range"]["start"]["line"], h["range"]["start"]["character"], h["kind"]) for h in result]
	marks = client.request("textDocument/documentHighlight", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 14}})
	check(spots(marks) == [(2, 1, 3), (4, 13, 2), (5, 23, 2), (7, 19, 2)], f"highlights of pi {spots(marks)}", "pi's declaration as the write, its reads inside math and math.pi outside it")
	marks = client.request("textDocument/documentHighlight", {"textDocument": {"uri": uri}, "position": {"line": 7, "character": 15}})
	check(spots(marks) == [(1, 0, 3), (7, 14, 2)], f"highlights of math {spots(marks)}", "the cursor's segment of a dotted name is the one meant")
	found = client.request("workspace/symbol", {"query": "PI"})
	check([(f["name"], f.get("containerName")) for f in found] == [("pi", "math"), ("pick", None)], f"workspace symbols for PI {found}", "names containing the query, either case, in every open document, with their container")
	typed_uri = "file:///tmp/typed.doir"
	open_document(client, typed_uri, "point : type = { x : f64 ; }\np : point = 1\nq : f64 = p\n")
	target = client.request("textDocument/typeDefinition", {"textDocument": {"uri": typed_uri}, "position": {"line": 2, "character": 10}})
	check(target and target["range"]["start"] == {"line": 0, "character": 0}, f"type definition of p {target}", "p is declared a point")
	comments_uri = "file:///tmp/comments.doir"
	open_document(client, comments_uri, "// one\n// two\n# three\nx : T = 1 // trailing\n// four\n/* a\nb */\ny : T = 2\n")
	folds = client.request("textDocument/foldingRange", {"textDocument": {"uri": comments_uri}})
	check([(f["startLine"], f["endLine"], f.get("kind")) for f in folds] == [(0, 2, "comment"), (5, 6, "comment")], f"comment folds {folds}", "a run of comment lines and a block comment over two lines; a lone or trailing comment does not fold")
	messy_uri = "file:///tmp/messy.doir"
	messy = "n:namespace={\n  x:T=1\n\n\n  y : T = f( x )\n}\nm : namespace = {\n}\n"
	open_document(client, messy_uri, messy)
	whole = client.request("textDocument/formatting", {"textDocument": {"uri": messy_uri}, "options": {"tabSize": 4, "insertSpaces": False}})
	check(apply_edits(messy, whole) == "n : namespace = {\n\tx : T = 1\n\n\ty : T = f(x)\n}\nm : namespace = {\n}\n", f"formatting gave {apply_edits(messy, whole)!r}", "indent by braces, space punctuation as the corpus does, keep one blank line")
	ranged = client.request("textDocument/rangeFormatting", {"textDocument": {"uri": messy_uri}, "range": {"start": {"line": 4, "character": 0}, "end": {"line": 4, "character": 3}}, "options": {"tabSize": 4, "insertSpaces": False}})
	check(apply_edits(messy, ranged) == messy.replace("  y : T = f( x )", "\ty : T = f(x)"), f"range formatting gave {apply_edits(messy, ranged)!r}", "only the lines in the range change")
	typed = client.request("textDocument/onTypeFormatting", {"textDocument": {"uri": messy_uri}, "position": {"line": 1, "character": 7}, "ch": "}", "options": {"tabSize": 4, "insertSpaces": False}})
	check(apply_edits(messy, typed) == messy.replace("  x:T=1", "\tx : T = 1"), f"on-type formatting gave {apply_edits(messy, typed)!r}", "typing formats only the position's line")
	# The doir.format settings: semicolons become line breaks, and minifying applies to the whole file only.
	semis_uri = "file:///tmp/semis.doir"
	semis = "v : type = { x : f32 ; y : f32 ; }\nf : (a: T) -> T\n"
	open_document(client, semis_uri, semis)
	options = {"tabSize": 4, "insertSpaces": False}
	client.notify("workspace/didChangeConfiguration", {"settings": {"doir": {"format": {"semicolons": "newlinesAfterBraces"}}}})
	braces = client.request("textDocument/formatting", {"textDocument": {"uri": semis_uri}, "options": options})
	check(apply_edits(semis, braces) == "v : type = {\n\tx : f32\n\ty : f32\n}\nf : (a: T) -> T\n", f"newlinesAfterBraces gave {apply_edits(semis, braces)!r}", "each `;` and the `{` with a statement after it end their lines")
	client.notify("workspace/didChangeConfiguration", {"settings": {"doir": {"format": {"definitionColons": "attached", "parameterColons": "spaced", "braces": "nextLine"}}}})
	allman = client.request("textDocument/formatting", {"textDocument": {"uri": semis_uri}, "options": options})
	check(apply_edits(semis, allman) == "v: type =\n{\n\tx: f32\n\ty: f32\n}\nf: (a : T) -> T\n", f"attached definition colons, spaced parameter colons and nextLine braces gave {apply_edits(semis, allman)!r}", "no space before a definition's `:`, one before a parameter's, and the block's `{` on a line of its own")
	client.notify("workspace/didChangeConfiguration", {"settings": {"doir": {"format": {"definitionColons": "spaced", "parameterColons": "attached", "braces": "kept"}}}})
	client.notify("workspace/didChangeConfiguration", {"settings": {"doir": {"format": {"minify": True}}}})
	minified = client.request("textDocument/formatting", {"textDocument": {"uri": messy_uri}, "options": options})
	check(apply_edits(messy, minified) == "n:namespace={x:T=1;y:T=f(x);};m:namespace={};", f"minify gave {apply_edits(messy, minified)!r}", "one line, a `;` for each newline that ends a statement")
	ranged = client.request("textDocument/rangeFormatting", {"textDocument": {"uri": messy_uri}, "range": {"start": {"line": 4, "character": 0}, "end": {"line": 4, "character": 3}}, "options": options})
	check(apply_edits(messy, ranged) == messy.replace("  y : T = f( x )", "\ty : T = f(x)"), f"range formatting while minifying gave {apply_edits(messy, ranged)!r}", "minify applies to the whole document only")
	# A file the lexer cannot finish is not formatted, and the user is told why and where.
	broken_uri = "file:///tmp/broken.doir"
	open_document(client, broken_uri, "x : T = 1\ny : T = \"open\n")
	check(client.request("textDocument/formatting", {"textDocument": {"uri": broken_uri}, "options": options}) == [], "formatting a file with an unclosed string made edits", "it cannot trust the brackets")
	shown = client.wait(lambda m: m.get("method") == "window/showMessage")
	check(shown["params"]["type"] == 2 and "line 2" in shown["params"]["message"] and "fix it" in shown["params"]["message"], f"the refusal said {shown}", "a warning naming the line and how to fix it")
	# A missing closer's hint is an exact insertion, offered as a quick fix where the diagnostic starts.
	open_uri = "file:///tmp/open.doir"
	unclosed = open_document(client, open_uri, "f : (a: T\n")
	actions = client.request("textDocument/codeAction", {"textDocument": {"uri": open_uri}, "range": unclosed[0]["range"], "context": {"diagnostics": unclosed}})
	edits = actions[0]["edit"]["changes"][open_uri] if actions else []
	check(len(actions) == 1 and actions[0]["kind"] == "quickfix" and apply_edits("f : (a: T\n", edits) == "f : (a: T\n)", f"code actions {actions}", "insert the `)` the hint names, where the error is")
	# A hint that names one token to insert, or a space to remove, is a preferred quick fix.
	fixes = [
		("stack : namespace {\n}\n", ["stack : namespace = {\n}\n"]),
		("f : (a: T b: T)\n", ["f : (a: T, b: T)\n"]),
		("x = 5\n", ["x : _ = 5\n"]),
		("_ := types.never_comptime(reallocate_t)\n", ["_ : _ = types.never_comptime(reallocate_t)\n"]),
		("allocate_t : type = (T: type) - > T\n", ["allocate_t : type = (T: type) -> T\n"]),
		("x : T :\n", ["x : T = :\n"]),
	]
	for number, (broken, fixed) in enumerate(fixes):
		fix_uri = f"file:///tmp/fix{number}.doir"
		diagnostics = open_document(client, fix_uri, broken)
		actions = client.request("textDocument/codeAction", {"textDocument": {"uri": fix_uri}, "range": diagnostics[0]["range"], "context": {"diagnostics": diagnostics[:1]}})
		results = [apply_edits(broken, a["edit"]["changes"][fix_uri]) for a in actions]
		preferred = [a.get("isPreferred", False) for a in actions]
		check(results == fixed and preferred == [len(fixed) == 1] * len(fixed), f"code actions on {broken!r} gave {results} (preferred {preferred})", "offer one quick fix per token the hint names, preferred when it is the only one")
	explained = open_document(client, "file:///tmp/explained.doir", "stack : namespace {\n}\n")
	check(explained[0]["message"].split("\n")[1:] == ["insert `=` here", "A block in braces is a value, and a declaration's value comes after `=`: write `stack : namespace = {`."], f"message {explained[0]['message']!r}", "the message's second line is the hint and its third the explanation")
	settings = Client(server, ["utf-16"], {"format": {"semicolons": "newlines"}})
	open_document(settings, semis_uri, semis)
	lines = settings.request("textDocument/formatting", {"textDocument": {"uri": semis_uri}, "options": options})
	check(apply_edits(semis, lines) == "v : type = { x : f32\n\ty : f32\n}\nf : (a: T) -> T\n", f"initializationOptions newlines gave {apply_edits(semis, lines)!r}", "the server reads doir.format from initializationOptions too")
	check(settings.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def test_comptime(server):
	"""Hover says what a build gives a declaration, a deduced type and a folded value included, and a type's modifiers as they are at the hovered line (L-Freeze); references and rename reach a name passed to std.meta.entity_of (roadmap.md Phase 7e)."""
	client = Client(server, ["utf-8"])
	uri = "file:///comptime.doir"
	text = ("unary_t : type = (v: std.u8) -> std.u8\n"
		"before : type = unary_t\n"
		"_ : type = std.types.never_comptime(unary_t)\n"
		"after : type = unary_t\n"
		"x : std.u8 = 5\n"
		"y : _ = std.copy(std.u8, x)\n"
		"e : std.meta.entity = std.meta.entity_of(x)\n")
	open_document(client, uri, text)
	def hover(line, character):
		result = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": line, "character": character}})
		return result["contents"]["value"] if result else ""
	above, below = hover(1, 17), hover(3, 16)
	check("modifiers here: none" in above, f"hovering unary_t above its modifier showed {above!r}", "a type read above `never_comptime` is unmodified there (L-Freeze)")
	check("modifiers here: never_comptime" in below, f"hovering unary_t below its modifier showed {below!r}", "below the modifier the type carries it")
	deduced = hover(5, 0)
	check("type: `u8`" in deduced, f"hovering y showed {deduced!r}", "y's `_` type is deduced from std.copy's result")
	check("value: `5`" in hover(4, 0), "hovering x did not show its value", "a comptime value shows in hover")
	found = client.request("textDocument/references", {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 0}, "context": {"includeDeclaration": True}})
	lines = sorted(r["range"]["start"]["line"] for r in found or [])
	check(lines == [4, 5, 6], f"references to x are on lines {lines}", "x is declared on line 4 and read by std.copy and std.meta.entity_of")
	prepared = client.request("textDocument/prepareRename", {"textDocument": {"uri": uri}, "position": {"line": 6, "character": 41}})
	check(prepared and prepared["placeholder"] == "x", f"prepareRename inside entity_of(x) answered {prepared}", "the name passed to std.meta.entity_of renames x")
	renamed = client.request("textDocument/rename", {"textDocument": {"uri": uri}, "position": {"line": 6, "character": 41}, "newName": "count"})
	edited = apply_edits(text, renamed["changes"][uri])
	check("count : std.u8 = 5" in edited and "std.copy(std.u8, count)" in edited and "std.meta.entity_of(count)" in edited, f"renaming through std.meta.entity_of gave {edited!r}", "every place x resolves to is renamed")
	client.send({"jsonrpc": "2.0", "id": 98, "method": "textDocument/rename", "params": {"textDocument": {"uri": uri}, "position": {"line": 4, "character": 0}, "newName": "a.b"}})
	refused = client.wait(lambda m: m.get("id") == 98)
	check(refused.get("error", {}).get("code") == -32602, f"renaming to a dotted name answered {refused}", "a new name must be one identifier")
	# Editing a constant and removing a modifier updates hover incrementally on the shared store.
	change(client, uri, 2, (4, 13), (4, 14), "9")
	check(client.diagnostics(uri, 2) == [], "editing x produced diagnostics", "incremental semantic checks must coexist with evaluated components in the shared store")
	check("value: `9`" in hover(4, 0), f"hovering x after edit showed {hover(4, 0)!r}", "hover must reflect the edited value incrementally")
	change(client, uri, 3, (2, 0), (3, 0), "")
	check(client.diagnostics(uri, 3) == [], "deleting the modifier produced diagnostics", "clean edit")
	check("modifiers here: none" in hover(2, 16), f"hovering unary_t after deleting never_comptime showed {hover(2, 16)!r}", "deleting a modifier line must strip its effect from the shared store")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def test_cross_file_modules(server):
	"""Cross-file LSP across std.import: definition, typeDefinition, hover, live open-document shadowing, references, rename, source-less .bin.doir hover, and --module-root warm LSP (roadmap.md Phase 11)."""
	with tempfile.TemporaryDirectory() as tmp:
		root = pathlib.Path(tmp)
		lib_path = root / "math_lib.doir"
		lib_text = (
			"// Constant factor\n"
			"export factor : std.u8 = 10\n"
			"export add_t : type = (x: std.u8, y: std.u8) -> std.u8\n"
			"export add : add_t = {\n"
			"\ts : std.u8 = std.integer.add(x, y)\n"
			"\t_ : _ = std.return(s)\n"
			"}\n"
		)
		lib_path.write_text(lib_text, encoding="utf-8")
		app_path = root / "app.doir"
		app_text = (
			"math : namespace = {\n"
			'\tp : std.c_string = "math_lib.doir"\n'
			"\t_ : _ = std.import(p)\n"
			"}\n"
			"val : std.u8 = math.factor\n"
			"fn_ref : math.add_t = math.add\n"
		)
		app_path.write_text(app_text, encoding="utf-8")
		lib_uri = lib_path.as_uri()
		app_uri = app_path.as_uri()

		client = Client(server, ["utf-8"])
		check(open_document(client, app_uri, app_text) == [], "app.doir reported diagnostics", "cross-file import sample should parse cleanly")

		# 1. Cross-file definition into background-loaded math_lib.doir.
		target = client.request("textDocument/definition", {"textDocument": {"uri": app_uri}, "position": {"line": 4, "character": 22}})
		check(target and target["uri"] == lib_uri and target["range"]["start"] == {"line": 1, "character": 0}, f"definition of math.factor returned {target}", "definition should jump to math_lib.doir's factor")
		target = client.request("textDocument/definition", {"textDocument": {"uri": app_uri}, "position": {"line": 5, "character": 28}})
		check(target and target["uri"] == lib_uri and target["range"]["start"] == {"line": 3, "character": 0}, f"definition of math.add returned {target}", "definition should jump to math_lib.doir's add")

		# 2. Cross-file typeDefinition through imported type and imported value.
		tdef = client.request("textDocument/typeDefinition", {"textDocument": {"uri": app_uri}, "position": {"line": 5, "character": 1}})
		check(tdef and tdef["uri"] == lib_uri and tdef["range"]["start"] == {"line": 2, "character": 0}, f"typeDefinition of fn_ref returned {tdef}", "typeDefinition should follow math.add_t across std.import")
		tdef = client.request("textDocument/typeDefinition", {"textDocument": {"uri": app_uri}, "position": {"line": 5, "character": 28}})
		check(tdef and tdef["uri"] == lib_uri and tdef["range"]["start"] == {"line": 2, "character": 0}, f"typeDefinition of math.add returned {tdef}", "typeDefinition of imported function should resolve add_t in math_lib.doir")

		# 3. Cross-file hover (declaration header, doc comment, evaluated type & value).
		def hover(uri, line, character):
			res = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": line, "character": character}})
			return res["contents"]["value"] if res else ""
		h = hover(app_uri, 4, 22)
		check("export factor : std.u8 = 10" in h and "Constant factor" in h and "type: `u8`" in h and "value: `10`" in h, f"cross-file hover showed {h!r}", "hover should show imported declaration, doc comment, type, and comptime value")

		# 4. Live open-document shadowing: unsaved buffer edit overrides disk immediately.
		check(open_document(client, lib_uri, lib_text, version=1) == [], "math_lib.doir reported diagnostics", "library should parse cleanly")
		change(client, lib_uri, 2, (1, 25), (1, 27), "77")
		check(client.diagnostics(lib_uri, 2) == [], "unsaved edit in math_lib.doir produced diagnostics", "editing constant value should be clean")
		h_live = hover(app_uri, 4, 22)
		check("export factor : std.u8 = 77" in h_live and "value: `77`" in h_live, f"shadowed cross-file hover showed {h_live!r}", "hover from app.doir must reflect unsaved open-document edit in math_lib.doir")

		# 5. Cross-file references and multi-file rename across math_lib.doir and app.doir.
		refs = client.request("textDocument/references", {"textDocument": {"uri": app_uri}, "position": {"line": 4, "character": 22}, "context": {"includeDeclaration": True}})
		ref_pairs = sorted((r["uri"], r["range"]["start"]["line"], r["range"]["start"]["character"]) for r in refs or [])
		check(ref_pairs == sorted([(lib_uri, 1, 7), (app_uri, 4, 20)]), f"cross-file references gave {ref_pairs}", "references should include declaration in math_lib.doir and use in app.doir")
		renamed = client.request("textDocument/rename", {"textDocument": {"uri": app_uri}, "position": {"line": 4, "character": 22}, "newName": "scale"})
		check(renamed and set(renamed["changes"].keys()) == {lib_uri, app_uri}, f"cross-file rename gave {renamed}", "rename must produce edits for both math_lib.doir and app.doir")
		live_lib_text = lib_text.replace("= 10", "= 77")
		check("export scale : std.u8 = 77" in apply_edits(live_lib_text, renamed["changes"][lib_uri]), "rename did not update math_lib.doir", "declaration should rename to scale")
		check("val : std.u8 = math.scale" in apply_edits(app_text, renamed["changes"][app_uri]), "rename did not update app.doir", "call site should rename to math.scale")

		# 6. Source-less .bin.doir: build unified binary module via build script, delete source, verify hover & null definition.
		bin_src = root / "bin_src.doir"
		bin_src.write_text(lib_text, encoding="utf-8")
		bin_mod = root / "bin_math.bin.doir"
		build_mod = root / "build_bin_mod.doir"
		build_mod.write_text(
			'src : compiler.byte_pointer = "bin_src.doir"\n'
			'out : compiler.byte_pointer = "bin_math.bin.doir"\n'
			"strict : compiler.bit = 1\n"
			"_ : compiler.pointer_sized = compiler.build.module(src, out, strict)\n",
			encoding="utf-8",
		)
		built = subprocess.run([str(server), str(build_mod)], cwd=root, capture_output=True, text=True, timeout=60)
		build_mod.unlink()
		check(built.returncode == 0 and bin_mod.exists(), f"compiler.build.module failed ({built.returncode}): {built.stderr}", "building .bin.doir for LSP binary hover test must succeed")
		humanized = subprocess.run([str(server), "--humanize", "--interface-only", str(bin_mod)], capture_output=True, text=True, timeout=60)
		check(humanized.returncode == 0 and "export factor" in humanized.stdout and "std.integer.add" not in humanized.stdout, f"doir --humanize --interface-only failed ({humanized.returncode}): {humanized.stdout!r} {humanized.stderr!r}", "--humanize --interface-only must render .bin.doir prototypes without bodies")
		bin_src.unlink()
		bin_app_path = root / "bin_app.doir"
		bin_app_text = (
			"bmod : namespace = {\n"
			'\tp : std.c_string = "bin_math.bin.doir"\n'
			"\t_ : _ = std.import(p)\n"
			"}\n"
			"x : std.u8 = bmod.factor\n"
			"f : _ = bmod.add\n"
		)
		bin_app_path.write_text(bin_app_text, encoding="utf-8")
		bin_app_uri = bin_app_path.as_uri()
		check(open_document(client, bin_app_uri, bin_app_text) == [], "bin_app.doir reported diagnostics", "importing .bin.doir should parse cleanly")
		check(client.request("textDocument/definition", {"textDocument": {"uri": bin_app_uri}, "position": {"line": 4, "character": 19}}) is None, "definition into source-less .bin.doir was not null", "binary module has no source location")
		h_bin_val = hover(bin_app_uri, 4, 19)
		check("factor" in h_bin_val and "type: `u8`" in h_bin_val and "value: `10`" in h_bin_val, f"source-less .bin.doir value hover showed {h_bin_val!r}", "binary hover should synthesize .doir declaration with type and folded value")
		h_bin_fn = hover(bin_app_uri, 5, 14)
		check("add" in h_bin_fn, f"source-less .bin.doir function hover showed {h_bin_fn!r}", "binary hover should synthesize function declaration prototype")
		check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")

		# 7. LSP launched with --module-root uses mirrored .bin.doir cache cleanly across cold and warm hovers.
		cache_dir = root / "mod_cache"
		cached = Client(server, ["utf-8"], extra_args=["--module-root", str(cache_dir)])
		check(open_document(cached, app_uri, app_text) == [], "cached app.doir reported diagnostics", "clean parse")
		h_cold = cached.request("textDocument/hover", {"textDocument": {"uri": app_uri}, "position": {"line": 4, "character": 22}})
		check(h_cold and "value: `10`" in h_cold["contents"]["value"], f"cold --module-root hover showed {h_cold}", "cold hover should evaluate math_lib.doir")
		h_warm = cached.request("textDocument/hover", {"textDocument": {"uri": app_uri}, "position": {"line": 4, "character": 22}})
		check(h_warm and "value: `10`" in h_warm["contents"]["value"], f"warm --module-root hover showed {h_warm}", "warm hover should read mirrored .bin.doir cache cleanly")
		check(cached.close() == 0, "cached LSP server did not exit cleanly", "exit after shutdown should return 0")


def test_foreign_doirp_lsp(server):
	"""Plugged `.doirp` frontend delegates syntax queries (incremental reparse, @fixit quick-fixes, semantic tokens, folding, symbols, selection ranges) to `libparse` while sharing generic semantic hover & go-to-definition via `AT-Source` + `S-Error` (roadmap.md Phase 15.6 Wave C)."""
	client = Client(server, ["utf-8"])
	uri = "file:///tmp/plug_test.doirp"
	text = (
		"/* header\n"
		"   comment */\n"
		"i64 : alias = std.numbers.i64\n"
		"base : i64 = 40\n"
		"add_two := (v: i64) -> i64 => {\n"
		"\tres := v `std.integer.add` (2 : i64)\n"
		"\tres\n"
		"}\n"
		"ans := add_two(base)\n"
	)
	check(open_document(client, uri, text) == [], "valid .doirp document produced diagnostics", "native doirp frontend should parse and type-check cleanly in LSP")
	legend = client.capabilities["semanticTokensProvider"]["legend"]["tokenTypes"]
	full = decode(client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": uri}})["data"])
	kinds = {legend[t[3]] for t in full}
	check({"comment", "variable", "number"}.issubset(kinds), f".doirp semantic tokens missing expected kinds: {kinds}", "libparse semantic tokens should classify comments, identifiers, and numbers")
	folds = client.request("textDocument/foldingRange", {"textDocument": {"uri": uri}})
	check(any(f.get("kind") == "comment" and f["startLine"] == 0 and f["endLine"] == 1 for f in folds), f".doirp comment fold missing: {folds}", "multi-line comment should fold via libparse")
	check(any(f["startLine"] == 4 and f["endLine"] == 7 for f in folds), f".doirp block fold missing: {folds}", "multi-line plus_block should fold via libparse")
	symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
	sym_names = [s["name"] for s in symbols]
	check(sym_names == ["i64", "base", "add_two", "ans"], f".doirp outline gave {sym_names}", "@symbol declarations should appear in documentSymbol via libparse")
	check([c["name"] for c in symbols[2].get("children", [])] == ["res"], f".doirp nested outline gave {symbols[2]}", "nested declaration inside add_two should nest under add_two")
	sel = client.request("textDocument/selectionRange", {"textDocument": {"uri": uri}, "positions": [{"line": 5, "character": 8}]})
	depth = 0
	cur = sel[0] if sel else None
	while cur:
		depth += 1
		cur = cur.get("parent")
	check(depth >= 3, f".doirp selectionRange chain too shallow ({depth}): {sel}", "collectAncestorsAtOffset should return nested CST spans")
	defn = client.request("textDocument/definition", {"textDocument": {"uri": uri}, "position": {"line": 8, "character": 16}})
	check(defn and defn["range"]["start"]["line"] == 3, f".doirp definition of base returned {defn}", "go-to-definition should work generically on lowered .doirp IR via AT-Source")
	hov = client.request("textDocument/hover", {"textDocument": {"uri": uri}, "position": {"line": 8, "character": 1}})
	check(hov and "type: `i64`" in hov["contents"]["value"] and "value: `42`" in hov["contents"]["value"], f".doirp hover on ans showed {hov}", "comptime hover should show deduced type and folded value on .doirp")

	# Incremental edit introduces a syntax error with @fixit(DP001) quick-fix, then fixes it back.
	change(client, uri, 2, (8, 0), (8, 0), "bad = 1\n")
	diags = client.diagnostics(uri, 2)
	check(len(diags) >= 1, f"expected syntax diagnostic for `bad = 1`, got {diags}", "incremental libparse reparse must report syntax errors on .doirp")
	actions = client.request("textDocument/codeAction", {"textDocument": {"uri": uri}, "range": diags[0]["range"], "context": {"diagnostics": diags[:1]}})
	check(actions and any(":=" in e["newText"] for a in actions for e in a["edit"]["changes"][uri]), f"expected DP001 quickfix for `bad = 1`, got {actions}", "libparse @fixit should produce LSP codeAction quick-fixes")
	change(client, uri, 3, (8, 0), (9, 0), "")
	check(client.diagnostics(uri, 3) == [], "removing syntax error left .doirp diagnostics", "incremental reparse should clear diagnostics cleanly")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def test_foreign_peg_lsp(server):
	"""Built-in `.peg` frontend serves semantic tokens, folding, rule symbols, selection ranges, and `PEG001` quick-fixes via `libparse` (roadmap.md Phase 15.6 Wave D)."""
	client = Client(server, ["utf-8"])
	uri = "file:///tmp/demo_grammar.peg"
	text = (
		"# demo grammar\n"
		"prog <- ws item ws !.\n"
		"item <- (\n"
		"  'a'\n"
		"  / 'b'\n"
		")\n"
		"@trivia\n"
		"ws <- [ \\t\\n]*\n"
	)
	check(open_document(client, uri, text) == [], "valid .peg document produced diagnostics", "built-in peg frontend should parse cleanly in LSP")
	legend = client.capabilities["semanticTokensProvider"]["legend"]["tokenTypes"]
	full = decode(client.request("textDocument/semanticTokens/full", {"textDocument": {"uri": uri}})["data"])
	kinds = {legend[t[3]] for t in full}
	check({"variable", "string", "keyword"}.issubset(kinds), f".peg semantic tokens missing expected kinds: {kinds}", "peg.peg semantic tokens should classify identifiers, strings, and @trivia keywords")
	folds = client.request("textDocument/foldingRange", {"textDocument": {"uri": uri}})
	check(any(f["startLine"] == 2 and f["endLine"] >= 5 for f in folds), f".peg parenthesized group fold missing: {folds}", "multi-line @parens group should fold via libparse")
	symbols = client.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}})
	sym_names = [s["name"] for s in symbols]
	check(sym_names == ["prog", "item", "ws"], f".peg rule outline gave {sym_names}", "@symbol RuleDef nodes should appear in documentSymbol")
	sel = client.request("textDocument/selectionRange", {"textDocument": {"uri": uri}, "positions": [{"line": 3, "character": 3}]})
	depth = 0
	cur = sel[0] if sel else None
	while cur:
		depth += 1
		cur = cur.get("parent")
	check(depth >= 3, f".peg selectionRange chain too shallow ({depth}): {sel}", "collectAncestorsAtOffset should return nested CST spans")

	# Incremental edit changes `prog <-` to `prog =` triggering @fixit(PEG001) replacing `=` with `<-`.
	change(client, uri, 2, (1, 5), (1, 7), "=")
	diags = client.diagnostics(uri, 2)
	check(len(diags) >= 1, f"expected PEG syntax diagnostic for `prog = ...`, got {diags}", "incremental libparse reparse must report PEG syntax errors")
	actions = client.request("textDocument/codeAction", {"textDocument": {"uri": uri}, "range": diags[0]["range"], "context": {"diagnostics": diags[:1]}})
	check(actions and any("<-" in e["newText"] for a in actions for e in a["edit"]["changes"][uri]), f"expected PEG001 quickfix for `prog = ...`, got {actions}", "peg.peg @fixit(PEG001) should produce LSP codeAction quick-fix replacing `=` with `<-`")
	change(client, uri, 3, (1, 5), (1, 6), "<-")
	check(client.diagnostics(uri, 3) == [], "removing syntax error left .peg diagnostics", "incremental reparse should clear .peg diagnostics cleanly")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def test_testing_codelens_and_diagnostics(server):
	"""Pure-DOIR `unit_test` attributes drive `textDocument/codeLens` and live comptime test diagnostics in `.doir` and `.doirp` (roadmap.md Phase 15.6 Wave G)."""
	client = Client(server, ["utf-8"])
	check("codeLensProvider" in client.capabilities, f"codeLensProvider missing from capabilities: {client.capabilities}", "initialize must advertise codeLensProvider")
	with tempfile.TemporaryDirectory() as tmp:
		work = pathlib.Path(tmp)
		t_path = str((ROOT / "std" / "testing.doir").resolve()).replace("\\", "/")

		# 1. Native `.doir` file with one passing test and one failing comptime test.
		doir_file = work / "unit_lsp_test.doir"
		uri = doir_file.as_uri()
		text_fail = (
			f't_path : std.c_string = "{t_path}"\n'
			'_ : std.pointer_sized = std.import(t_path)\n'
			't_ok : (ctx: testing.context_ptr) -> void = {\n'
			'\ta : std.numbers.u64 = 3\n'
			'\tb : std.numbers.u64 = 3\n'
			'\tok : std.u1 = std.is_equal(a, b)\n'
			'\tm : std.c_string = "equal"\n'
			'\t_ : std.u1 = testing.expect(ctx, ok, m)\n'
			'\t_ : _ = std.return(std.nothing)\n'
			'}\n'
			'_ : _ = testing.test_fn(t_ok)\n'
			't_bad : (ctx: testing.context_ptr) -> void = {\n'
			'\ta : std.numbers.u64 = 3\n'
			'\tb : std.numbers.u64 = 4\n'
			'\tok : std.u1 = std.is_equal(a, b)\n'
			'\tm : std.c_string = "lsp comptime mismatch"\n'
			'\t_ : std.u1 = testing.expect(ctx, ok, m)\n'
			'\t_ : _ = std.return(std.nothing)\n'
			'}\n'
			'_ : _ = testing.test_fn(t_bad)\n'
		)
		diags = open_document(client, uri, text_fail)
		check(any("lsp comptime mismatch" in d["message"] for d in diags), f"expected live comptime test failure diagnostic, got {diags}", "checkDocument must run comptime unit_tests and publish failures")

		lenses = client.request("textDocument/codeLens", {"textDocument": {"uri": uri}})
		titles = [l["command"]["title"] for l in lenses]
		check(titles == ["Run test t_ok", "Run test t_bad"], f"expected CodeLenses for t_ok and t_bad, got {lenses}", "textDocument/codeLens should discover every unit_test via ECRS")
		check(all(l["command"]["command"] == "doir.runTest" and l["command"]["arguments"][0] == uri for l in lenses), f"unexpected CodeLens command payloads: {lenses}", "each CodeLens should invoke doir.runTest with [uri, name]")

		# Editing `b : std.numbers.u64 = 4` -> `3` clears the live comptime test diagnostic.
		text_fixed = text_fail.replace("b : std.numbers.u64 = 4", "b : std.numbers.u64 = 3")
		client.notify("textDocument/didChange", {"textDocument": {"uri": uri, "version": 2}, "contentChanges": [{"text": text_fixed}]})
		diags_fixed = client.diagnostics(uri, 2)
		check(diags_fixed == [], f"fixing failing comptime test left diagnostics: {diags_fixed}", "incremental RunComptimeTest query should clear diagnostics once fixed")

		# 2. Foreign `.doirp` (`DOIR+`) file also produces CodeLenses via ECRS!
		doirp_file = work / "plus_lsp_test.doirp"
		uri_p = doirp_file.as_uri()
		text_p = (
			f't_path : std.c_string = "{t_path}"\n'
			'_ : std.pointer_sized = std.import(t_path)\n'
			't_plus : (ctx: testing.context_ptr) -> void = {\n'
			'\tx := 7 : std.numbers.u64\n'
			'\ty := 7 : std.numbers.u64\n'
			'\tok := std.is_equal(x, y)\n'
			'\ttesting.expect(ctx, ok, "plus ok" : std.c_string)\n'
			'\tstd.return(std.nothing)\n'
			'}\n'
			'_ : _ = testing.test_fn(t_plus)\n'
		)
		diags_p = open_document(client, uri_p, text_p)
		check(diags_p == [], f"valid .doirp unit test produced diagnostics: {diags_p}", "passing .doirp comptime test should emit zero diagnostics")
		lenses_p = client.request("textDocument/codeLens", {"textDocument": {"uri": uri_p}})
		titles_p = [l["command"]["title"] for l in lenses_p]
		check(titles_p == ["Run test t_plus"], f"expected CodeLens for .doirp unit_test, got {lenses_p}", "textDocument/codeLens should work uniformly for DOIR+ frontends")
	check(client.close() == 0, "the server did not exit cleanly", "exit after shutdown should return 0")


def test_errors(server):
	"""Unknown requests and malformed messages get JSON-RPC errors; exiting without shutdown exits 1."""
	client = Client(server, [])
	client.send({"jsonrpc": "2.0", "id": 99, "method": "textDocument/unknown", "params": {}})
	response = client.wait(lambda m: m.get("id") == 99)
	check(response.get("error", {}).get("code") == -32601, f"unknown method answered {response}", "requests the server does not handle get MethodNotFound")
	client.send(b"{not json")
	response = client.wait(lambda m: "error" in m and m.get("id") is None)
	check(response["error"]["code"] == -32700, f"malformed JSON answered {response}", "a message that does not parse gets ParseError")
	client.notify("exit", None)
	check(client.process.wait(timeout=10) == 1, "exit without shutdown did not return 1", "LSP's exit returns 1 unless shutdown came first")


def main():
	"""Runs every check; returns 0 if all pass."""
	server = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "bin" / ("doir.exe" if sys.platform == "win32" else "doir")
	tests = [test_encodings_and_diagnostics, test_incremental_edits, test_features, test_comptime, test_cross_file_modules, test_foreign_doirp_lsp, test_foreign_peg_lsp, test_testing_codelens_and_diagnostics, test_errors]
	for test in tests:
		try:
			test(server)
		except AssertionError as e:
			print(f"tests/lsp_test.py: {test.__name__}: {e}", file=sys.stderr)
			return 1
	print(f"lsp_test: all {len(tests)} checks passed")
	return 0


if __name__ == "__main__":
	sys.exit(main())
