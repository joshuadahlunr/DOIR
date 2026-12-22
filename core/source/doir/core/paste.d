/// Pasting files (`I-Paste`): before evaluation, each `compiler.paste_file(p)` with `p` a name bound to a string literal has the declarations of the file at `p`, relative to the file the paste is in, parsed into its block right after it, as if written there.
/// Pasted declarations belong to the includer: they sit in its block, under its `Parent`, keyed between the paste and the declaration after it (`C-Order`), and keep a `PastedFrom` naming the root they were parsed under, so their text is located in the pasted file.
/// A pasted file's own pastes are pasted in turn, no deeper than `IL-Nest`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(pasteFiles(evaluation, ecrs.context.addEntity(store)));
/// ---
module doir.core.paste;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.strings;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.tree;
static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.tree;

version(unittest) static import fp.testing;

@nogc nothrow:

/// How to fix a paste whose path is not a name bound to a string literal.
enum pathHint = "name a declaration in this block bound to a string literal, as in `path : std.null_terminated_string = \"file.doir\"`; a paste is done before evaluation, so its path cannot be computed";

/// How to fix a paste of a file that cannot be read.
enum readHint = "check that the path, relative to the file the paste is in, names a readable DOIR file";

/// How to fix pastes nested past `IL-Nest`.
enum depthHint = "paste fewer files inside one another, or check that no file pastes itself";

private struct Paste {
	ecrs.registry.EntityId declaration;
	size_t depth;
}

// The string literal bound to a paste argument in its block, or null if none.
private const(char)[] pathOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId paste) {
	auto store = evaluation.store;
	auto arguments = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, paste);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, paste);
	if (arguments is null || fp.dynarray.size(arguments.names) != 1 || parent is null) return null;
	immutable name = arguments.names[0];
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parent.parent);
	if (block is null) return null;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, entry);
		if (named !is null && named.value == name && value !is null && value.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
			return doir.core.strings.text(*evaluation.strings, value.bytesValue);
	}
	return null;
}

// The path of the file to paste: `path` relative to the directory of the file `paste` is in; an owned fp string, null on refusal.
private fp.string.String resolvedPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId paste, const(char)[] path) {
	const(char)[] directory = null;
	auto at = doir.core.locations.rootRange(*evaluation.store, paste);
	if (!at.isNull)
		if (auto file = doir.core.evaluation.fileOf(evaluation, at.get.root)) {
			const including = fp.string.slice(file.path);
			size_t end = including.length;
			while (end > 0 && including[end - 1] != '/' && including[end - 1] != '\\') --end;
			directory = including[0 .. end];
		}
	fp.string.String joined;
	if (fp.string.concatenate(joined, directory) && fp.string.concatenate(joined, path)) return joined;
	fp.string.free(joined);
	return fp.string.String.init;
}

// Where in `block` declarations inserted at index `into` are keyed: under the block, after the entry before, before the entry there.
private doir.core.parse.Placement placementAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t into) {
	auto store = evaluation.store;
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related);
	doir.core.parse.Placement placement;
	if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, block)) placement.under = key.at;
	if (into > 0)
		if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[into - 1])) placement.after = key.at;
	if (into < entries.length)
		if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[into])) placement.before = key.at;
	return placement;
}

// Moves the declarations parsed under `pastedRoot` into `block` right after its entry `at`, marking each with where it came from; false on refusal.
private bool moveInto(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId pastedRoot, ecrs.registry.EntityId block, size_t at) {
	return moveTo(evaluation, pastedRoot, block, at + 1);
}

// Moves the declarations parsed under `pastedRoot` into `block` at index `into`, marking each with where it came from; false on refusal.
private bool moveTo(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId pastedRoot, ecrs.registry.EntityId block, size_t into) {
	auto store = evaluation.store;
	auto moved = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, pastedRoot);
	auto items = fp.dynarray.slice(moved.related);
	immutable count = items.length;
	if (count > 0) {
		auto destination = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, block);
		auto slot = fp.dynarray.insertUninitialized(destination.related, into, count);
		if (slot is null) return false;
		foreach (k, entry; items) {
			slot[k] = entry;
			if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, entry, doir.core.components.ast.Parent([block]))
				|| !ecrs.context.setComponent!(doir.core.components.semantics.PastedFrom)(*store, entry, doir.core.components.semantics.PastedFrom([pastedRoot]))) {
				foreach (j; 0 .. k + 1) {
					cast(void) ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, items[j], doir.core.components.ast.Parent([pastedRoot]));
					cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.PastedFrom)(*store, items[j]);
				}
				fp.dynarray.removeRange(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, block).related, into, count);
				return false;
			}
		}
	}
	fp.dynarray.clear(moved.related);
	// A paste adds names, so an index built before it is stale.
	if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, block)) {
		if (!ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, block)) return false;
		++evaluation.nameIndexEpoch;
	}
	return true;
}

// Pastes the file `paste` names into its block; the root it was parsed under, or invalid if it could not be, reported.
private ecrs.registry.EntityId pasteOne(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId paste) {
	auto store = evaluation.store;
	const path = pathOf(evaluation, paste);
	if (path is null) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "I-Paste: this paste's path is not a name bound to a string literal", pathHint); // a refusal sets `refused`
		return ecrs.registry.invalidEntity;
	}
	// std is built into the core profile, so pasting standard.doir would declare it twice (P-Core).
	if (evaluation.profile == doir.core.profile.Profile.core && doir.core.profile.namesStandard(path)) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "P-Core: this brings in standard.doir, and std is built into the core profile, every one of its names there without it", doir.core.profile.fullCompilerHint); // a refusal sets `refused`
		return ecrs.registry.invalidEntity;
	}
	auto full = resolvedPath(evaluation, paste, path);
	if (full.isNull) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	scope(exit) fp.string.free(full);
	auto text = doir.core.evaluation.readSourceFile(evaluation, fp.string.slice(full));
	if (text.isNull) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "I-Paste: the file this paste names cannot be read", readHint); // a refusal sets `refused`
		return ecrs.registry.invalidEntity;
	}
	immutable block = ecrs.context.getComponent!(doir.core.components.ast.Parent)(*store, paste).parent;
	immutable at = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related), paste);
	assert(at != fp.pointer.notFound, "a paste missing from its block (WF-Par)");
	auto parsed = doir.core.parse.parse(*store, *evaluation.strings, *evaluation.positions, fp.string.slice(text.get), placementAt(evaluation, block, at + 1));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, fp.string.slice(full), text.get)) {
		fp.string.free(text.get);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (!moveInto(evaluation, parsed.get.root, block, at) || !ecrs.context.setComponent!(doir.core.components.semantics.Pasted)(*store, paste, doir.core.components.semantics.Pasted([parsed.get.root]))) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return parsed.get.root;
}

// wrapper: the two ends of a block are the pastes a caller asks for by name; `pasteTextAt` is the one body
/// Pastes `text` as if a file at `path` were pasted at the end of `block` (`I-Paste`): its declarations follow the block's last entry, keyed after it (`C-Order`), and are located in `text` under `path`.
/// The full compiler appends the declarations given on its command line (`-D`) to the builtin block this way, so every level sees them.
/// Returns the root the text was parsed under, whose syntax errors stay on it, or invalid on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state, with strings and positions.
///   block = The block pasted into.
///   path = What diagnostics name the text.
///   text = The declarations, copied.
///
/// Returns: The root the text was parsed under.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable block = doir.core.parse.parse(store, strings, positions, "a : T\n").get.root;
/// assert(appendText(evaluation, block, "extra", "b : T\n") != ecrs.registry.invalidEntity);
/// immutable added = doir.core.strings.find(strings, "b");
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Name)(store, ecrs.context.getComponent!(doir.core.components.ast.Block)(store, block).related[1]).value == added);
/// ---
ecrs.registry.EntityId appendText(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char)[] path, const(char)[] text) {
	return pasteTextAt(evaluation, block, fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, block).related), path, text);
}

// wrapper: the two ends of a block are the pastes a caller asks for by name; `pasteTextAt` is the one body
/// Pastes `text` as if a file at `path` were pasted at the start of `block` (`I-Paste`): its declarations precede the block's first entry, keyed before it (`C-Order`), and are located in `text` under `path`.
/// Returns the root the text was parsed under, whose syntax errors stay on it, or invalid on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state, with strings and positions.
///   block = The block pasted into.
///   path = What diagnostics name the text.
///   text = The declarations, copied.
///
/// Returns: The root the text was parsed under.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable block = doir.core.parse.parse(store, strings, positions, "a : T\n").get.root;
/// assert(prependText(evaluation, block, "extra", "b : T\n") != ecrs.registry.invalidEntity);
/// immutable added = doir.core.strings.find(strings, "b");
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Name)(store, ecrs.context.getComponent!(doir.core.components.ast.Block)(store, block).related[0]).value == added);
/// ---
ecrs.registry.EntityId prependText(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char)[] path, const(char)[] text) {
	return pasteTextAt(evaluation, block, 0, path, text);
}

// Pastes `text`, located under `path`, into `block` at index `into`; the root it was parsed under, or invalid on refusal.
private ecrs.registry.EntityId pasteTextAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t into, const(char)[] path, const(char)[] text) {
	assert(evaluation.strings !is null, "pasting text with no strings");
	assert(evaluation.positions !is null, "pasting text with no positions");
	assert(into <= fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, block).related), "pasting past the block's end");

	auto owned = fp.string.clone(text);
	if (owned.isNull && text.length != 0) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	auto parsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, text, placementAt(evaluation, block, into));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, path, owned.isNull ? fp.string.String.init : owned.get)) {
		if (!owned.isNull) fp.string.free(owned.get);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	if (moveTo(evaluation, parsed.get.root, block, into)) return parsed.get.root;
	evaluation.refused = true;
	return ecrs.registry.invalidEntity;
}

// Pushes every paste declared in the subtree of each of `roots`, preorder, at `depth`; false on refusal.
private bool collect(ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] roots, size_t depth, ref fp.dynarray.DynamicArray!Paste pending) {
	auto store = evaluation.store;
	immutable paste = doir.core.strings.find(*evaluation.strings, "compiler.paste_file");
	if (paste == doir.core.strings.unnamed) return true;
	alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 1);
	foreach (root; roots)
		foreach (entity; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(store), root))
			if (auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, entity))
				if (call.name == paste && !ecrs.context.hasComponent!(doir.core.components.semantics.Pasted)(*store, entity) && !fp.dynarray.pushBack(pending, Paste(entity, depth))) return false;
	return true;
}

/// Pastes every file the pastes under `root` name, and those the pasted files name in turn (`I-Paste`).
/// A paste whose path is not a name bound to a string literal, or whose file cannot be read, is reported at it, as are pastes nested deeper than `IL-Nest`; the pasted file's syntax errors stay on the root it was parsed under, which `evaluation.files` lists.
/// Returns false on a refused allocation, which sets `evaluation.refused`; a reported paste does not fail it.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(pasteFiles(evaluation, ecrs.context.addEntity(store)));
/// assert(!evaluation.refused);
/// ---
bool pasteFiles(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	if (evaluation.strings is null || evaluation.positions is null) return true;
	fp.dynarray.DynamicArray!Paste pending;
	scope(exit) fp.dynarray.free(pending);
	ecrs.registry.EntityId[1] start = [root];
	if (!collect(evaluation, start[], 0, pending)) {
		evaluation.refused = true;
		return false;
	}
	for (size_t i = 0; i < fp.dynarray.size(pending); ++i) {
		immutable paste = pending[i];
		if (paste.depth >= doir.core.limits.maxNesting) {
			cast(void) doir.core.evaluation.report(evaluation, paste.declaration, diagnose.Kind.error, "I-Paste: pastes nest deeper than IL-Nest allows", depthHint); // a refusal sets `refused`
			continue;
		}
		immutable pasted = pasteOne(evaluation, paste.declaration);
		if (pasted == ecrs.registry.invalidEntity) {
			if (evaluation.refused) return false;
			continue;
		}
		// The pasted declarations now sit in the includer's block, after the paste.
		auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Parent)(*evaluation.store, paste.declaration).parent).related);
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) added;
		scope(exit) fp.dynarray.free(added);
		foreach (entity; entries)
			if (auto from = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(*evaluation.store, entity))
				if (from.root == pasted && !fp.dynarray.pushBack(added, entity)) {
					evaluation.refused = true;
					return false;
				}
		if (!collect(evaluation, fp.dynarray.slice(added), paste.depth + 1, pending)) {
			evaluation.refused = true;
			return false;
		}
	}
	return !evaluation.refused;
}

@system unittest {
	static import fp.testing;
	static import std.typecons;
	static immutable const(char)[] nestedText = "a : T = 1\nb : T = 2\n";
	static std.typecons.Nullable!(fp.string.String) readNested(const(char)[] path) @nogc nothrow {
		if (path == "sub/part.doir") return fp.string.clone(nestedText);
		return typeof(return).init;
	}
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "p : c = \"part.doir\"\n_ : T = compiler.paste_file(p)\n").get.root;
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addFile(evaluation, root, "sub/main.doir", fp.string.clone("x").get), "main file registers");
	evaluation.readFile = &readNested;
	assert(pasteFiles(evaluation, root), "pasteFiles succeeds on readable pasted file");
	assert(fp.dynarray.size(evaluation.diagnostics) == 0, "valid paste produces no diagnostics");
	assert(fp.dynarray.size(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related) == 4, "pasted declarations land in includer block");
}
