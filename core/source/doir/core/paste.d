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

static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import fp.tree;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;
static import ecrs.tree;

static import doir.core.limits;
static import doir.core.locations;
static import doir.core.parse;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// How to fix a paste whose path is not a name bound to a string literal.
enum pathHint = "name a declaration in this block bound to a string literal, as in `path : std.c_string = \"file.doir\"`; a paste is done before evaluation, so its path cannot be computed";

/// How to fix a paste of a file that cannot be read.
enum readHint = "check that the path, relative to the file the paste is in, names a readable DOIR file";

/// How to fix pastes nested past `IL-Nest`.
enum depthHint = "paste fewer files inside one another, or check that no file pastes itself";

private struct Paste {
	EntityId declaration;
	size_t depth;
}

// The string a paste's argument is bound to: the entry of its block named by the argument that holds a string literal; null if there is none.
private const(char)[] pathOf(ref doir.core.evaluation.Evaluation evaluation, EntityId paste) {
	auto store = evaluation.store;
	auto arguments = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*store, paste);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, paste);
	if (arguments is null || fp.dynarray.length(arguments.names.p) != 1 || parent is null) return null;
	immutable name = arguments.names.p[0];
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, parent.parent);
	if (block is null) return null;
	foreach (e; fp.dynarray.slice(block.related)) {
		auto named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, e);
		auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*store, e);
		if (named !is null && named.value == name && value !is null && value.kind == doir.core.components.ast.ConstantVal.Kind.bytes)
			return doir.core.strings.text(*evaluation.strings, value.bytesValue);
	}
	return null;
}

// The path of the file to paste: `path` relative to the directory of the file `paste` is in; an owned fp string, null on refusal.
private char* resolvedPath(ref doir.core.evaluation.Evaluation evaluation, EntityId paste, const(char)[] path) {
	const(char)[] directory = null;
	auto at = doir.core.locations.rootRange(*evaluation.store, paste);
	if (!at.isNull)
		if (auto file = doir.core.evaluation.fileOf(evaluation, at.get.root)) {
			const including = fp.string.slice(file.path);
			size_t end = including.length;
			while (end > 0 && including[end - 1] != '/' && including[end - 1] != '\\') --end;
			directory = including[0 .. end];
		}
	char* joined = null;
	if (fp.string.concatenate(joined, directory) && fp.string.concatenate(joined, path)) return joined;
	fp.string.free(joined);
	return null;
}

// Where in `block` the declarations pasted after `paste` are keyed: under the block, after the paste, before the entry after it.
private doir.core.parse.Placement placementAfter(ref doir.core.evaluation.Evaluation evaluation, EntityId block, size_t at) {
	auto store = evaluation.store;
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related);
	doir.core.parse.Placement placement;
	if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, block)) placement.under = key.at;
	if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[at])) placement.after = key.at;
	if (at + 1 < entries.length)
		if (auto key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, entries[at + 1])) placement.before = key.at;
	return placement;
}

// Moves the declarations parsed under `pastedRoot` into `block` right after its entry `at`, marking each with where it came from; false on refusal.
private bool moveInto(ref doir.core.evaluation.Evaluation evaluation, EntityId pastedRoot, EntityId block, size_t at) {
	auto store = evaluation.store;
	auto moved = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, pastedRoot);
	auto items = fp.dynarray.slice(moved.related);
	immutable count = items.length;
	if (count > 0) {
		auto dest = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, block);
		auto slot = fp.dynarray.insertUninitialized(dest.related, at + 1, count);
		if (slot is null) return false;
		foreach (k, e; items) {
			slot[k] = e;
			if (!ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, e, doir.core.components.ast.Parent([block]))
				|| !ecrs.context.setComponent!(doir.core.components.semantics.PastedFrom)(*store, e, doir.core.components.semantics.PastedFrom([pastedRoot]))) {
				fp.dynarray.removeRange(ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, block).related, at + 1, count);
				return false;
			}
		}
	}
	fp.dynarray.clear(moved.related);
	// A paste adds names, so an index built before it is stale.
	return !ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, block) || ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, block);
}

// Pastes the file `paste` names into its block; the root it was parsed under, or invalid if it could not be, reported.
private EntityId pasteOne(ref doir.core.evaluation.Evaluation evaluation, EntityId paste) {
	auto store = evaluation.store;
	const path = pathOf(evaluation, paste);
	if (path is null) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "I-Paste: this paste's path is not a name bound to a string literal", pathHint); // a refusal sets `refused`
		return invalidEntity;
	}
	// std is built into the core profile, so pasting standard.doir would declare it twice (P-Core).
	if (doir.core.profile.namesStandard(path)) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "P-Core: this brings in standard.doir, and std is built into the core profile, every one of its names there without it", doir.core.profile.fullCompilerHint); // a refusal sets `refused`
		return invalidEntity;
	}
	char* full = resolvedPath(evaluation, paste, path);
	if (full is null) {
		evaluation.refused = true;
		return invalidEntity;
	}
	scope(exit) fp.string.free(full);
	auto text = evaluation.readFile(fp.string.slice(full));
	if (text.isNull) {
		cast(void) doir.core.evaluation.report(evaluation, paste, diagnose.Kind.error, "I-Paste: the file this paste names cannot be read", readHint); // a refusal sets `refused`
		return invalidEntity;
	}
	immutable block = ecrs.context.getComponent!(doir.core.components.ast.Parent)(*store, paste).parent;
	immutable at = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, block).related), paste);
	assert(at != fp.pointer.notFound, "doir.core.paste: a paste missing from its block (WF-Par)");
	auto parsed = doir.core.parse.parse(*store, *evaluation.strings, *evaluation.positions, fp.string.slice(text.get), placementAfter(evaluation, block, at));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, fp.string.slice(full), text.get)) {
		fp.string.free(text.get);
		evaluation.refused = true;
		return invalidEntity;
	}
	if (!moveInto(evaluation, parsed.get.root, block, at) || !ecrs.context.setComponent!(doir.core.components.semantics.Pasted)(*store, paste, doir.core.components.semantics.Pasted([parsed.get.root]))) {
		evaluation.refused = true;
		return invalidEntity;
	}
	return parsed.get.root;
}

// Pushes every paste declared in the subtree of each of `roots`, preorder, at `depth`; false on refusal.
private bool collect(ref doir.core.evaluation.Evaluation evaluation, const(EntityId)[] roots, size_t depth, ref Paste* pending) {
	auto store = evaluation.store;
	immutable paste = doir.core.strings.find(*evaluation.strings, "compiler.paste_file");
	if (paste == doir.core.strings.unnamed) return true;
	alias Tree = ecrs.tree.View!(doir.core.components.ast.Block, doir.core.limits.maxNesting + 1);
	foreach (root; roots)
		foreach (e; fp.tree.nodes!(fp.tree.Order.preorder)(Tree(store), root))
			if (auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*store, e))
				if (call.name == paste && !ecrs.context.hasComponent!(doir.core.components.semantics.Pasted)(*store, e) && !fp.dynarray.pushBack(pending, Paste(e, depth))) return false;
	return true;
}

/// Pastes every file the pastes under `root` name, and those the pasted files name in turn (`I-Paste`).
/// A paste whose path is not a name bound to a string literal, or whose file cannot be read, is reported at it, as are pastes nested deeper than `IL-Nest`; the pasted file's syntax errors stay on the root it was parsed under, which `evaluation.files` lists.
/// Returns false on a refused allocation, which sets `evaluation.refused`; a reported paste does not fail it.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(pasteFiles(evaluation, ecrs.context.addEntity(store)) && !evaluation.refused);
/// ---
bool pasteFiles(ref doir.core.evaluation.Evaluation evaluation, EntityId root) {
	if (evaluation.strings is null || evaluation.positions is null) return true;
	Paste* pending = null;
	scope(exit) fp.dynarray.free(pending);
	EntityId[1] start = [root];
	if (!collect(evaluation, start[], 0, pending)) {
		evaluation.refused = true;
		return false;
	}
	for (size_t i = 0; i < fp.dynarray.length(pending); ++i) {
		immutable paste = pending[i];
		if (paste.depth >= doir.core.limits.maxNesting) {
			cast(void) doir.core.evaluation.report(evaluation, paste.declaration, diagnose.Kind.error, "I-Paste: pastes nest deeper than IL-Nest allows", depthHint); // a refusal sets `refused`
			continue;
		}
		immutable pasted = pasteOne(evaluation, paste.declaration);
		if (pasted == invalidEntity) {
			if (evaluation.refused) return false;
			continue;
		}
		// The pasted declarations now sit in the includer's block, after the paste.
		auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*evaluation.store, ecrs.context.getComponent!(doir.core.components.ast.Parent)(*evaluation.store, paste.declaration).parent).related);
		EntityId* added = null;
		scope(exit) fp.dynarray.free(added);
		foreach (e; entries)
			if (auto from = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(*evaluation.store, e))
				if (from.root == pasted && !fp.dynarray.pushBack(added, e)) {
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
