/// Module imports (`I-Import`, `I-Export`, `I-ExportPath`, `I-ExportNS`, `R-Merge`, `M-Freeze`, `Q-Cycle`): evaluates `std.import(path)` once per `(canonicalPath, level)` (`L-Tower`), freezes the imported root (`L-Freeze`), and builds an export-filtered projection block attached to the import site via `ImportedView`.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto joined = normalizePath("dir/sub/main.doir", "../lib/math.doir");
/// assert(!joined.isNull);
/// auto text = joined.get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.slice(text) == "dir/lib/math.doir");
/// ---
module doir.core.imports;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.locations;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.semantics;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- diagnostics hints -------------------------------------------------------

/// How to fix a `std.import` call whose path is not a comptime string (`I-Import`).
enum pathHint = "pass a comptime `std.null_terminated_string` path to `std.import`, as in `path : std.null_terminated_string = \"lib.doir\"`";

/// How to fix a `std.import` call whose target file cannot be read (`I-Import`).
enum readHint = "check that the path, relative to the importing file, names a readable DOIR file";

/// How to fix an imported file that contains syntax errors (`I-Import`).
enum syntaxHint = "fix the syntax errors in the imported file before importing it";

/// How to fix cyclic `std.import` dependencies (`Q-Cycle`).
enum importCycleHint = "break the cycle between these imported files by moving shared declarations into a third file";


// --- public API --------------------------------------------------------------

/// Resolves `relativePath` relative to `baseFile`'s directory and normalizes `.`, `..`, and path separators into forward slashes (`/`).
/// Returns an empty `Nullable` if allocation fails.
///
/// Params:
///   baseFile = Path of the file containing the import (may be empty).
///   relativePath = Path written in `std.import(path)`.
///
/// Returns: Owned normalized path string, or an empty `Nullable` on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto joined = normalizePath("a/b/main.doir", "./../c/lib.doir");
/// assert(!joined.isNull);
/// auto text = joined.get;
/// scope(exit) fp.string.free(text);
/// assert(fp.string.slice(text) == "a/c/lib.doir");
/// ---
std.typecons.Nullable!(fp.string.String) normalizePath(const(char)[] baseFile, const(char)[] relativePath) {
	fp.string.String combined;
	scope(exit) fp.string.free(combined);
	immutable absolute = isAbsolutePath(relativePath);
	if (!absolute) {
		size_t dirEnd = baseFile.length;
		while (dirEnd > 0 && baseFile[dirEnd - 1] != '/' && baseFile[dirEnd - 1] != '\\') --dirEnd;
		if (dirEnd > 0 && !fp.string.concatenate(combined, baseFile[0 .. dirEnd])) return typeof(return).init;
	}
	if (!fp.string.concatenate(combined, relativePath)) return typeof(return).init;
	return collapseSegments(fp.string.slice(combined));
}

/// Evaluates and freezes the file named by `rawPath` (relative to `site`'s file) for `site`'s level, caching the result once per `(canonicalPath, level)` (`I-Import`, `L-Tower`, `Q-Cycle`).
/// Returns the frozen imported root block, or `ecrs.registry.invalidEntity` on error or refusal.
///
/// Params:
///   evaluation = Active evaluation state.
///   site = The `std.import` call declaration entity.
///   rawPath = Path string passed to `std.import`.
///
/// Returns: Frozen imported module root entity, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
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
/// assert(importFile(evaluation, ecrs.context.addEntity(store), "missing_file_for_doctest.doir") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId importFile(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] rawPath) {
	if (evaluation.strings is null || evaluation.positions is null) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: cannot import without string and position tables", readHint);
		return ecrs.registry.invalidEntity;
	}
	const baseFile = filePathOf(evaluation, site);
	std.typecons.Nullable!(fp.string.String) resolved;
	resolved = normalizePath(baseFile, rawPath);
	if (resolved.isNull) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	auto fullPath = resolved.get;
	scope(exit) fp.string.free(fullPath);
	return importNormalized(evaluation, site, fp.string.slice(fullPath));
}

/// Evaluates or loads an already-normalized module path `canonical` for `site`'s level without re-resolving against `site`'s directory (`I-Import`, `L-Tower`, `Q-Cycle`).
///
/// Params:
///   evaluation = Active evaluation state.
///   site = The `std.import` call declaration entity.
///   canonical = Already-normalized canonical module path.
///
/// Returns: Frozen imported module root entity, or `ecrs.registry.invalidEntity` on failure.
///
/// Examples:
/// ---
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
/// assert(importNormalized(evaluation, ecrs.context.addEntity(store), "missing_normalized_for_doctest.doir") == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId importNormalized(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical) {
	if (evaluation.strings is null || evaluation.positions is null) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: cannot import without string and position tables", readHint);
		return ecrs.registry.invalidEntity;
	}
	immutable siteRoot = doir.core.modifiers.rootOf(*evaluation.store, site);
	immutable foundLevel = siteRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, siteRoot);
	immutable level = foundLevel == fp.pointer.notFound ? 0 : foundLevel;

	immutable cycleAt = findActiveImport(evaluation, canonical, level);
	if (cycleAt != fp.pointer.notFound) {
		reportImportCycle(evaluation, site, canonical, cycleAt);
		return ecrs.registry.invalidEntity;
	}
	immutable cached = findImportedModule(evaluation, canonical, level);
	if (cached != ecrs.registry.invalidEntity) return cached;

	if (!pushActiveImport(evaluation, site, canonical, level)) return ecrs.registry.invalidEntity;
	scope(exit) popActiveImport(evaluation);

	if (evaluation.importHook !is null)
		return loadThroughHook(evaluation, site, canonical, level);
	return loadStandalone(evaluation, site, canonical, level);
}

/// Builds the export-filtered projection block for `importedRoot` under `site` (`I-Export`, `I-ExportPath`, `I-ExportNS`), setting `Parent` of top-level entries to `enclosingBlock` so `R-Merge` merges them with sibling namespaces.
/// Returns the new projection root or `invalidEntity` on refusal.
///
/// Params:
///   evaluation = Active evaluation state.
///   site = The `std.import` call declaration entity owning the projection.
///   importedRoot = Frozen root block of the imported module.
///   enclosingBlock = Scope block containing `site` (defaults to `viewRoot` when `invalidEntity`).
///
/// Returns: New export projection block root, or `ecrs.registry.invalidEntity` on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable importedRoot = ecrs.context.addEntity(store);
/// cast(void) ecrs.context.addComponent!(doir.core.components.ast.Block)(store, importedRoot);
/// immutable view = buildExportView(evaluation, ecrs.context.addEntity(store), importedRoot);
/// assert(view != ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId buildExportView(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId importedRoot, ecrs.registry.EntityId enclosingBlock = ecrs.registry.invalidEntity) {
	auto store = evaluation.store;
	immutable viewRoot = doir.core.evaluation.createEntity(evaluation, site);
	if (viewRoot == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!ecrs.context.setComponent!(doir.core.components.ast.Block)(*store, viewRoot, doir.core.components.ast.Block.init)
		|| !ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, viewRoot, doir.core.components.semantics.MadeFor([site]))
		|| !doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, viewRoot)
		|| !doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, viewRoot)) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	immutable logicalParent = enclosingBlock == ecrs.registry.invalidEntity ? viewRoot : enclosingBlock;
	if (!projectBlock(evaluation, site, importedRoot, viewRoot, logicalParent, false, 0)) return ecrs.registry.invalidEntity;
	return viewRoot;
}


// --- package helpers ---------------------------------------------------------

/// `HostServices` entry for `std.import(path)` (`I-Import`).
package(doir.core) extern(C) doir.core.host.HookResult importHook(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	assert(host !is null, "importHook called with no evaluation");
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	const given = arguments is null ? null : arguments[0 .. count];
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.bytes) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "I-Import: `std.import` requires a comptime string path", pathHint);
		return doir.core.host.HookResult.failed;
	}
	if (evaluation.strings is null) return doir.core.host.HookResult.pending;
	const rawPath = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) given[0].bits));
	if (evaluation.profile == doir.core.profile.Profile.core && doir.core.profile.namesStandard(rawPath)) {
		cast(void) doir.core.evaluation.report(*evaluation, site, diagnose.Kind.error, "P-Core: this brings in standard.doir, and std is built into the core profile, every one of its names there without it", doir.core.profile.fullCompilerHint);
		return doir.core.host.HookResult.failed;
	}
	immutable importedRoot = importFile(*evaluation, site, rawPath);
	if (importedRoot == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;
	auto store = evaluation.store;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, site);
	immutable enclosingBlock = parent is null ? ecrs.registry.invalidEntity : parent.parent;
	immutable viewRoot = buildExportView(*evaluation, site, importedRoot, enclosingBlock);
	if (viewRoot == ecrs.registry.invalidEntity) return doir.core.host.HookResult.failed;

	if (!ecrs.context.setComponent!(doir.core.components.semantics.ImportedView)(*store, site, doir.core.components.semantics.ImportedView([importedRoot, viewRoot]))
		|| !doir.core.evaluation.wrote!(doir.core.components.semantics.ImportedView)(*evaluation, site)) {
		evaluation.refused = true;
		return doir.core.host.HookResult.failed;
	}
	if (enclosingBlock != ecrs.registry.invalidEntity) {
		if (ecrs.context.hasComponent!(doir.core.components.semantics.NameIndex)(*store, enclosingBlock)) {
			cast(void) ecrs.context.removeComponent!(doir.core.components.semantics.NameIndex)(*store, enclosingBlock);
			++evaluation.nameIndexEpoch;
		}
		cast(void) doir.core.resolution.indexOf(*evaluation, enclosingBlock);
	}
	*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}


// --- helpers -----------------------------------------------------------------

private bool isAbsolutePath(const(char)[] path) {
	if (path.length == 0) return false;
	if (path[0] == '/' || path[0] == '\\') return true;
	return path.length >= 3 && path[1] == ':' && (path[2] == '/' || path[2] == '\\');
}

private std.typecons.Nullable!(fp.string.String) collapseSegments(const(char)[] raw) {
	immutable leadingSlash = raw.length > 0 && (raw[0] == '/' || raw[0] == '\\');
	fp.dynarray.DynamicArray!(const(char)[]) segments;
	scope(exit) fp.dynarray.free(segments);
	size_t index = 0;
	while (index < raw.length) {
		while (index < raw.length && (raw[index] == '/' || raw[index] == '\\')) ++index;
		if (index >= raw.length) break;
		immutable start = index;
		while (index < raw.length && raw[index] != '/' && raw[index] != '\\') ++index;
		const part = raw[start .. index];
		if (part == ".") continue;
		if (part == "..") {
			immutable depth = fp.dynarray.size(segments);
			if (depth > 0 && segments[depth - 1] != "..") {
				fp.dynarray.removeLast(segments);
				continue;
			}
			if (leadingSlash) continue;
		}
		if (!fp.dynarray.pushBack(segments, part)) return typeof(return).init;
	}
	fp.string.String result;
	if (leadingSlash && !fp.string.append(result, '/')) {
		fp.string.free(result);
		return typeof(return).init;
	}
	foreach (position, part; fp.dynarray.slice(segments)) {
		if ((position > 0 && !fp.string.append(result, '/')) || !fp.string.concatenate(result, part)) {
			fp.string.free(result);
			return typeof(return).init;
		}
	}
	return typeof(return)(result);
}

private const(char)[] filePathOf(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	auto at = doir.core.locations.rootRange(*evaluation.store, entity);
	if (!at.isNull)
		if (auto file = doir.core.evaluation.fileOf(evaluation, at.get.root))
			return fp.string.slice(file.path);
	immutable root = doir.core.modifiers.rootOf(*evaluation.store, entity);
	if (root != ecrs.registry.invalidEntity)
		if (auto file = doir.core.evaluation.fileOf(evaluation, root))
			return fp.string.slice(file.path);
	return null;
}

private size_t findActiveImport(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] path, size_t level) {
	foreach (index, ref active; fp.dynarray.slice(evaluation.importing))
		if (active.level == level && fp.string.slice(active.path) == path) return index;
	return fp.pointer.notFound;
}

private ecrs.registry.EntityId findImportedModule(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] path, size_t level) {
	foreach (ref item; fp.dynarray.slice(evaluation.imports))
		if (item.level == level && fp.string.slice(item.path) == path) return item.root;
	return ecrs.registry.invalidEntity;
}

private bool pushActiveImport(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] path, size_t level) {
	std.typecons.Nullable!(fp.string.String) copy;
	copy = fp.string.clone(path);
	if (copy.isNull && path.length > 0) {
		evaluation.refused = true;
		return false;
	}
	auto owned = copy.isNull ? fp.string.String.init : copy.get;
	if (fp.dynarray.pushBack(evaluation.importing, doir.core.evaluation.ActiveImport([site], level, owned))) return true;
	fp.string.free(owned);
	evaluation.refused = true;
	return false;
}

private void popActiveImport(ref doir.core.evaluation.Evaluation evaluation) {
	immutable count = fp.dynarray.size(evaluation.importing);
	assert(count > 0, "popping empty active import stack");
	fp.string.free(evaluation.importing[count - 1].path);
	fp.dynarray.removeLast(evaluation.importing);
}

private bool recordImportedModule(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path, size_t level) {
	if (findImportedModule(evaluation, path, level) == root) return true;
	std.typecons.Nullable!(fp.string.String) copy;
	copy = fp.string.clone(path);
	if (copy.isNull && path.length > 0) {
		evaluation.refused = true;
		return false;
	}
	auto owned = copy.isNull ? fp.string.String.init : copy.get;
	if (fp.dynarray.pushBack(evaluation.imports, doir.core.evaluation.ImportedModule([root], level, owned))) return true;
	fp.string.free(owned);
	evaluation.refused = true;
	return false;
}

private void reportImportCycle(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] path, size_t from) {
	fp.string.String message;
	fp.dynarray.DynamicArray!(doir.core.diagnostics.Related) related;
	scope(exit) {
		fp.string.free(message);
		fp.dynarray.free(related);
	}
	bool built = fp.string.concatenate(message, "Q-Cycle: importing `") && fp.string.concatenate(message, path) && fp.string.concatenate(message, "` forms a cycle");
	auto active = fp.dynarray.slice(evaluation.importing)[from .. $];
	foreach (ref item; active)
		if (item.site != ecrs.registry.invalidEntity && item.site != site)
			built = built && fp.dynarray.pushBack(related, doir.core.diagnostics.Related([item.site], "part of the import cycle here"));
	if (!built) {
		evaluation.refused = true;
		return;
	}
	cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, fp.string.slice(message), importCycleHint, fp.dynarray.slice(related));
}

private ecrs.registry.EntityId loadThroughHook(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical, size_t level) {
	immutable root = evaluation.importHook(evaluation.importContext, site, canonical, level);
	if (root == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	if (!recordImportedModule(evaluation, root, canonical, level)) return ecrs.registry.invalidEntity;
	return root;
}

// Evaluates and freezes `root` in isolated stack and state buffers, merging answered states back on exit.
private bool evaluateImportedRoot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	fp.dynarray.DynamicArray!(doir.core.evaluation.Frame) savedStack;
	savedStack = evaluation.stack;
	fp.dynarray.DynamicArray!(doir.core.evaluation.State) savedStates;
	savedStates = evaluation.states;
	doir.core.evaluation.QueryStateFrame* savedQueryStates;
	savedQueryStates = evaluation.activeQueryStates;
	evaluation.stack = typeof(evaluation.stack).init;
	evaluation.states = typeof(evaluation.states).init;
	evaluation.activeQueryStates = null;
	scope(exit) {
		mergeImportedStates(savedStates, evaluation.states, evaluation.refused);
		fp.dynarray.free(evaluation.stack);
		fp.dynarray.free(evaluation.states);
		evaluation.stack = savedStack;
		evaluation.states = savedStates;
		evaluation.activeQueryStates = savedQueryStates;
	}
	if (!doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, root))
		return false;
	return doir.core.modifiers.freeze(evaluation, root);
}

private ecrs.registry.EntityId loadStandalone(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical, size_t level) @trusted {
	auto text = doir.core.evaluation.readSourceFile(evaluation, canonical);
	if (text.isNull) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: the imported file cannot be read", readHint);
		return ecrs.registry.invalidEntity;
	}
	if (doir.core.modules.isBinaryModulePath(canonical)) {
		auto bytes = text.get;
		scope(exit) fp.string.free(bytes);
		immutable binRoot = doir.core.modules.loadModuleInterface(evaluation, site, cast(const(ubyte)[]) fp.string.slice(bytes), canonical, level);
		if (binRoot == ecrs.registry.invalidEntity || !recordImportedModule(evaluation, binRoot, canonical, level))
			return ecrs.registry.invalidEntity;
		return binRoot;
	}
	doir.core.evaluation.WriteLog* savedWrites;
	savedWrites = evaluation.writes;
	immutable savedCreate = evaluation.demand.createEntity;
	immutable savedDemand = evaluation.demand.ensureEvaluated;
	immutable savedOwner = evaluation.logOwner;
	immutable savedProgram = evaluation.program;
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedPendingReason = evaluation.pendingReason;
	evaluation.writes = null;
	evaluation.demand.createEntity = null;
	evaluation.demand.ensureEvaluated = null;
	evaluation.logOwner = ecrs.registry.invalidEntity;
	evaluation.program = ecrs.registry.invalidEntity;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	scope(exit) {
		evaluation.writes = savedWrites;
		evaluation.demand.createEntity = savedCreate;
		evaluation.demand.ensureEvaluated = savedDemand;
		evaluation.logOwner = savedOwner;
		evaluation.program = savedProgram;
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedPendingReason;
	}

	auto parsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, fp.string.slice(text.get));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, canonical, text.get)) {
		fp.string.free(text.get);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	immutable root = parsed.get.root;
	if (ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(*evaluation.store, root)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: the imported file contains syntax errors", syntaxHint);
		return ecrs.registry.invalidEntity;
	}
	if (!recordImportedModule(evaluation, root, canonical, level)) return ecrs.registry.invalidEntity;
	if (!doir.core.paste.pasteFiles(evaluation, root)) return ecrs.registry.invalidEntity;
	return evaluateImportedRoot(evaluation, root) ? root : ecrs.registry.invalidEntity;
}

private void mergeImportedStates(ref fp.dynarray.DynamicArray!(doir.core.evaluation.State) savedStates, ref const fp.dynarray.DynamicArray!(doir.core.evaluation.State) importedStates, ref bool refused) {
	immutable importedCount = fp.dynarray.size(importedStates);
	if (importedCount == 0) return;
	immutable previousCount = fp.dynarray.size(savedStates);
	if (importedCount > previousCount) {
		if (fp.dynarray.growToSize(savedStates, importedCount) is null) {
			refused = true;
			return;
		}
		fp.dynarray.slice(savedStates)[previousCount .. importedCount] = doir.core.evaluation.State.unasked;
	}
	auto destination = fp.dynarray.slice(savedStates);
	foreach (index, state; fp.dynarray.slice(importedStates))
		if (state != doir.core.evaluation.State.unasked && destination[index] == doir.core.evaluation.State.unasked)
			destination[index] = state;
}

// bounded: `doir.core.limits.maxNesting`, the maximum namespace nesting depth
private bool hasAnyExport(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, size_t depth) {
	if (depth > doir.core.limits.maxNesting) return false;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, block);
	if (entries is null) return false;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		immutable flags = doir.core.types.flagsAt(evaluation, entry, doir.core.positions.end);
		if ((flags & doir.core.components.ast.Flags.Export) != 0) return true;
		if ((flags & doir.core.components.ast.Flags.Namespace) != 0 && hasAnyExport(evaluation, entry, depth + 1)) return true;
	}
	return false;
}

private bool addProjectedAlias(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId logicalParent, ecrs.registry.EntityId original, doir.core.strings.StringId name, bool fromExportedNamespace) {
	auto store = evaluation.store;
	immutable aliasEntity = doir.core.evaluation.createEntity(evaluation, site);
	if (aliasEntity == ecrs.registry.invalidEntity) return false;
	bool written = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, aliasEntity, doir.core.components.ast.Name(name))
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, aliasEntity, doir.core.components.ast.Parent([logicalParent]))
		&& ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, aliasEntity, doir.core.components.ast.Alias([original]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, aliasEntity, doir.core.components.semantics.MadeFor([site]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.ImportProxy)(*store, aliasEntity, doir.core.components.semantics.ImportProxy([original], fromExportedNamespace))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, aliasEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, aliasEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, aliasEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, aliasEntity)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.ImportProxy)(evaluation, aliasEntity);
	if (written) {
		auto block = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, targetBlock);
		written = fp.dynarray.pushBack(block.related, aliasEntity);
	}
	if (!written) evaluation.refused = true;
	return written;
}

private ecrs.registry.EntityId addProjectedNamespace(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId logicalParent, ecrs.registry.EntityId original, doir.core.strings.StringId name, bool exported, bool fromExportedNamespace) {
	auto store = evaluation.store;
	immutable proxy = doir.core.evaluation.createEntity(evaluation, site);
	if (proxy == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable uint nsFlags = doir.core.components.ast.Flags.Namespace | (exported ? doir.core.components.ast.Flags.Export : 0);
	bool written = ecrs.context.setComponent!(doir.core.components.ast.Name)(*store, proxy, doir.core.components.ast.Name(name))
		&& ecrs.context.setComponent!(doir.core.components.ast.Parent)(*store, proxy, doir.core.components.ast.Parent([logicalParent]))
		&& ecrs.context.setComponent!(doir.core.components.ast.Flags)(*store, proxy, doir.core.components.ast.Flags(nsFlags))
		&& ecrs.context.setComponent!(doir.core.components.ast.Block)(*store, proxy, doir.core.components.ast.Block.init)
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, proxy, doir.core.components.semantics.MadeFor([site]))
		&& ecrs.context.setComponent!(doir.core.components.semantics.ImportProxy)(*store, proxy, doir.core.components.semantics.ImportProxy([original], fromExportedNamespace))
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Name)(evaluation, proxy)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Parent)(evaluation, proxy)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Flags)(evaluation, proxy)
		&& doir.core.evaluation.wrote!(doir.core.components.ast.Block)(evaluation, proxy)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, proxy)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.ImportProxy)(evaluation, proxy);
	if (written) {
		auto block = &ecrs.context.getForWriting!(doir.core.components.ast.Block)(*store, targetBlock);
		written = fp.dynarray.pushBack(block.related, proxy);
	}
	if (!written) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	return proxy;
}

// bounded: `doir.core.limits.maxNesting`, the maximum namespace nesting depth
private bool projectBlock(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId sourceBlock, ecrs.registry.EntityId targetBlock, ecrs.registry.EntityId logicalParent, bool inheritedExport, size_t depth) {
	if (depth > doir.core.limits.maxNesting) return true;
	auto store = evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, sourceBlock);
	if (entries is null) return true;
	immutable count = fp.dynarray.size(entries.related);
	foreach (index; 0 .. count) {
		immutable entry = ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, sourceBlock).related[index];
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		if (named is null) continue;
		immutable flags = doir.core.types.flagsAt(evaluation, entry, doir.core.positions.end);
		immutable isSpace = (flags & doir.core.components.ast.Flags.Namespace) != 0;
		immutable isInternal = (flags & doir.core.components.ast.Flags.Internal) != 0;
		immutable isExported = (flags & doir.core.components.ast.Flags.Export) != 0 || (inheritedExport && !isInternal);
		if (isSpace) {
			if (!isExported && !hasAnyExport(evaluation, entry, depth + 1)) continue;
			immutable proxy = addProjectedNamespace(evaluation, site, targetBlock, logicalParent, entry, named.value, isExported, inheritedExport);
			if (proxy == ecrs.registry.invalidEntity) return false;
			if (!projectBlock(evaluation, site, entry, proxy, proxy, isExported, depth + 1)) return false;
		} else if (isExported) {
			if (!addProjectedAlias(evaluation, site, targetBlock, logicalParent, entry, named.value, inheritedExport)) return false;
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import fp.testing;

	private struct MockFile {
		const(char)[] path;
		const(char)[] content;
	}

	private __gshared const(MockFile)[] mockFiles;

	private std.typecons.Nullable!(fp.string.String) readMockFile(const(char)[] path) @nogc nothrow {
		foreach (entry; mockFiles)
			if (entry.path == path) return fp.string.clone(entry.content);
		return typeof(return).init;
	}

	private enum string miniPrelude = "type : type = {}\n"
		~ "u8_base : type\n"
		~ "u64_base : type\n"
		~ "deduced_type : type = {}\n"
		~ "compiler : namespace = {\n"
		~ "\tpointer : (T: type) -> type\n"
		~ "\tbuilder : namespace = {\n"
		~ "\t\tapply_flag : (target: type, flag_bit: u64_base) -> type\n"
		~ "\t}\n"
		~ "}\n"
		~ "c_str_base : type = compiler.pointer(u8_base)\n"
		~ "std : namespace = {\n"
		~ "\tnull_terminated_string : alias = c_str_base\n"
		~ "\tu8 : alias = u8_base\n"
		~ "\timport : (path: c_str_base) -> u8_base\n"
		~ "\treturn : (T: deduced type, value: T) -> T\n"
		~ "\tmeta : namespace = {\n"
		~ "\t\ttypes : namespace = {\n"
		~ "\t\t\tpacked : (T: type) -> type = {\n"
		~ "\t\t\t\tbit : u64_base = 128\n"
		~ "\t\t\t\tout : type = compiler.builder.apply_flag(T, bit)\n"
		~ "\t\t\t\t_ : _ = std.return(out)\n"
		~ "\t\t\t}\n"
		~ "\t\t}\n"
		~ "\t}\n"
		~ "}\n";

	private bool hasDiagnosticTag(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] tag) {
		foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics))
			if (fp.string.contains(fp.string.slice(diagnostic.message), tag)) return true;
		return false;
	}

	private bool runImportCase(const(char)[] mainSource, const(MockFile)[] files, ref doir.core.evaluation.Evaluation evaluation, ref ecrs.context.Context store, ref doir.core.strings.Strings strings, ref doir.core.positions.Positions positions) {
		mockFiles = files;
		evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
		evaluation.readFile = &readMockFile;
		auto parsedMain = doir.core.parse.parse(store, strings, positions, mainSource);
		auto parsedPrelude = doir.core.parse.parse(store, strings, positions, miniPrelude);
		if (parsedMain.isNull || parsedPrelude.isNull) return false;
		immutable u8Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsedPrelude.get.root).related[1];
		immutable u64Entity = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, parsedPrelude.get.root).related[2];
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u8Entity) = doir.core.components.ast.TypeDefinition(8, 8);
		*ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u64Entity) = doir.core.components.ast.TypeDefinition(64, 64);
		auto mainText = fp.string.clone(mainSource).get;
		auto preludeText = fp.string.clone(miniPrelude).get;
		if (!doir.core.evaluation.addFile(evaluation, parsedMain.get.root, "main.doir", mainText)
			|| !doir.core.evaluation.addFile(evaluation, parsedPrelude.get.root, "prelude.doir", preludeText)
			|| !doir.core.evaluation.addLevel(evaluation, parsedMain.get.root)
			|| !doir.core.evaluation.addLevel(evaluation, parsedPrelude.get.root))
			return false;
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, parsedPrelude.get.root);
		cast(void) doir.core.modifiers.freeze(evaluation, parsedPrelude.get.root);
		cast(void) doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, parsedMain.get.root);
		return true;
	}
}

@system unittest {
	// Path normalization collapses `.`, `..`, and backslashes cleanly while preserving leading `..`.
	auto first = normalizePath("a/b/main.doir", "../lib/./math.doir").get;
	scope(exit) fp.string.free(first);
	assert(fp.string.slice(first) == "a/lib/math.doir", "relative parent segment collapses");

	auto second = normalizePath("main.doir", "../../std/standard.doir").get;
	scope(exit) fp.string.free(second);
	assert(fp.string.slice(second) == "../../std/standard.doir", "leading parent segments stay intact");

	auto third = normalizePath("a\\b\\main.doir", "sub\\mod.doir").get;
	scope(exit) fp.string.free(third);
	assert(fp.string.slice(third) == "a/b/sub/mod.doir", "backslashes normalize to forward slashes");

	// Refused allocation inside normalizePath returns null without leaking.
	auto limited = fp.testing.limitAllocations(0);
	const failed = normalizePath("a/b.doir", "c.doir");
	fp.testing.restoreAllocator(limited);
	assert(failed.isNull, "normalizePath returns null on refused allocation");
}

@system unittest {
	// Forward reference before `std.import` (`R-Order`), duplicate idempotent import, `I-Export`, `I-ExportPath`, `I-ExportNS`, `M-Freeze`, and `Q-Cycle`.
	static immutable MockFile[1] libFiles = [MockFile("lib.doir",
		"hidden : std.u8 = 1\n"
		~ "export shown : std.u8 = 2\n"
		~ "export record : type = {}\n"
		~ "outer : namespace = {\n"
		~ "\texport reachable : std.u8 = 3\n"
		~ "\tunreachable : std.u8 = 4\n"
		~ "}\n"
		~ "export merged : namespace = {\n"
		~ "\titem : std.u8 = 5\n"
		~ "}\n")];

	// Valid forward reference + duplicate idempotent import produces zero diagnostics.
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		immutable ok = runImportCase(
			"a : std.u8 = shown\nb : std.u8 = outer.reachable\nc : std.u8 = merged.item\n"
			~ "p1 : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p1)\n"
			~ "p2 : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p2)\n",
			libFiles[], evaluation, store, strings, positions);
		assert(ok, "valid import case runs");
		assert(fp.dynarray.size(evaluation.diagnostics) == 0, "valid forward and duplicate imports produce no errors");
	}

	// Unexported top-level name reports `I-Export`.
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		assert(runImportCase("p : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p)\nx : std.u8 = hidden\n", libFiles[], evaluation, store, strings, positions), "I-Export case runs");
		assert(hasDiagnosticTag(evaluation, "I-Export"), "unexported name reports I-Export");
	}

	// Unexported member inside partially-exported namespace reports `I-ExportPath`.
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		assert(runImportCase("p : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p)\nx : std.u8 = outer.unreachable\n", libFiles[], evaluation, store, strings, positions), "I-ExportPath case runs");
		assert(hasDiagnosticTag(evaluation, "I-ExportPath"), "unexported member on path reports I-ExportPath");
	}

	// Propagated exported namespace colliding with local namespace reports `I-ExportNS` and `R-Merge`.
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		assert(runImportCase("p : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p)\nmerged : namespace = {\n\titem : std.u8 = 9\n}\n", libFiles[], evaluation, store, strings, positions), "I-ExportNS case runs");
		assert(hasDiagnosticTag(evaluation, "I-ExportNS"), "exported namespace collision reports I-ExportNS");
		assert(hasDiagnosticTag(evaluation, "R-Merge"), "exported namespace collision reports R-Merge");
	}
}

@system unittest {
	// Modifying an imported type reports `M-Freeze` (`I-Import`), cyclic imports report `Q-Cycle`, and two levels get distinct copies (`L-Tower`).
	static immutable MockFile[1] freezeFiles = [MockFile("lib.doir", "export record : type = {}\n")];
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		assert(runImportCase("p : std.null_terminated_string = \"lib.doir\"\n_ : _ = std.import(p)\n_ : type = std.meta.types.packed(record)\n", freezeFiles[], evaluation, store, strings, positions), "M-Freeze case runs");
		assert(hasDiagnosticTag(evaluation, "M-Freeze"), "modifying imported type reports M-Freeze");
		assert(hasDiagnosticTag(evaluation, "I-Import"), "modifying imported type cites I-Import");
	}

	static immutable MockFile[2] cycleFiles = [
		MockFile("a.doir", "p : std.null_terminated_string = \"b.doir\"\n_ : _ = std.import(p)\n"),
		MockFile("b.doir", "p : std.null_terminated_string = \"a.doir\"\n_ : _ = std.import(p)\n"),
	];
	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		doir.core.evaluation.Evaluation evaluation;
		scope(exit) doir.core.evaluation.free(evaluation);
		assert(runImportCase("p : std.null_terminated_string = \"a.doir\"\n_ : _ = std.import(p)\n", cycleFiles[], evaluation, store, strings, positions), "Q-Cycle case runs");
		assert(hasDiagnosticTag(evaluation, "Q-Cycle"), "cyclic imports report Q-Cycle");
	}

	// Importing the same file into two different levels produces two separate frozen roots (`L-Tower`).
	{
		mockFiles = freezeFiles[];
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		doir.core.strings.Strings strings;
		scope(exit) doir.core.strings.free(strings);
		doir.core.positions.Positions positions;
		scope(exit) doir.core.positions.free(positions);
		auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
		scope(exit) doir.core.evaluation.free(evaluation);
		evaluation.readFile = &readMockFile;
		immutable levelZero = doir.core.parse.parse(store, strings, positions, "x : std.u8 = 1\n").get.root;
		immutable levelOne = doir.core.parse.parse(store, strings, positions, "y : std.u8 = 2\n").get.root;
		immutable preludeRoot = doir.core.parse.parse(store, strings, positions, miniPrelude).get.root;
		assert(doir.core.evaluation.addLevel(evaluation, levelZero), "add level 0");
		assert(doir.core.evaluation.addLevel(evaluation, levelOne), "add level 1");
		assert(doir.core.evaluation.addLevel(evaluation, preludeRoot), "add prelude level");
		immutable siteZero = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, levelZero).related[0];
		immutable siteOne = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, levelOne).related[0];
		immutable rootZero = importFile(evaluation, siteZero, "lib.doir");
		immutable rootOne = importFile(evaluation, siteOne, "lib.doir");
		assert(rootZero != ecrs.registry.invalidEntity, "level 0 import succeeds");
		assert(rootOne != ecrs.registry.invalidEntity, "level 1 import succeeds");
		assert(rootZero != rootOne, "distinct levels get distinct imported copies");
		assert(importFile(evaluation, siteZero, "lib.doir") == rootZero, "same level reuses cached import");
	}
}
