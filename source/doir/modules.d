/// Unified library linking (`doir module`) and `.bin.doir` humanization (`doir module --humanize`) (`roadmap.md` Phase 11).
/// `buildUnifiedModule` evaluates a library entry file and merges every `.doir` submodule in its directory subtree (or all non-`std` dependencies under `--bundle-deps`) into one self-contained two-tier `.bin.doir` file while preserving `std` and unbundled peer libraries as external symbolic references.
/// `humanizeModule` loads a `.bin.doir` file (Tier 1 alone for `--interface-only`, or Tier 1 plus all hydrated Tier 2 bodies by default) and formats it back into human-readable `.doir` source via `doir.printer`.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto output = defaultModuleOutputPath("src/mylib/entry.doir").get;
/// scope(exit) fp.string.free(output);
/// assert(fp.string.slice(output) == "src/mylib/entry.bin.doir");
/// ---
module doir.modules;

static import diagnose;
static import doir.build;
static import doir.comptime;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.imports;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.strings;
static import doir.module_cache;
static import doir.printer;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
version(unittest) static import fp.io.directory;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Configuration for building a unified `.bin.doir` library with `buildUnifiedModule`.
struct ModuleBuildOptions {
	doir.build.Prelude prelude; /// Prelude directory and optional `--module-root` cache settings.
	const(char)[] entryPath; /// Path to the library's entry `.doir` file.
	const(char)[] outputPath; /// Explicit destination `.bin.doir` path, or empty for `defaultModuleOutputPath`.
	const(char[])[] defines; /// Optional `-D` declarations pasted into the builtin block.
	double comptimeTimeout = 0; /// Comptime wall-clock limit in seconds (0 = default heuristic).
	doir.comptime.ComptimeHost comptimeHost = doir.comptime.ComptimeHost.auto_; /// Comptime execution backend (`jit`, `mizu`, `auto`).
	bool strictPortable = false; /// Fail with a diagnostic instead of writing if any target-specific read occurred.
	bool bundleDeps = false; /// Fold out-of-subtree and prebuilt peer dependencies into the unified module.
}

/// Summary returned by `buildUnifiedModule`; release `writtenPath` with `free`.
struct ModuleBuildResult {
	bool ok = false; /// True when the unified `.bin.doir` module built and wrote cleanly.
	bool portable = false; /// True when no target-specific comptime reads occurred (`ModuleFlag.portable`).
	ulong interfaceHash = 0; /// Canonical span-free Tier 1 exported interface hash.
	uint bundledModules = 0; /// Number of submodules merged into the unified `.bin.doir` (excluding the entry file).
	uint externalDeps = 0; /// Number of external peer dependencies retained as symbolic references.
	uint lazyBodies = 0; /// Number of exported functions stored as lazy Tier 2 body slots.
	fp.string.String writtenPath; /// Destination path written on disk; owned.
	fp.dynarray.DynamicArray!(fp.string.String) diagnosticSources; /// Owned source paths and texts backing diagnostics emitted into `manager`; freed by `free`.
}

/// Frees resources owned by `result`.
///
/// Params:
///   result = Result returned by `buildUnifiedModule`.
///
/// Examples:
/// ---
/// ModuleBuildResult result;
/// free(result);
/// assert(!result.ok);
/// ---
void free(ref ModuleBuildResult result) {
	fp.string.free(result.writtenPath);
	foreach (ref item; fp.dynarray.slice(result.diagnosticSources)) fp.string.free(item);
	fp.dynarray.free(result.diagnosticSources);
	result = ModuleBuildResult.init;
}

/// Computes the default `.bin.doir` output path for `entryPath`: mirrored under `moduleRoot` when given, else `entryPath` with `.doir` replaced by `.bin.doir`.
///
/// Params:
///   entryPath = Entry `.doir` file path.
///   moduleRoot = Optional `--module-root` directory (empty uses sibling `.bin.doir`).
///   projectRoot = Optional project base directory for relative mirroring.
///
/// Returns: Owned destination `.bin.doir` path, or an empty `Nullable` on allocation refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto sibling = defaultModuleOutputPath("lib/math.doir").get;
/// scope(exit) fp.string.free(sibling);
/// assert(fp.string.slice(sibling) == "lib/math.bin.doir");
/// auto mirrored = defaultModuleOutputPath("src/math.doir", "build/mods", "src").get;
/// scope(exit) fp.string.free(mirrored);
/// assert(fp.string.slice(mirrored) == "build/mods/math.bin.doir");
/// ---
std.typecons.Nullable!(fp.string.String) defaultModuleOutputPath(const(char)[] entryPath, const(char)[] moduleRoot = null, const(char)[] projectRoot = null) {
	if (entryPath.length == 0) return typeof(return).init;
	if (moduleRoot.length > 0)
		return doir.module_cache.mirroredPath(moduleRoot, projectRoot, entryPath);
	if (doir.core.modules.isBinaryModulePath(entryPath)) {
		const copy = fp.string.clone(entryPath);
		return copy.isNull ? typeof(return).init : typeof(return)(cast(fp.string.String) copy.get);
	}
	const stem = fp.string.endsWith(entryPath, ".doir") ? entryPath[0 .. $ - 5] : entryPath;
	return fp.string.joined(stem, ".bin.doir");
}


// --- unified library builder -------------------------------------------------

/// Evaluates `options.entryPath` as a library, links its directory-subtree `.doir` submodules (or all peer dependencies when `options.bundleDeps` is set) into one two-tier `.bin.doir` artifact, and writes it atomically.
/// Diagnostics for unreadable inputs, semantic errors, or `--strict-portable` violations are appended to `manager`.
///
/// Params:
///   options = Build configuration, entry path, output path, and portability flags.
///   manager = Diagnostic manager receiving errors and hints.
///
/// Returns: `ModuleBuildResult` with `ok == true` on success; caller releases it with `free`.
///
/// Examples:
/// ---
/// static import diagnose;
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// ModuleBuildOptions options;
/// options.entryPath = "missing_unified_entry_for_doctest.doir";
/// auto result = buildUnifiedModule(options, manager);
/// scope(exit) free(result);
/// assert(!result.ok);
/// assert(diagnose.hasErrors(manager));
/// ---
ModuleBuildResult buildUnifiedModule(const ModuleBuildOptions options, ref diagnose.Manager manager) {
	ModuleBuildResult result;
	const read = fp.io.readFile(options.entryPath);
	if (read.isNull) {
		cast(void) reportSimpleError(manager, "I-Import", "cannot read module entry file", options.entryPath, "check that the entry path names a readable `.doir` file");
		return result;
	}
	auto entryText = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(entryText);
	const entrySlice = fp.string.slice(entryText);

	const outPathOpt = options.outputPath.length > 0
		? fp.string.clone(options.outputPath)
		: defaultModuleOutputPath(options.entryPath, options.prelude.moduleRoot, options.prelude.projectRoot);
	if (outPathOpt.isNull) {
		cast(void) reportSimpleError(manager, null, "out of memory determining module output path", options.entryPath, "free memory and retry");
		return result;
	}
	auto outPath = cast(fp.string.String) outPathOpt.get;
	scope(exit) fp.string.free(outPath);

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, options.prelude, options.entryPath, entrySlice, doir.build.Role.library, options.defines)) {
		cast(void) reportSimpleError(manager, null, "out of memory opening module build", options.entryPath, "free memory and retry");
		return result;
	}
	build.comptime.timeout = options.comptimeTimeout;
	build.comptime.host = options.comptimeHost;
	immutable outcome = doir.build.evaluate(build);
	if (outcome == doir.build.Outcome.failed || outcome == doir.build.Outcome.refused) {
		cast(void) reportBuildErrorsOwned(build, result.diagnosticSources, manager);
		if (!diagnose.hasErrors(manager))
			cast(void) reportSimpleError(manager, null, "module build failed or ran out of memory", options.entryPath, "fix all errors before packaging a `.bin.doir` module");
		return result;
	}
	return finishUnifiedModule(build, options, entrySlice, outPath, manager);
}

private ModuleBuildResult finishUnifiedModule(ref doir.build.Build build, const ModuleBuildOptions options, const(char)[] entrySlice, ref fp.string.String outPath, ref diagnose.Manager manager) {
	ModuleBuildResult result;
	auto evaluation = &build.semantics.evaluation;
	if (!doir.core.modifiers.freeze(*evaluation, build.subject)) {
		cast(void) reportSimpleError(manager, null, "out of memory freezing module root", options.entryPath, "free memory and retry");
		return result;
	}
	if (options.strictPortable && evaluation.targetSensitivity != doir.core.evaluation.TargetSensitivity.none) {
		cast(void) reportPortabilityError(build, result.diagnosticSources, manager);
		return result;
	}

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraRoots;
	fp.dynarray.DynamicArray!(doir.core.modules.DepInput) externalDeps;
	fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) pasted;
	fp.dynarray.DynamicArray!(fp.string.String) ownedStrings;
	scope(exit) {
		fp.dynarray.free(extraRoots);
		fp.dynarray.free(externalDeps);
		fp.dynarray.free(pasted);
		foreach (ref item; fp.dynarray.slice(ownedStrings)) fp.string.free(item);
		fp.dynarray.free(ownedStrings);
	}
	if (!partitionModuleImports(build, options.entryPath, fp.string.slice(outPath), options.bundleDeps, extraRoots, externalDeps, ownedStrings)) {
		cast(void) reportSimpleError(manager, null, "failed to prepare submodules for unified `.bin.doir` linking", options.entryPath, "check that all imported submodules are valid and readable");
		return result;
	}
	if (!collectAllPastedInputs(*evaluation, build.subject, fp.dynarray.slice(extraRoots), options.entryPath, pasted, ownedStrings)) {
		cast(void) reportSimpleError(manager, null, "out of memory recording pasted files for module", options.entryPath, "free memory and retry");
		return result;
	}

	doir.core.modules.WriteOptions writeOptions;
	writeOptions.sourcePath = options.entryPath;
	writeOptions.sourceHash = doir.core.modules.hashText(entrySlice);
	writeOptions.pasted = fp.dynarray.slice(pasted);
	writeOptions.dependencies = fp.dynarray.slice(externalDeps);
	writeOptions.extraRoots = fp.dynarray.slice(extraRoots);
	writeOptions.unified = true;
	writeOptions.targetFingerprint = build.moduleCache.targetFingerprint != 0 ? build.moduleCache.targetFingerprint : evaluation.targetFingerprint;

	const writtenOpt = doir.core.modules.writeModule(*evaluation, build.subject, writeOptions);
	if (writtenOpt.isNull) {
		cast(void) reportSimpleError(manager, null, "failed to serialize unified `.bin.doir` module", options.entryPath, "check that all referenced external symbols belong to `std` or peer dependencies");
		return result;
	}
	auto written = cast(doir.core.modules.SerializedModule) writtenOpt.get;
	scope(exit) doir.core.modules.free(written);

	if (!doir.module_cache.writeFileAtomic(fp.string.slice(outPath), fp.dynarray.slice(written.bytes))) {
		cast(void) reportSimpleError(manager, "O-Artifact", "cannot write unified `.bin.doir` output file", fp.string.slice(outPath), "check that the output directory exists and is writable");
		return result;
	}

	result.ok = true;
	result.portable = written.portable;
	result.interfaceHash = written.interfaceHash;
	result.bundledModules = cast(uint) fp.dynarray.size(extraRoots);
	result.externalDeps = cast(uint) fp.dynarray.size(externalDeps);
	result.lazyBodies = written.lazyBodyCount;
	result.writtenPath = outPath;
	outPath = fp.string.String.init;
	return result;
}


// --- humanize mode -----------------------------------------------------------

/// Loads a `.bin.doir` file (`modulePath`) and formats it back into human-readable `.doir` source in `outText` (`doir module --humanize`).
/// When `view == HumanizeView.interfaceOnly`, only Tier 1 is loaded and function bodies are omitted; otherwise all Tier 2 bodies are hydrated before printing.
///
/// Params:
///   modulePath = Path to an existing `.bin.doir` file.
///   preludeDirectory = Directory holding `std/standard.doir` and `reference/` for resolving external `std` and `compiler` refs.
///   view = Full hydrated source or prototype-only interface view.
///   outText = Receives the formatted `.doir` source on success.
///   manager = Diagnostic manager receiving errors on unreadable or invalid `.bin.doir` inputs.
///
/// Returns: True on success, false if reading, loading, or formatting failed.
///
/// Examples:
/// ---
/// static import diagnose;
/// static import doir.printer;
/// static import fp.string;
/// diagnose.Manager manager;
/// scope(exit) diagnose.free(manager);
/// fp.string.String text;
/// scope(exit) fp.string.free(text);
/// assert(!humanizeModule("missing_for_doctest.bin.doir", "", doir.printer.HumanizeView.full, text, manager));
/// assert(diagnose.hasErrors(manager));
/// ---
bool humanizeModule(const(char)[] modulePath, const(char)[] preludeDirectory, doir.printer.HumanizeView view, ref fp.string.String outText, ref diagnose.Manager manager) @trusted {
	const read = fp.io.readFile(modulePath);
	if (read.isNull) {
		cast(void) reportSimpleError(manager, "I-Import", "cannot read `.bin.doir` module file", modulePath, "check that the path names an existing `.bin.doir` file");
		return false;
	}
	auto rawOwned = cast(fp.string.String) read.get;
	scope(exit) fp.string.free(rawOwned);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(rawOwned);
	const headerOpt = doir.core.modules.readHeader(rawBytes);
	if (headerOpt.isNull) {
		cast(void) reportSimpleError(manager, "I-Import", "invalid or corrupted `.bin.doir` module file", modulePath, "pass a binary module built by `doir --module-root` or `doir module`");
		return false;
	}
	auto header = cast(doir.core.modules.ModuleHeader) headerOpt.get;
	scope(exit) doir.core.modules.free(header);

	doir.build.Build build;
	scope(exit) doir.build.free(build);
	if (!doir.build.open(build, doir.build.Prelude(preludeDirectory), "<humanize>.doir", "", doir.build.Role.library)
		|| doir.build.evaluate(build) != doir.build.Outcome.built) {
		cast(void) reportSimpleError(manager, null, "failed to initialize prelude environment for humanizing module", modulePath, "check that `std/standard.doir` and `reference/` are reachable");
		return false;
	}

	auto evaluation = &build.semantics.evaluation;
	immutable loadedRoot = doir.core.modules.loadModuleInterface(*evaluation, ecrs.registry.invalidEntity, rawBytes, modulePath, 0, doir.core.modules.TargetCheck.ignore);
	if (loadedRoot == ecrs.registry.invalidEntity) {
		cast(void) reportSimpleError(manager, "I-Import", "failed to load Tier 1 interface from `.bin.doir` module", modulePath, "check that any peer `.bin.doir` dependencies named in the header are reachable");
		return false;
	}
	if (view == doir.printer.HumanizeView.full && !doir.core.modules.hydrateAll(*evaluation, loadedRoot)) {
		cast(void) reportSimpleError(manager, "I-Import", "failed to hydrate Tier 2 bodies from `.bin.doir` module", modulePath, "rebuild the `.bin.doir` file if it is truncated or stale");
		return false;
	}
	const printedOpt = doir.printer.printHumanized(*build.activeEngine.store, *build.activeStrings, loadedRoot, header, view);
	if (printedOpt.isNull) {
		cast(void) reportSimpleError(manager, null, "out of memory formatting humanized `.doir` output", modulePath, "free memory and retry");
		return false;
	}
	fp.string.free(outText);
	outText = cast(fp.string.String) printedOpt.get;
	return true;
}


// --- helpers -----------------------------------------------------------------

private bool partitionModuleImports(ref doir.build.Build build, const(char)[] entryPath, const(char)[] outputPath, bool bundleDeps, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) extraRoots, ref fp.dynarray.DynamicArray!(doir.core.modules.DepInput) externalDeps, ref fp.dynarray.DynamicArray!(fp.string.String) ownedStrings) {
	auto evaluation = &build.semantics.evaluation;
	immutable subjectLevel = doir.core.evaluation.levelOf(*evaluation, build.subject);
	const normEntryOpt = doir.core.imports.normalizePath("", entryPath);
	if (normEntryOpt.isNull) return false;
	auto normEntry = cast(fp.string.String) normEntryOpt.get;
	scope(exit) fp.string.free(normEntry);
	const entryDir = directoryOf(fp.string.slice(normEntry));

	foreach (ref imported; fp.dynarray.slice(evaluation.imports)) {
		if (imported.level != subjectLevel || imported.root == build.subject) continue;
		const importedPath = fp.string.slice(imported.path);
		immutable inSubtree = isUnderDirectory(importedPath, entryDir);
		immutable shouldBundle = bundleDeps || (inSubtree && !doir.core.modules.isBinaryModulePath(importedPath));
		if (shouldBundle) {
			if (!doir.core.modules.hydrateAll(*evaluation, imported.root)) return false;
			if (!containsEntity(fp.dynarray.slice(extraRoots), imported.root))
				if (!fp.dynarray.pushBack(extraRoots, imported.root)) return false;
			continue;
		}
		if (!appendExternalPeerDep(build, imported.root, importedPath, outputPath, externalDeps, ownedStrings))
			return false;
	}
	return true;
}

private bool appendExternalPeerDep(ref doir.build.Build build, ecrs.registry.EntityId depRoot, const(char)[] depPath, const(char)[] outputPath, ref fp.dynarray.DynamicArray!(doir.core.modules.DepInput) externalDeps, ref fp.dynarray.DynamicArray!(fp.string.String) ownedStrings) {
	foreach (ref existing; fp.dynarray.slice(externalDeps))
		if (existing.root == depRoot) return true;
	ulong ifaceHash = 0;
	if (const loaded = doir.core.modules.loadedHeaderOf(build.semantics.evaluation, depRoot))
		ifaceHash = loaded.interfaceHash;
	else {
		const cached = doir.module_cache.interfaceHashOf(build.moduleCache, depRoot);
		if (!cached.isNull) ifaceHash = cached.get;
		else {
			const probeOpt = doir.core.modules.writeModule(build.semantics.evaluation, depRoot);
			if (!probeOpt.isNull) {
				auto probe = cast(doir.core.modules.SerializedModule) probeOpt.get;
				ifaceHash = probe.interfaceHash;
				doir.core.modules.free(probe);
			}
		}
	}
	const relOpt = relativePathBetween(outputPath, depPath);
	if (relOpt.isNull) return false;
	auto ownedRel = cast(fp.string.String) relOpt.get;
	if (!fp.dynarray.pushBack(ownedStrings, ownedRel)) {
		fp.string.free(ownedRel);
		return false;
	}
	const storedSlice = fp.string.slice(ownedStrings[fp.dynarray.size(ownedStrings) - 1]);
	return fp.dynarray.pushBack(externalDeps, doir.core.modules.DepInput(storedSlice, depRoot, ifaceHash));
}

private bool collectAllPastedInputs(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId primaryRoot, const(ecrs.registry.EntityId)[] extraRoots, const(char)[] basePath, ref fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) outPasted, ref fp.dynarray.DynamicArray!(fp.string.String) ownedStrings) {
	if (!collectPastedFromRoot(evaluation, primaryRoot, basePath, outPasted, ownedStrings)) return false;
	foreach (extra; extraRoots)
		if (!collectPastedFromRoot(evaluation, extra, basePath, outPasted, ownedStrings)) return false;
	return true;
}

private bool collectPastedFromRoot(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] basePath, ref fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) outPasted, ref fp.dynarray.DynamicArray!(fp.string.String) ownedStrings) {
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) stack;
	scope(exit) fp.dynarray.free(stack);
	if (!fp.dynarray.pushBack(stack, root)) return false;
	while (fp.dynarray.size(stack) > 0) {
		immutable current = stack[fp.dynarray.size(stack) - 1];
		fp.dynarray.removeLast(stack);
		if (const pasted = ecrs.context.findComponent!(doir.core.components.semantics.Pasted)(*store, current)) {
			if (const file = doir.core.evaluation.fileOf(evaluation, pasted.root)) {
				const relOpt = relativePathBetween(basePath, fp.string.slice(file.path));
				if (relOpt.isNull) return false;
				auto owned = cast(fp.string.String) relOpt.get;
				const relSlice = fp.string.slice(owned);
				bool seen = false;
				foreach (ref existing; fp.dynarray.slice(outPasted))
					if (existing.path == relSlice) seen = true;
				if (seen) fp.string.free(owned);
				else {
					if (!fp.dynarray.pushBack(ownedStrings, owned)) {
						fp.string.free(owned);
						return false;
					}
					const stored = fp.string.slice(ownedStrings[fp.dynarray.size(ownedStrings) - 1]);
					immutable hash = doir.core.modules.hashText(fp.string.slice(file.text));
					if (!fp.dynarray.pushBack(outPasted, doir.core.modules.PastedInput(stored, hash))) return false;
				}
			}
		}
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, current))
			foreach (child; fp.dynarray.slice(block.related))
				if (!fp.dynarray.pushBack(stack, child)) return false;
	}
	return true;
}

private bool containsEntity(const(ecrs.registry.EntityId)[] list, ecrs.registry.EntityId target) {
	foreach (item; list)
		if (item == target) return true;
	return false;
}

private const(char)[] directoryOf(const(char)[] path) {
	size_t end = path.length;
	while (end > 0 && path[end - 1] != '/' && path[end - 1] != '\\') --end;
	return end > 0 ? path[0 .. end - 1] : "";
}

private bool isUnderDirectory(const(char)[] path, const(char)[] dir) {
	if (dir.length == 0) {
		if (path.length > 0 && path[0] == '/') return false;
		return !fp.string.startsWith(path, "../") && path != "..";
	}
	if (!fp.string.startsWith(path, dir)) return false;
	return path.length > dir.length && path[dir.length] == '/';
}

private std.typecons.Nullable!(fp.string.String) relativePathBetween(const(char)[] baseFile, const(char)[] targetFile) {
	if (targetFile.length > 0 && targetFile[0] == '/' && (baseFile.length == 0 || baseFile[0] != '/')) {
		const copy = fp.string.clone(targetFile);
		return copy.isNull ? typeof(return).init : typeof(return)(cast(fp.string.String) copy.get);
	}
	const baseDir = directoryOf(baseFile);
	fp.dynarray.DynamicArray!(const(char)[]) baseParts;
	fp.dynarray.DynamicArray!(const(char)[]) targetParts;
	scope(exit) {
		fp.dynarray.free(baseParts);
		fp.dynarray.free(targetParts);
	}
	if (!splitSegments(baseDir, baseParts) || !splitSegments(targetFile, targetParts))
		return typeof(return).init;
	auto baseSlice = fp.dynarray.slice(baseParts);
	auto targetSlice = fp.dynarray.slice(targetParts);
	size_t sharedCount = 0;
	while (sharedCount < baseSlice.length && sharedCount < targetSlice.length && baseSlice[sharedCount] == targetSlice[sharedCount])
		++sharedCount;
	fp.string.String result;
	bool wroteAny = false;
	foreach (_; sharedCount .. baseSlice.length) {
		if ((wroteAny && !fp.string.append(result, '/')) || !fp.string.concatenate(result, "..")) {
			fp.string.free(result);
			return typeof(return).init;
		}
		wroteAny = true;
	}
	foreach (part; targetSlice[sharedCount .. $]) {
		if ((wroteAny && !fp.string.append(result, '/')) || !fp.string.concatenate(result, part)) {
			fp.string.free(result);
			return typeof(return).init;
		}
		wroteAny = true;
	}
	return typeof(return)(result);
}

private bool splitSegments(const(char)[] path, ref fp.dynarray.DynamicArray!(const(char)[]) outParts) {
	size_t index = 0;
	while (index < path.length) {
		while (index < path.length && (path[index] == '/' || path[index] == '\\')) ++index;
		if (index >= path.length) break;
		immutable start = index;
		while (index < path.length && path[index] != '/' && path[index] != '\\') ++index;
		if (!fp.dynarray.pushBack(outParts, path[start .. index])) return false;
	}
	return true;
}

private const(char)[] sensitivitySummary(uint mask) {
	if (mask & doir.core.evaluation.TargetSensitivity.machineNamespace) return "reads target-specific `machine.*` declarations";
	if (mask & doir.core.evaluation.TargetSensitivity.pointerWidth) return "queries pointer-width-dependent layout or optional numeric availability at comptime";
	if (mask & doir.core.evaluation.TargetSensitivity.osNamespace) return "folds target-specific `std.os.*` declarations at comptime";
	if (mask & doir.core.evaluation.TargetSensitivity.commandLineDefine) return "depends on command-line `-D` declarations";
	return "imports a non-portable target-specific dependency";
}

private const(char)[] ownSlice(ref fp.dynarray.DynamicArray!(fp.string.String) storage, const(char)[] text) {
	if (text.length == 0) return "";
	const cloned = fp.string.clone(text);
	if (cloned.isNull) return "";
	auto owned = cast(fp.string.String) cloned.get;
	if (!fp.dynarray.pushBack(storage, owned)) {
		fp.string.free(owned);
		return "";
	}
	return fp.string.slice(storage[fp.dynarray.size(storage) - 1]);
}

private const(char)[] findOwnedPath(ref const fp.dynarray.DynamicArray!(fp.string.String) storage, const(char)[] path) {
	auto items = fp.dynarray.slice(storage);
	for (size_t index = 0; index + 1 < items.length; index += 2) {
		const candidate = fp.string.slice(items[index]);
		if (candidate == path) return candidate;
	}
	return path;
}

private bool cloneBuildSources(ref const doir.build.Build build, ref fp.dynarray.DynamicArray!(fp.string.String) storage, ref diagnose.Manager manager) {
	foreach (ref file; fp.dynarray.slice(build.semantics.evaluation.files)) {
		const pathOwned = ownSlice(storage, fp.string.slice(file.path));
		const textOwned = ownSlice(storage, fp.string.slice(file.text));
		if (!diagnose.addSource(manager, pathOwned, textOwned)) return false;
	}
	return true;
}

private bool reportBuildErrorsOwned(ref const doir.build.Build build, ref fp.dynarray.DynamicArray!(fp.string.String) storage, ref diagnose.Manager manager) {
	immutable before = fp.dynarray.size(manager.diagnostics);
	if (!doir.build.report(build, manager)) return false;
	if (!cloneBuildSources(build, storage, manager)) return false;
	foreach (ref diagnostic; fp.dynarray.slice(manager.diagnostics)[before .. $]) {
		if (diagnostic.location.lineColumn.file.length > 0)
			diagnostic.location.lineColumn.file = findOwnedPath(storage, diagnostic.location.lineColumn.file);
		foreach (ref annotation; fp.dynarray.slice(diagnostic.annotations))
			if (annotation.range.lineColumn.file.length > 0)
				annotation.range.lineColumn.file = findOwnedPath(storage, annotation.range.lineColumn.file);
	}
	return true;
}

private bool reportPortabilityError(ref const doir.build.Build build, ref fp.dynarray.DynamicArray!(fp.string.String) storage, ref diagnose.Manager manager) {
	const evaluation = &build.semantics.evaluation;
	if (!cloneBuildSources(build, storage, manager)) return false;
	diagnose.Diagnostic diagnostic;
	diagnostic.kind = diagnose.Kind.error;
	diagnostic.code = "I-Import";
	const reason = sensitivitySummary(evaluation.targetSensitivity);
	diagnostic.message = fp.string.joined("I-Import: `--strict-portable` rejected module because it ", reason).get(fp.string.String.init);
	diagnostic.note = fp.string.clone("keep portable libraries above `std` without reading target-specific `machine.*`, pointer-width layout, `-D` defines, or `std.os.*` at comptime, or omit `--strict-portable`").get(fp.string.String.init);
	const siteLoc = doir.build.locate(build, evaluation.sensitivitySite);
	if (!siteLoc.isNull) {
		diagnose.Location ownedLoc = siteLoc.get;
		ownedLoc.lineColumn.file = findOwnedPath(storage, ownedLoc.lineColumn.file);
		diagnostic.location = ownedLoc;
		diagnose.Diagnostic.Annotation annotation;
		annotation.range = ownedLoc;
		annotation.message = fp.string.clone("target-specific comptime read occurred here").get(fp.string.String.init);
		if (annotation.message.isNull || !fp.dynarray.pushBack(diagnostic.annotations, annotation)) {
			fp.string.free(annotation.message);
			diagnose.free(diagnostic);
			return false;
		}
	}
	if (!diagnostic.message.isNull && !diagnostic.note.isNull && diagnose.push(manager, diagnostic) !is null) return true;
	diagnose.free(diagnostic);
	return false;
}

private bool reportSimpleError(ref diagnose.Manager manager, const(char)[] code, const(char)[] message, const(char)[] subject, const(char)[] hint) {
	diagnose.Diagnostic diagnostic;
	diagnostic.kind = diagnose.Kind.error;
	diagnostic.code = code;
	diagnostic.message = subject.length > 0
		? fp.string.joined(message, ": `", subject, "`").get(fp.string.String.init)
		: fp.string.clone(message).get(fp.string.String.init);
	diagnostic.note = fp.string.clone(hint).get(fp.string.String.init);
	if (!diagnostic.message.isNull && !diagnostic.note.isNull && diagnose.push(manager, diagnostic) !is null) return true;
	diagnose.free(diagnostic);
	return false;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Default output paths replace `.doir` with `.bin.doir` and mirror when `--module-root` is given.
	auto sibling = defaultModuleOutputPath("pkg/entry.doir").get;
	scope(exit) fp.string.free(sibling);
	assert(fp.string.slice(sibling) == "pkg/entry.bin.doir", "default output replaces .doir with .bin.doir");

	auto mirrored = defaultModuleOutputPath("pkg/sub/entry.doir", "out/mods", "pkg").get;
	scope(exit) fp.string.free(mirrored);
	assert(fp.string.slice(mirrored) == "out/mods/sub/entry.bin.doir", "mirrored output follows projectRoot");

	assert(isUnderDirectory("pkg/sub/helper.doir", "pkg"), "subdirectory file is inside entry directory");
	assert(!isUnderDirectory("other/lib.doir", "pkg"), "sibling directory file is outside entry directory");
	assert(!isUnderDirectory("../ext/lib.doir", ""), "parent escape is outside empty root directory");
	assert(isUnderDirectory("sub/helper.doir", ""), "relative child is inside empty root directory");
}

@system unittest { // Unified multi-file library, --strict-portable rejection, and --humanize full vs interface-only
	enum baseDir = "bin/phase11_slice5_test";
	enum pkgDir = baseDir ~ "/pkg";
	enum subDir = pkgDir ~ "/sub";
	cast(void) fp.io.directory.createDirectory(baseDir);
	cast(void) fp.io.directory.createDirectory(pkgDir);
	cast(void) fp.io.directory.createDirectory(subDir);
	enum helperPath = subDir ~ "/helper.doir";
	enum entryPath = pkgDir ~ "/entry.doir";
	enum nonportPath = baseDir ~ "/nonport.doir";
	enum outBinPath = baseDir ~ "/unified.bin.doir";
	enum badBinPath = baseDir ~ "/bad.bin.doir";
	cast(void) fp.io.removeFile(outBinPath);
	cast(void) fp.io.removeFile(badBinPath);
	scope(exit) {
		cast(void) fp.io.removeFile(helperPath);
		cast(void) fp.io.removeFile(entryPath);
		cast(void) fp.io.removeFile(nonportPath);
		cast(void) fp.io.removeFile(outBinPath);
		cast(void) fp.io.removeFile(badBinPath);
	}

	assert(fp.io.writeFile(helperPath, "export bump : (v: std.numbers.u64) -> std.numbers.u64 = {\n"
		~ "\tone : std.numbers.u64 = 1\n\tr : std.numbers.u64 = std.integer.add(v, one)\n\t_ : _ = std.return(r)\n}\n"), "writes helper submodule");
	assert(fp.io.writeFile(entryPath, "export sub : namespace = {\n\tp : std.c_string = \"sub/helper.doir\"\n\t_ : _ = std.import(p)\n}\n"
		~ "export twice : (v: std.numbers.u64) -> std.numbers.u64 = {\n\ta : std.numbers.u64 = sub.bump(v)\n"
		~ "\tb : std.numbers.u64 = sub.bump(a)\n\t_ : _ = std.return(b)\n}\n"), "writes entry module");

	diagnose.Manager manager;
	scope(exit) diagnose.free(manager);
	ModuleBuildOptions buildOpts;
	buildOpts.entryPath = entryPath;
	buildOpts.outputPath = outBinPath;
	buildOpts.strictPortable = true;
	auto built = buildUnifiedModule(buildOpts, manager);
	scope(exit) free(built);
	assert(built.ok, "unified portable module builds cleanly");
	assert(built.portable, "unified module is marked portable");
	assert(built.bundledModules == 1, "sub/helper.doir is bundled into unified module");
	assert(built.externalDeps == 0, "no unbundled external deps remain");

	// Humanize in both interface-only and full modes after deleting sources.
	cast(void) fp.io.removeFile(helperPath);
	cast(void) fp.io.removeFile(entryPath);
	fp.string.String ifaceText;
	scope(exit) fp.string.free(ifaceText);
	assert(humanizeModule(outBinPath, "", doir.printer.HumanizeView.interfaceOnly, ifaceText, manager), "humanizes interface-only");
	assert(fp.string.contains(fp.string.slice(ifaceText), "export bump"), "interface-only includes re-exported bump");
	assert(!fp.string.contains(fp.string.slice(ifaceText), "std.integer.add"), "interface-only omits function bodies");

	fp.string.String fullText;
	scope(exit) fp.string.free(fullText);
	assert(humanizeModule(outBinPath, "", doir.printer.HumanizeView.full, fullText, manager), "humanizes full hydrated source");
	assert(fp.string.contains(fp.string.slice(fullText), "std.integer.add"), "full humanize includes hydrated bodies");

	// `--strict-portable` rejects pointer-width layout query with an annotated diagnostic and writes nothing.
	assert(fp.io.writeFile(nonportPath, "ptr_t : type = std.types.pointer(std.u8)\n"
		~ "export bits : std.pointer_sized = std.types.size_bits(ptr_t)\n"), "writes non-portable module");
	diagnose.Manager rejectManager;
	scope(exit) diagnose.free(rejectManager);
	ModuleBuildOptions strictOpts;
	strictOpts.entryPath = nonportPath;
	strictOpts.outputPath = badBinPath;
	strictOpts.strictPortable = true;
	auto rejected = buildUnifiedModule(strictOpts, rejectManager);
	scope(exit) free(rejected);
	assert(!rejected.ok, "strict-portable rejects pointer-width query");
	assert(diagnose.hasErrors(rejectManager), "rejection records error diagnostic");
	assert(fp.dynarray.size(rejectManager.diagnostics[0].annotations) == 1, "rejection diagnostic carries annotation");
	const missingFile = fp.io.readFile(badBinPath);
	assert(missingFile.isNull, "rejected strict-portable build writes no output file");
}
