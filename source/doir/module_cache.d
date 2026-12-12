/// Opt-in on-disk `.bin.doir` module cache (`--module-root <dir>`): mirrors project `.doir` files into `<dir>/<relpath>.bin.doir`, places out-of-tree imports under `<dir>/_external/<hash>-<stem>.bin.doir`, caches `std` under `<dir>/_std/standard.bin.doir`, plans staleness via header-only checks with early cutoff on `interfaceHash`, and writes atomically via `.tmp` + rename.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto outPath = mirroredPath("cache", "src", "src/math/vec.doir").get;
/// scope(exit) fp.string.free(outPath);
/// assert(fp.string.slice(outPath) == "cache/math/vec.bin.doir");
/// ---
module doir.module_cache;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.evaluation;
static import doir.core.imports;
static import doir.core.limits;
static import doir.core.modifiers;
static import doir.core.modules;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.semantics;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.io.directory;
static import fp.io.file;
static import fp.os;
static import fp.pointer;
static import fp.string;
static import std.typecons;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Records a loaded or newly compiled module's canonical path, root entity, level, and Tier 1 interface hash.
struct LoadedCacheRecord {
	fp.string.String path; /// Canonical resolved path; owned.
	ecrs.registry.EntityId root = ecrs.registry.invalidEntity; /// Root entity in the active store.
	size_t level = 0; /// Level index where this module was loaded.
	ulong interfaceHash = 0; /// Canonical Tier 1 interface hash for early cutoff.
	bool portable = true; /// Whether the module had zero target-specific comptime reads.
}

/// Optional per-build on-disk `.bin.doir` cache state driven by `--module-root <dir>`.
/// When `rootDir` is empty, zero disk writes occur and imports load purely from source (or explicit `.bin.doir` paths).
struct ModuleCache {
	fp.string.String rootDir; /// Root folder for mirrored `.bin.doir` cache files; empty means disabled.
	fp.string.String projectDir; /// Normalized base directory used to compute relative mirrored paths; owned.
	ulong targetFingerprint = 0; /// Deterministic hash of active target backend, OS, and `-D` defines.
	size_t cacheHits = 0; /// Count of user `.doir` imports served directly from `.bin.doir` without reparsing.
	size_t cacheMisses = 0; /// Count of user `.doir` imports compiled from source and written to cache.
	size_t stdCacheHits = 0; /// Count of warm `_std/standard.bin.doir` loads skipping `standard.doir` parse/eval.
	size_t stdCacheMisses = 0; /// Count of cold `standard.doir` compiles written to `_std/standard.bin.doir`.
	fp.dynarray.DynamicArray!LoadedCacheRecord loaded; /// Loaded modules in this session, for dependency interface hash tracking.
}


// --- lifecycle and path mirroring --------------------------------------------

/// Releases every string and array owned by `cache`.
///
/// Params:
///   cache = Module cache to free.
///
/// Examples:
/// ---
/// ModuleCache cache;
/// free(cache);
/// assert(!isEnabled(cache));
/// ---
void free(ref ModuleCache cache) {
	fp.string.free(cache.rootDir);
	fp.string.free(cache.projectDir);
	foreach (ref item; fp.dynarray.slice(cache.loaded)) fp.string.free(item.path);
	fp.dynarray.free(cache.loaded);
	cache = ModuleCache.init;
}

/// Returns whether on-disk `.bin.doir` caching is active (`--module-root` was provided).
///
/// Params:
///   cache = Module cache state.
///
/// Returns: True if `cache.rootDir` is non-empty.
///
/// Examples:
/// ---
/// ModuleCache cache;
/// assert(!isEnabled(cache));
/// ---
bool isEnabled(ref const ModuleCache cache) {
	return fp.string.size(cache.rootDir) > 0;
}

/// Configures `cache` with `--module-root` directory `rootDir` and optional project base directory `projectDir`.
/// Passing an empty `rootDir` disables on-disk caching cleanly.
///
/// Params:
///   cache = Cache state to configure.
///   rootDir = Target module cache root directory (empty disables caching).
///   projectDir = Optional project root used to mirror relative source paths.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// ModuleCache cache;
/// scope(exit) free(cache);
/// assert(configure(cache, "build/modules", "src"));
/// assert(isEnabled(cache));
/// ---
bool configure(ref ModuleCache cache, const(char)[] rootDir, const(char)[] projectDir = null) {
	fp.string.free(cache.rootDir);
	fp.string.free(cache.projectDir);
	if (rootDir.length > 0) {
		const normalizedRoot = doir.core.imports.normalizePath("", rootDir);
		if (normalizedRoot.isNull) return false;
		cache.rootDir = cast(fp.string.String) normalizedRoot.get;
	}
	if (projectDir.length > 0) {
		const normalizedProject = doir.core.imports.normalizePath("", projectDir);
		if (normalizedProject.isNull) return false;
		cache.projectDir = cast(fp.string.String) normalizedProject.get;
	}
	return true;
}

/// Computes the mirrored `.bin.doir` cache path under `rootDir` for `sourcePath` relative to `projectDir`.
/// Project-internal paths mirror directly (`src/math/vec.doir` -> `<rootDir>/math/vec.bin.doir`), while out-of-tree paths map to `<rootDir>/_external/<hash>-<stem>.bin.doir`.
///
/// Params:
///   rootDir = Configured `--module-root` directory.
///   projectDir = Base project directory (empty means relative to working directory).
///   sourcePath = Source `.doir` (or `.bin.doir`) file path.
///
/// Returns: Owned cache path string, or empty `Nullable` on refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto inside = mirroredPath(".cache", "proj", "proj/sub/a.doir").get;
/// scope(exit) fp.string.free(inside);
/// assert(fp.string.slice(inside) == ".cache/sub/a.bin.doir");
/// auto outside = mirroredPath(".cache", "proj", "../other/b.doir").get;
/// scope(exit) fp.string.free(outside);
/// assert(fp.string.startsWith(fp.string.slice(outside), ".cache/_external/"));
/// assert(fp.string.endsWith(fp.string.slice(outside), "-b.bin.doir"));
/// ---
std.typecons.Nullable!(fp.string.String) mirroredPath(const(char)[] rootDir, const(char)[] projectDir, const(char)[] sourcePath) {
	const normSourceOpt = doir.core.imports.normalizePath("", sourcePath);
	if (normSourceOpt.isNull) return typeof(return).init;
	auto normSource = cast(fp.string.String) normSourceOpt.get;
	scope(exit) fp.string.free(normSource);
	const cleanSource = fp.string.slice(normSource);

	if (doir.core.modules.isBinaryModulePath(cleanSource)) {
		const copy = fp.string.clone(cleanSource);
		return copy.isNull ? typeof(return).init : typeof(return)(cast(fp.string.String) copy.get);
	}

	const relative = stripProjectPrefix(projectDir, cleanSource);
	immutable inTree = relative.length > 0 && relative[0] != '/' && !fp.string.startsWith(relative, "../") && relative != "..";
	if (inTree) {
		const stem = stripDoirExtension(relative);
		return fp.string.joined(rootDir, "/", stem, ".bin.doir");
	}
	char[16] hexBuf;
	formatHex64(doir.core.modules.hashText(cleanSource), hexBuf);
	const baseStem = stripDoirExtension(baseNameOf(cleanSource));
	return fp.string.joined(rootDir, "/_external/", hexBuf[], "-", baseStem, ".bin.doir");
}

// wrapper: canonicalizes the reserved `_std/standard.bin.doir` cache path convention
/// Returns `<rootDir>/_std/standard.bin.doir` for caching the target-fingerprinted standard library.
///
/// Params:
///   rootDir = Configured `--module-root` directory.
///
/// Returns: Owned cache path string, or empty `Nullable` on refusal.
///
/// Examples:
/// ---
/// static import fp.string;
/// auto path = standardCachePath(".cache").get;
/// scope(exit) fp.string.free(path);
/// assert(fp.string.slice(path) == ".cache/_std/standard.bin.doir");
/// ---
std.typecons.Nullable!(fp.string.String) standardCachePath(const(char)[] rootDir) {
	return fp.string.joined(rootDir, "/_std/standard.bin.doir");
}

/// Ensures parent directories of `path` exist and atomically writes `bytes` via `<path>.tmp` + rename.
///
/// Params:
///   path = Destination file path.
///   bytes = Complete file payload.
///
/// Returns: True if the file was written and renamed atomically.
///
/// Examples:
/// ---
/// assert(!writeFileAtomic("", null));
/// ---
bool writeFileAtomic(const(char)[] path, const(ubyte)[] bytes) @trusted {
	if (path.length == 0) return false;
	if (!ensureParentDirectories(path)) return false;
	const tmpOpt = fp.string.joined(path, ".tmp");
	if (tmpOpt.isNull) return false;
	auto tmpPath = cast(fp.string.String) tmpOpt.get;
	scope(exit) fp.string.free(tmpPath);
	const tmpSlice = fp.string.slice(tmpPath);
	if (!fp.io.file.writeFile(tmpSlice, cast(const(char)[]) bytes)) {
		cast(void) fp.io.file.removeFile(tmpSlice);
		return false;
	}
	if (fp.io.file.renameFile(tmpSlice, path) != fp.os.OsError.none) {
		cast(void) fp.io.file.removeFile(tmpSlice);
		return false;
	}
	return true;
}


// --- hook installation & std caching -----------------------------------------

/// Returns the cached Tier 1 `interfaceHash` recorded for loaded module `root`, or an empty `Nullable` if not tracked.
///
/// Params:
///   cache = Module cache state.
///   root = Module root entity id.
///
/// Returns: Recorded interface hash, or empty `Nullable`.
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// ModuleCache cache;
/// assert(interfaceHashOf(cache, ecrs.registry.invalidEntity).isNull);
/// ---
std.typecons.Nullable!ulong interfaceHashOf(ref const ModuleCache cache, ecrs.registry.EntityId root) {
	foreach (ref item; fp.dynarray.slice(cache.loaded))
		if (item.root == root) return typeof(return)(item.interfaceHash);
	return typeof(return).init;
}

/// Checks whether `<rootDir>/_std/standard.bin.doir` exists and matches `standardText`, every pasted `std` file, and `cache.targetFingerprint`.
/// On hit, copies the cached bytes into `outBytes` and returns true.
///
/// Params:
///   cache = Configured module cache.
///   standardPath = Path to `std/standard.doir`.
///   standardText = Current source text of `std/standard.doir`.
///   readFile = File reader function for checking pasted files (`standard.emulated.doir`, `standard.os.doir`).
///   outBytes = Receives cached `.bin.doir` bytes on hit.
///
/// Returns: True if `_std/standard.bin.doir` is fresh and loaded into `outBytes`.
///
/// Examples:
/// ---
/// static import fp.dynarray;
/// static import fp.io;
/// ModuleCache cache;
/// fp.dynarray.DynamicArray!ubyte bytes;
/// assert(!checkStandardCache(cache, "std/standard.doir", "", &fp.io.readFile, bytes));
/// ---
bool checkStandardCache(ref const ModuleCache cache, const(char)[] standardPath, const(char)[] standardText, doir.core.evaluation.ReadFile readFile, ref fp.dynarray.DynamicArray!ubyte outBytes) @trusted {
	if (!isEnabled(cache) || cache.targetFingerprint == 0) return false;
	const cachePathOpt = standardCachePath(fp.string.slice(cache.rootDir));
	if (cachePathOpt.isNull) return false;
	auto cachePath = cast(fp.string.String) cachePathOpt.get;
	scope(exit) fp.string.free(cachePath);
	const rawOpt = fp.io.readFile(fp.string.slice(cachePath));
	if (rawOpt.isNull) return false;
	auto raw = cast(fp.string.String) rawOpt.get;
	scope(exit) fp.string.free(raw);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(raw);
	const headerOpt = doir.core.modules.readHeader(rawBytes);
	if (headerOpt.isNull) return false;
	auto header = cast(doir.core.modules.ModuleHeader) headerOpt.get;
	scope(exit) doir.core.modules.free(header);
	if (header.sourceHash != doir.core.modules.hashText(standardText)) return false;
	if (header.targetFingerprint != cache.targetFingerprint) return false;
	if (!pastedFilesMatch(header, standardPath, readFile)) return false;
	fp.dynarray.clear(outBytes);
	return fp.dynarray.concatenate(outBytes, rawBytes);
}

/// Serializes evaluated and frozen `standardRoot` into `<rootDir>/_std/standard.bin.doir` atomically.
///
/// Params:
///   cache = Configured module cache.
///   evaluation = Evaluation holding `standardRoot`.
///   standardRoot = Frozen root block of `std/standard.doir`.
///   standardPath = Path of `std/standard.doir`.
///   standardText = Primary text of `std/standard.doir`.
///
/// Returns: True on success or when caching is disabled, false on serialization or I/O failure.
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
/// ModuleCache cache;
/// assert(saveStandardCache(cache, evaluation, ecrs.registry.invalidEntity, "std/standard.doir", ""));
/// ---
bool saveStandardCache(ref ModuleCache cache, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId standardRoot, const(char)[] standardPath, const(char)[] standardText) {
	if (!isEnabled(cache) || cache.targetFingerprint == 0 || standardRoot == ecrs.registry.invalidEntity) return true;
	const cachePathOpt = standardCachePath(fp.string.slice(cache.rootDir));
	if (cachePathOpt.isNull) return false;
	auto cachePath = cast(fp.string.String) cachePathOpt.get;
	scope(exit) fp.string.free(cachePath);

	fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) pasted;
	fp.dynarray.DynamicArray!(fp.string.String) ownedPastedPaths;
	scope(exit) {
		fp.dynarray.free(pasted);
		foreach (ref item; fp.dynarray.slice(ownedPastedPaths)) fp.string.free(item);
		fp.dynarray.free(ownedPastedPaths);
	}
	if (!collectPastedInputs(evaluation, standardRoot, standardPath, pasted, ownedPastedPaths)) return false;

	doir.core.modules.WriteOptions opts;
	opts.sourcePath = standardPath;
	opts.sourceHash = doir.core.modules.hashText(standardText);
	opts.pasted = fp.dynarray.slice(pasted);
	opts.includeAll = true;
	opts.overrideSensitivity = true;
	opts.targetSensitivity = doir.core.evaluation.TargetSensitivity.machineNamespace;
	opts.targetFingerprint = cache.targetFingerprint;
	const writtenOpt = doir.core.modules.writeModule(evaluation, standardRoot, opts);
	if (writtenOpt.isNull) return false;
	auto written = cast(doir.core.modules.SerializedModule) writtenOpt.get;
	scope(exit) doir.core.modules.free(written);
	++cache.stdCacheMisses;
	return writeFileAtomic(fp.string.slice(cachePath), fp.dynarray.slice(written.bytes));
}


// --- cached import hook & early-cutoff planner -------------------------------

private ecrs.registry.EntityId cachedImportHook(void* context, ecrs.registry.EntityId site, const(char)[] canonical, size_t level) @trusted {
	auto bridge = cast(CacheBridge*) context;
	assert(bridge !is null, "cachedImportHook requires a non-null CacheBridge");
	assert(bridge.cache !is null, "cachedImportHook requires a non-null cache");
	assert(bridge.evaluation !is null, "cachedImportHook requires a non-null evaluation");
	return importWithCache(*bridge.cache, *bridge.evaluation, site, canonical, level);
}

/// Binds a `ModuleCache` and `Evaluation` pair for `Evaluation.importHook` callbacks (must outlive evaluation).
struct CacheBridge {
	ModuleCache* cache = null; /// Active module cache.
	doir.core.evaluation.Evaluation* evaluation = null; /// Active core evaluation.
}

/// Installs `bridge` onto `bridge.evaluation` so `std.import` flows through `bridge.cache`.
///
/// Params:
///   bridge = Bridge struct holding non-null `cache` and `evaluation` pointers.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// ModuleCache cache;
/// CacheBridge bridge = CacheBridge(&cache, &evaluation);
/// attachBridge(bridge);
/// assert(evaluation.importHook !is null);
/// ---
void attachBridge(ref CacheBridge bridge) @trusted {
	assert(bridge.cache !is null, "CacheBridge requires a non-null cache");
	assert(bridge.evaluation !is null, "CacheBridge requires a non-null evaluation");
	bridge.evaluation.importHook = &cachedImportHook;
	bridge.evaluation.importContext = &bridge;
}

/// Resolves and loads `canonical` using `cache` (when enabled) with header-only staleness planning and early cutoff on dependency `interfaceHash`.
///
/// Params:
///   cache = Module cache state.
///   evaluation = Active core evaluation.
///   site = Import call site entity.
///   canonical = Normalized file path to import.
///   level = Importing level index.
///
/// Returns: Frozen module root entity, or `ecrs.registry.invalidEntity` on failure.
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
/// ModuleCache cache;
/// assert(importWithCache(cache, evaluation, ecrs.registry.invalidEntity, "missing_for_doctest.doir", 0) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId importWithCache(ref ModuleCache cache, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical, size_t level) @trusted {
	if (doir.core.modules.isBinaryModulePath(canonical)) {
		const read = doir.core.evaluation.readSourceFile(evaluation, canonical);
		if (read.isNull) {
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: the imported file cannot be read", doir.core.imports.readHint);
			return ecrs.registry.invalidEntity;
		}
		auto owned = cast(fp.string.String) read.get;
		scope(exit) fp.string.free(owned);
		const rawBytes = cast(const(ubyte)[]) fp.string.slice(owned);
		immutable root = doir.core.modules.loadModuleInterface(evaluation, site, rawBytes, canonical, level);
		if (root != ecrs.registry.invalidEntity) {
			if (const header = doir.core.modules.loadedHeaderOf(evaluation, root)) {
				immutable portable = doir.core.modules.isPortable(*header);
				cast(void) recordLoaded(cache, canonical, root, level, header.interfaceHash, portable);
				if (!portable)
					doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.dependencyTargetSpecific, site);
			}
		}
		return root;
	}

	const sourceOpt = doir.core.evaluation.readSourceFile(evaluation, canonical);
	if (sourceOpt.isNull) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: the imported file cannot be read", doir.core.imports.readHint);
		return ecrs.registry.invalidEntity;
	}
	auto sourceText = cast(fp.string.String) sourceOpt.get;
	immutable sourceHash = doir.core.modules.hashText(fp.string.slice(sourceText));

	if (isEnabled(cache)) {
		const cachePathOpt = mirroredPath(fp.string.slice(cache.rootDir), fp.string.slice(cache.projectDir), canonical);
		if (!cachePathOpt.isNull) {
			auto cachePath = cast(fp.string.String) cachePathOpt.get;
			scope(exit) fp.string.free(cachePath);
			immutable hitRoot = tryLoadFreshCache(cache, evaluation, site, canonical, fp.string.slice(cachePath), sourceHash, level);
			if (hitRoot != ecrs.registry.invalidEntity) {
				fp.string.free(sourceText);
				++cache.cacheHits;
				return hitRoot;
			}
		}
	}

	++cache.cacheMisses;
	return compileAndStoreModule(cache, evaluation, site, canonical, sourceText, sourceHash, level);
}

private ecrs.registry.EntityId tryLoadFreshCache(ref ModuleCache cache, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical, const(char)[] cachePath, ulong sourceHash, size_t level) @trusted {
	const rawOpt = fp.io.readFile(cachePath);
	if (rawOpt.isNull) return ecrs.registry.invalidEntity;
	auto raw = cast(fp.string.String) rawOpt.get;
	scope(exit) fp.string.free(raw);
	const rawBytes = cast(const(ubyte)[]) fp.string.slice(raw);
	const headerOpt = doir.core.modules.readHeader(rawBytes);
	if (headerOpt.isNull) return ecrs.registry.invalidEntity;
	auto header = cast(doir.core.modules.ModuleHeader) headerOpt.get;
	scope(exit) doir.core.modules.free(header);

	if (header.sourceHash != sourceHash) return ecrs.registry.invalidEntity;
	if (!doir.core.modules.isPortable(header) && cache.targetFingerprint != 0 && header.targetFingerprint != cache.targetFingerprint)
		return ecrs.registry.invalidEntity;
	if (!pastedFilesMatchEval(header, canonical, evaluation)) return ecrs.registry.invalidEntity;

	// Early cutoff: verify every direct dependency's current `interfaceHash` matches what the header recorded.
	foreach (ref dep; fp.dynarray.slice(header.dependencies)) {
		const depPathOpt = doir.core.imports.normalizePath(canonical, fp.string.slice(dep.relPath));
		if (depPathOpt.isNull) return ecrs.registry.invalidEntity;
		auto depPath = cast(fp.string.String) depPathOpt.get;
		scope(exit) fp.string.free(depPath);
		immutable depRoot = doir.core.imports.importNormalized(evaluation, site, fp.string.slice(depPath));
		if (depRoot == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
		immutable currentHash = interfaceHashOf(cache, depRoot);
		if (currentHash.isNull || currentHash.get != dep.interfaceHash) return ecrs.registry.invalidEntity;
	}

	immutable loadedRoot = doir.core.modules.loadModuleInterface(evaluation, site, rawBytes, canonical, level);
	if (loadedRoot != ecrs.registry.invalidEntity) {
		immutable portable = doir.core.modules.isPortable(header);
		cast(void) recordLoaded(cache, canonical, loadedRoot, level, header.interfaceHash, portable);
		if (!portable)
			doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.dependencyTargetSpecific, site);
	}
	return loadedRoot;
}

private ecrs.registry.EntityId compileAndStoreModule(ref ModuleCache cache, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, const(char)[] canonical, fp.string.String sourceText, ulong sourceHash, size_t level) {
	doir.core.evaluation.WriteLog* savedWrites;
	savedWrites = evaluation.writes;
	immutable savedCreate = evaluation.createHook;
	immutable savedDemand = evaluation.demandHook;
	immutable savedOwner = evaluation.logOwner;
	immutable savedProgram = evaluation.program;
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedPendingReason = evaluation.pendingReason;
	immutable savedSensitivity = evaluation.targetSensitivity;
	immutable savedSensSite = evaluation.sensitivitySite;
	evaluation.writes = null;
	evaluation.createHook = null;
	evaluation.demandHook = null;
	evaluation.logOwner = ecrs.registry.invalidEntity;
	evaluation.program = ecrs.registry.invalidEntity;
	evaluation.pendingAt = ecrs.registry.invalidEntity;
	evaluation.pendingReason = null;
	evaluation.targetSensitivity = doir.core.evaluation.TargetSensitivity.none;
	evaluation.sensitivitySite = ecrs.registry.invalidEntity;
	bool importedNonPortable = false;
	scope(exit) {
		evaluation.writes = savedWrites;
		evaluation.createHook = savedCreate;
		evaluation.demandHook = savedDemand;
		evaluation.logOwner = savedOwner;
		evaluation.program = savedProgram;
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedPendingReason;
		evaluation.targetSensitivity = savedSensitivity;
		evaluation.sensitivitySite = savedSensSite;
		if (importedNonPortable)
			doir.core.evaluation.recordTargetSensitivity(evaluation, doir.core.evaluation.TargetSensitivity.dependencyTargetSpecific, site);
	}

	auto parsed = doir.core.parse.parse(*evaluation.store, *evaluation.strings, *evaluation.positions, fp.string.slice(sourceText));
	if (parsed.isNull || !doir.core.evaluation.addFile(evaluation, parsed.get.root, canonical, sourceText)) {
		fp.string.free(sourceText);
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	immutable root = parsed.get.root;
	if (ecrs.context.hasComponent!(doir.core.components.source.SyntaxErrors)(*evaluation.store, root)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "I-Import: the imported file contains syntax errors", doir.core.imports.syntaxHint);
		return ecrs.registry.invalidEntity;
	}
	if (!recordImportedRoot(evaluation, root, canonical, level)) return ecrs.registry.invalidEntity;
	if (!doir.core.paste.pasteFiles(evaluation, root)) return ecrs.registry.invalidEntity;

	immutable priorErrors = countErrors(evaluation);
	if (!evaluateIsolated(evaluation, root)) return ecrs.registry.invalidEntity;
	if (!doir.core.modifiers.freeze(evaluation, root)) return ecrs.registry.invalidEntity;
	immutable moduleSensitivity = evaluation.targetSensitivity;

	// Only serialize valid error-free modules into the cache when on-disk caching is enabled.
	if (countErrors(evaluation) == priorErrors) {
		immutable portable = moduleSensitivity == doir.core.evaluation.TargetSensitivity.none;
		if (isEnabled(cache)) {
			const computed = serializeAndWriteUserModule(cache, evaluation, root, canonical, sourceHash, moduleSensitivity);
			if (!computed.isNull)
				cast(void) recordLoaded(cache, canonical, root, level, computed.get, portable);
		}
		if (!portable) importedNonPortable = true;
	}
	return root;
}

private std.typecons.Nullable!ulong serializeAndWriteUserModule(ref ModuleCache cache, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] canonical, ulong sourceHash, uint sensitivity) {
	fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) pasted;
	fp.dynarray.DynamicArray!(doir.core.modules.DepInput) deps;
	fp.dynarray.DynamicArray!(fp.string.String) ownedDepPaths;
	scope(exit) {
		fp.dynarray.free(pasted);
		fp.dynarray.free(deps);
		foreach (ref item; fp.dynarray.slice(ownedDepPaths)) fp.string.free(item);
		fp.dynarray.free(ownedDepPaths);
	}
	if (!collectPastedInputs(evaluation, root, canonical, pasted, ownedDepPaths)) return typeof(return).init;
	if (!collectDirectDepInputs(cache, evaluation, root, canonical, deps, ownedDepPaths)) return typeof(return).init;

	doir.core.modules.WriteOptions opts;
	opts.sourcePath = canonical;
	opts.sourceHash = sourceHash;
	opts.pasted = fp.dynarray.slice(pasted);
	opts.dependencies = fp.dynarray.slice(deps);
	opts.overrideSensitivity = true;
	opts.targetSensitivity = sensitivity;
	opts.targetFingerprint = cache.targetFingerprint;
	const writtenOpt = doir.core.modules.writeModule(evaluation, root, opts);
	if (writtenOpt.isNull) return typeof(return).init;
	auto written = cast(doir.core.modules.SerializedModule) writtenOpt.get;
	scope(exit) doir.core.modules.free(written);
	immutable ifaceHash = written.interfaceHash;

	const cachePathOpt = mirroredPath(fp.string.slice(cache.rootDir), fp.string.slice(cache.projectDir), canonical);
	if (cachePathOpt.isNull) return typeof(return).init;
	auto cachePath = cast(fp.string.String) cachePathOpt.get;
	scope(exit) fp.string.free(cachePath);
	cast(void) writeFileAtomic(fp.string.slice(cachePath), fp.dynarray.slice(written.bytes)); // cache write failure is non-fatal
	return typeof(return)(ifaceHash);
}


// --- helpers -----------------------------------------------------------------

private bool recordImportedRoot(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] canonical, size_t level) {
	foreach (ref item; fp.dynarray.slice(evaluation.imports))
		if (item.level == level && fp.string.slice(item.path) == canonical) return true;
	const copy = fp.string.clone(canonical);
	if (copy.isNull && canonical.length > 0) {
		evaluation.refused = true;
		return false;
	}
	auto owned = copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	if (fp.dynarray.pushBack(evaluation.imports, doir.core.evaluation.ImportedModule([root], level, owned))) return true;
	fp.string.free(owned);
	evaluation.refused = true;
	return false;
}

private bool recordLoaded(ref ModuleCache cache, const(char)[] path, ecrs.registry.EntityId root, size_t level, ulong interfaceHash, bool portable) {
	foreach (ref item; fp.dynarray.slice(cache.loaded)) {
		if (item.root == root) {
			item.interfaceHash = interfaceHash;
			item.portable = portable;
			return true;
		}
	}
	const copy = fp.string.clone(path);
	if (copy.isNull && path.length > 0) return false;
	auto owned = copy.isNull ? fp.string.String.init : cast(fp.string.String) copy.get;
	if (fp.dynarray.pushBack(cache.loaded, LoadedCacheRecord(owned, root, level, interfaceHash, portable))) return true;
	fp.string.free(owned);
	return false;
}

private bool evaluateIsolated(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	fp.dynarray.DynamicArray!(doir.core.evaluation.Frame) savedStack;
	savedStack = evaluation.stack;
	fp.dynarray.DynamicArray!(doir.core.evaluation.State) savedStates;
	savedStates = evaluation.states;
	evaluation.stack = typeof(evaluation.stack).init;
	evaluation.states = typeof(evaluation.states).init;
	scope(exit) {
		mergeStates(savedStates, evaluation.states, evaluation.refused);
		fp.dynarray.free(evaluation.stack);
		fp.dynarray.free(evaluation.states);
		evaluation.stack = savedStack;
		evaluation.states = savedStates;
	}
	return doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, root);
}

private void mergeStates(ref fp.dynarray.DynamicArray!(doir.core.evaluation.State) savedStates, ref const fp.dynarray.DynamicArray!(doir.core.evaluation.State) importedStates, ref bool refused) {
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

private size_t countErrors(ref const doir.core.evaluation.Evaluation evaluation) {
	size_t count = 0;
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics))
		if (item.kind == diagnose.Kind.error) ++count;
	return count;
}

private bool pastedFilesMatch(ref const doir.core.modules.ModuleHeader header, const(char)[] basePath, doir.core.evaluation.ReadFile readFile) {
	foreach (ref item; fp.dynarray.slice(header.pasted)) {
		const pathOpt = doir.core.imports.normalizePath(basePath, fp.string.slice(item.path));
		if (pathOpt.isNull) return false;
		auto resolved = cast(fp.string.String) pathOpt.get;
		scope(exit) fp.string.free(resolved);
		const read = readFile(fp.string.slice(resolved));
		if (read.isNull) return false;
		auto text = cast(fp.string.String) read.get;
		scope(exit) fp.string.free(text);
		if (doir.core.modules.hashText(fp.string.slice(text)) != item.textHash) return false;
	}
	return true;
}

private bool pastedFilesMatchEval(ref const doir.core.modules.ModuleHeader header, const(char)[] basePath, ref const doir.core.evaluation.Evaluation evaluation) {
	foreach (ref item; fp.dynarray.slice(header.pasted)) {
		const pathOpt = doir.core.imports.normalizePath(basePath, fp.string.slice(item.path));
		if (pathOpt.isNull) return false;
		auto resolved = cast(fp.string.String) pathOpt.get;
		scope(exit) fp.string.free(resolved);
		const read = doir.core.evaluation.readSourceFile(evaluation, fp.string.slice(resolved));
		if (read.isNull) return false;
		auto text = cast(fp.string.String) read.get;
		scope(exit) fp.string.free(text);
		if (doir.core.modules.hashText(fp.string.slice(text)) != item.textHash) return false;
	}
	return true;
}

private bool collectPastedInputs(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] basePath, ref fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) outPasted, ref fp.dynarray.DynamicArray!(fp.string.String) ownedPaths) {
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) stack;
	scope(exit) fp.dynarray.free(stack);
	if (!fp.dynarray.pushBack(stack, root)) return false;
	while (fp.dynarray.size(stack) > 0) {
		immutable current = stack[fp.dynarray.size(stack) - 1];
		fp.dynarray.removeLast(stack);
		if (const pasted = ecrs.context.findComponent!(doir.core.components.semantics.Pasted)(*store, current)) {
			if (const file = doir.core.evaluation.fileOf(evaluation, pasted.root)) {
				const relOpt = relativePathFrom(basePath, fp.string.slice(file.path));
				if (relOpt.isNull) return false;
				auto owned = cast(fp.string.String) relOpt.get;
				const relSlice = fp.string.slice(owned);
				bool seen = false;
				foreach (ref existing; fp.dynarray.slice(outPasted))
					if (existing.path == relSlice) seen = true;
				if (seen) {
					fp.string.free(owned);
				} else {
					if (!fp.dynarray.pushBack(ownedPaths, owned)) {
						fp.string.free(owned);
						return false;
					}
					const storedSlice = fp.string.slice(ownedPaths[fp.dynarray.size(ownedPaths) - 1]);
					immutable hash = doir.core.modules.hashText(fp.string.slice(file.text));
					if (!fp.dynarray.pushBack(outPasted, doir.core.modules.PastedInput(storedSlice, hash))) return false;
				}
			}
		}
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, current))
			foreach (child; fp.dynarray.slice(block.related))
				if (!fp.dynarray.pushBack(stack, child)) return false;
	}
	return true;
}

private bool collectDirectDepInputs(ref const ModuleCache cache, ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] basePath, ref fp.dynarray.DynamicArray!(doir.core.modules.DepInput) outDeps, ref fp.dynarray.DynamicArray!(fp.string.String) ownedPaths) {
	auto store = evaluation.store;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) stack;
	scope(exit) fp.dynarray.free(stack);
	if (!fp.dynarray.pushBack(stack, root)) return false;
	while (fp.dynarray.size(stack) > 0) {
		immutable current = stack[fp.dynarray.size(stack) - 1];
		fp.dynarray.removeLast(stack);
		if (const view = ecrs.context.findComponent!(doir.core.components.semantics.ImportedView)(*store, current)) {
			bool seen = false;
			foreach (ref existing; fp.dynarray.slice(outDeps))
				if (existing.root == view.importedRoot) seen = true;
			if (!seen) {
				if (!appendDepForRoot(cache, view.importedRoot, basePath, outDeps, ownedPaths)) return false;
			}
		}
		if (const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, current))
			foreach (child; fp.dynarray.slice(block.related))
				if (!fp.dynarray.pushBack(stack, child)) return false;
	}
	return true;
}

private bool appendDepForRoot(ref const ModuleCache cache, ecrs.registry.EntityId depRoot, const(char)[] basePath, ref fp.dynarray.DynamicArray!(doir.core.modules.DepInput) outDeps, ref fp.dynarray.DynamicArray!(fp.string.String) ownedPaths) {
	foreach (ref item; fp.dynarray.slice(cache.loaded)) {
		if (item.root != depRoot) continue;
		const relOpt = relativePathFrom(basePath, fp.string.slice(item.path));
		if (relOpt.isNull) return false;
		auto owned = cast(fp.string.String) relOpt.get;
		if (!fp.dynarray.pushBack(ownedPaths, owned)) {
			fp.string.free(owned);
			return false;
		}
		const relSlice = fp.string.slice(ownedPaths[fp.dynarray.size(ownedPaths) - 1]);
		return fp.dynarray.pushBack(outDeps, doir.core.modules.DepInput(relSlice, depRoot, item.interfaceHash));
	}
	return true;
}

private std.typecons.Nullable!(fp.string.String) relativePathFrom(const(char)[] baseFile, const(char)[] targetFile) {
	if (targetFile.length > 0 && targetFile[0] == '/') {
		if (baseFile.length == 0 || baseFile[0] != '/') {
			const copy = fp.string.clone(targetFile);
			return copy.isNull ? typeof(return).init : typeof(return)(cast(fp.string.String) copy.get);
		}
	}
	size_t dirEnd = baseFile.length;
	while (dirEnd > 0 && baseFile[dirEnd - 1] != '/' && baseFile[dirEnd - 1] != '\\') --dirEnd;
	const baseDir = dirEnd > 0 ? baseFile[0 .. dirEnd - 1] : "";

	fp.dynarray.DynamicArray!(const(char)[]) baseParts;
	fp.dynarray.DynamicArray!(const(char)[]) targetParts;
	scope(exit) {
		fp.dynarray.free(baseParts);
		fp.dynarray.free(targetParts);
	}
	if (!splitPathSegments(baseDir, baseParts) || !splitPathSegments(targetFile, targetParts))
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

private bool splitPathSegments(const(char)[] path, ref fp.dynarray.DynamicArray!(const(char)[]) outParts) {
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

private const(char)[] stripProjectPrefix(const(char)[] projectDir, const(char)[] cleanPath) {
	if (projectDir.length == 0 || projectDir == ".") return cleanPath;
	if (fp.string.startsWith(cleanPath, projectDir)) {
		const rest = cleanPath[projectDir.length .. $];
		if (rest.length > 0 && rest[0] == '/') return rest[1 .. $];
	}
	return cleanPath;
}

private const(char)[] stripDoirExtension(const(char)[] path) {
	if (fp.string.endsWith(path, ".doir")) return path[0 .. $ - 5];
	return path;
}

private const(char)[] baseNameOf(const(char)[] path) {
	size_t start = path.length;
	while (start > 0 && path[start - 1] != '/' && path[start - 1] != '\\') --start;
	return path[start .. $];
}

private void formatHex64(ulong value, ref char[16] buffer) {
	static immutable char[16] digits = "0123456789abcdef";
	foreach_reverse (index; 0 .. 16) {
		buffer[index] = digits[value & 0xF];
		value >>= 4;
	}
}

private bool ensureParentDirectories(const(char)[] path) {
	foreach (index; 0 .. path.length) {
		if (path[index] != '/' && path[index] != '\\') continue;
		if (index == 0) continue;
		cast(void) fp.io.directory.createDirectory(path[0 .. index]); // existing parent returns alreadyExists
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Mirrored path mapping strips `.doir`, appends `.bin.doir`, preserves `.bin.doir`, and hashes out-of-tree paths under `_external/`.
	auto inside = mirroredPath("out/mods", "src", "src/math/vec.doir").get;
	scope(exit) fp.string.free(inside);
	assert(fp.string.slice(inside) == "out/mods/math/vec.bin.doir", "project-internal path mirrors relative to projectDir");

	auto alreadyBinary = mirroredPath("out/mods", "src", "vendor/lib.bin.doir").get;
	scope(exit) fp.string.free(alreadyBinary);
	assert(fp.string.slice(alreadyBinary) == "vendor/lib.bin.doir", "explicit .bin.doir path stays untouched");

	auto external = mirroredPath("out/mods", "src", "/opt/shared/util.doir").get;
	scope(exit) fp.string.free(external);
	assert(fp.string.startsWith(fp.string.slice(external), "out/mods/_external/"), "out-of-tree path goes under _external/");
	assert(fp.string.endsWith(fp.string.slice(external), "-util.bin.doir"), "out-of-tree path keeps stem and .bin.doir suffix");

	auto stdPath = standardCachePath("out/mods").get;
	scope(exit) fp.string.free(stdPath);
	assert(fp.string.slice(stdPath) == "out/mods/_std/standard.bin.doir", "std cache path sits under _std/standard.bin.doir");
}
