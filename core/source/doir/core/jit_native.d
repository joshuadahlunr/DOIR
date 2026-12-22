/// Full-path DOIR-backend native x86-64 JIT and comptime execution engine (`roadmap.md` Phase 12, `C-Interpret`, `H-Det`, `L-Lower`).
/// Compiles lowered comptime functions through the real DOIR compiler pipeline (`architectures/architecture.x86.doir` + `abis/abi.x86_64.sysv.doir` + `os/os.comptime.doir` + `formats/format.jit.doir`, or any user `compiler.jit_backend(level)` override) via `doir.core.emit.emitStandaloneFunction`, `doir.core.emission.placeSections`, and `doir.core.jit_loader.loadImage` into strictly W^X-sealed memory.
/// Routes checked `ComptimeMemory` operations, `N-Undefined` arithmetic traps, `N-Overflow` predicates, cooperative `IL-Steps` deadline polls, `DG-Assert`, `HostServices`, and `std.os.*` hooks through register-preserving W^X runtime stubs with zero RWX mappings.
///
/// Examples:
/// ---
/// static import doir.core.jit;
/// assert(doir.core.jit.isValidEngine(nativeEngine()));
/// assert(nativeEngine().name == "x64");
/// ---
module doir.core.jit_native;

static import bc.thread;
static import doir.core.components.ast;
static import doir.core.components.lowering;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.emission;
static import doir.core.emit;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.host_memory;
static import doir.core.host_names;
static import doir.core.jit;
static import doir.core.jit_loader;
static import doir.core.limits;
static import doir.core.lowering;
static import doir.core.modules;
static import doir.core.parse;
static import doir.core.paste;
static import doir.core.positions;
static import doir.core.primitives;
static import doir.core.profile;
static import doir.core.regalloc;
static import doir.core.resolution;
static import doir.core.semantics;
static import doir.core.std.memory;
static import doir.core.std.numbers;
static import doir.core.std.os;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.io;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import std.algorithm.mutation;
static import std.typecons;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Whether the full-path native x86-64 System V JIT engine can execute on this host.
enum bool supported = () {
	version(X86_64) {
		version(Posix) return fp.pointer.executableMemorySupported;
		else return false;
	} else return false;
}();

/// Maximum distinct function specialization slots supported by one native JIT runtime slab.
enum size_t maxNativeSlots = 512;

/// Caller-owned configuration forwarded via `NativeEngine` context when executing on `nativeEngine()`.
struct NativeJitContext {
	doir.core.evaluation.Evaluation* evaluation = null; /// Active build evaluation containing `targetRoot`.
	ecrs.registry.EntityId targetRoot = ecrs.registry.invalidEntity; /// Evaluated DOIR target backend namespace (e.g. `x64_comptime_jit` or `compiler.jit_backend(level)`).
}

/// Returns the in-process `NativeEngine` descriptor for the DOIR-backend native x86-64 JIT (`roadmap.md` Phase 12).
///
/// Returns: Pointer to the immutable `x64` `NativeEngine` descriptor.
///
/// Examples:
/// ---
/// assert(nativeEngine().name == "x64");
/// ---
const(doir.core.jit.NativeEngine)* nativeEngine() {
	return &nativeX64Engine;
}

/// Returns the System V AMD64 register profile matching `abis/abi.x86_64.sysv.doir` (`xmm0..xmm11` allocatable, `xmm12..xmm14` float/vector scratch, `r10..r11` general scratch, reserving `xmm15` for internal encoder ops).
///
/// Params:
///   targetIndex = Per-target component index.
///
/// Returns: Populated `RegisterProfile` matching `abis/abi.x86_64.sysv.doir`.
///
/// Examples:
/// ---
/// const profile = nativeX64Profile(0);
/// assert(profile.generalArgRegs.length == 6);
/// assert(profile.floatRegs.length == 12);
/// ---
doir.core.regalloc.RegisterProfile nativeX64Profile(size_t targetIndex = 0) {
	static immutable uint[11] general = [7, 6, 2, 1, 8, 9, 3, 12, 13, 14, 15];
	static immutable uint[12] floating = [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];
	static immutable uint[6] genArgs = [7, 6, 2, 1, 8, 9];
	static immutable uint[8] floatArgs = [16, 17, 18, 19, 20, 21, 22, 23];
	static immutable uint[2] genScratch = [10, 11];
	static immutable uint[3] floatScratch = [28, 29, 30];

	doir.core.regalloc.RegisterProfile profile;
	profile.targetIndex = targetIndex;
	profile.generalRegs = general[];
	profile.floatRegs = floating[];
	profile.vectorRegs = floating[];
	profile.generalArgRegs = genArgs[];
	profile.floatArgRegs = floatArgs[];
	profile.vectorArgRegs = floatArgs[];
	profile.generalScratchRegs = genScratch[];
	profile.floatScratchRegs = floatScratch[];
	profile.vectorScratchRegs = floatScratch[];
	profile.generalReturnReg = 0;
	profile.floatReturnReg = 16;
	profile.vectorReturnReg = 16;
	profile.spillSlotBytes = 8;
	profile.spillAlignment = 8;
	profile.vectorSpillSlotBytes = 16;
	profile.vectorSpillAlignment = 16;
	profile.callsClobberCallerSaved = true;
	profile.unifiedArgSlots = false;
	profile.vectorSharesFloatBank = true;
	profile.calleeSavedMask[0] = (1UL << 3) | (1UL << 12) | (1UL << 13) | (1UL << 14) | (1UL << 15);
	return profile;
}

/// Reports whether `targetRoot` declares a Mizu backend namespace (`mizu : namespace = ...`), so `compiler.jit_backend(mizu)` runs on baked-in Mizu regardless of host architecture.
///
/// Params:
///   evaluation = Evaluation owning `targetRoot`.
///   targetRoot = Backend target namespace entity.
///
/// Returns: True when `targetRoot` contains a `mizu` namespace or `mizu.doir` instructions.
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
/// assert(!isMizuTarget(evaluation, ecrs.context.invalidEntity));
/// ---
bool isMizuTarget(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetRoot) {
	if (targetRoot == ecrs.registry.invalidEntity || evaluation.store is null || evaluation.strings is null) return false;
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, targetRoot);
	if (block is null) return false;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == "mizu")
			return true;
	}
	return false;
}

/// Optional on-disk `.bin.doir` backend cache callbacks supplied by full `DOIR` (`doir.module_cache`) without introducing a layering dependency from `DOIRcore` upward.
struct BackendDiskCache {
	void* context = null; /// Opaque cache state forwarded to `check` and `save`.
	bool function(void* context, const(char)[] backendPath, const(char)[] primaryText, ulong hash, doir.core.evaluation.ReadFile reader, ref fp.dynarray.DynamicArray!ubyte outBytes) @nogc nothrow check = null; /// Loads a fresh cached `.bin.doir` backend snapshot into `outBytes`, returning true on cache hit.
	void function(void* context, ref doir.core.evaluation.Evaluation evaluation, ref doir.core.emission.Emission emission, ecrs.registry.EntityId targetRoot, const(char)[] backendPath, const(char)[] primaryText, ulong hash) @nogc nothrow save = null; /// Persists a newly compiled backend snapshot to disk.
}

/// Loads a precompiled `x64_comptime_jit` `.bin.doir` backend snapshot directly from memory bytes into `evaluation.store` (`roadmap.md` Phase 13).
///
/// Params:
///   evaluation = Active evaluation (must hold `compiler.doir` at its bottom level).
///   backendBytes = Precompiled `.bin.doir` bytes produced from `reference/backends.comptime_x64.doir`.
///   virtualPath = Virtual path label attached to the loaded backend module.
///   targetRoot = Input/output target namespace entity (`x64_comptime_jit`).
///
/// Returns: True when `targetRoot` is ready for native JIT emission.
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
/// ecrs.registry.EntityId target = ecrs.registry.invalidEntity;
/// assert(!loadComptimeTargetFromBytes(evaluation, null, "backend.bin.doir", target));
/// ---
bool loadComptimeTargetFromBytes(ref doir.core.evaluation.Evaluation evaluation, const(ubyte)[] backendBytes, const(char)[] virtualPath, ref ecrs.registry.EntityId targetRoot) @trusted {
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null || backendBytes.length == 0)
		return false;
	if (targetRoot != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, targetRoot))
		return true;
	if (fp.dynarray.size(evaluation.levels) == 0) return false;
	return spliceComptimeTargetBytes(evaluation, backendBytes, virtualPath, targetRoot);
}

/// Ensures `targetRoot` points to the evaluated `x64_comptime_jit` namespace inside `evaluation.store`, loading and caching `reference/backends.comptime_x64.doir` once per process (and on disk when `diskCache` is supplied).
/// Splices the cached backend outside `evaluation.levels` with `writes = null` so user resolution and incremental query logs remain untouched.
///
/// Params:
///   evaluation = Active build evaluation (must hold `compiler.doir` at its bottom level).
///   preludeDir = Directory holding `reference/backends.comptime_x64.doir` (empty string for current checkout root).
///   diskCache = Optional on-disk `.bin.doir` backend cache callbacks, or null.
///   targetRoot = Input/output cached target namespace entity (reused immediately if already valid).
///
/// Returns: True when `targetRoot` is ready for native JIT emission, false on unreadable files or refusal.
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
/// ecrs.registry.EntityId target = ecrs.context.invalidEntity;
/// assert(!ensureDefaultComptimeTarget(evaluation, "/definitely/nonexistent/", null, target));
/// ---
bool ensureDefaultComptimeTarget(ref doir.core.evaluation.Evaluation evaluation, const(char)[] preludeDir, const(BackendDiskCache)* diskCache, ref ecrs.registry.EntityId targetRoot) @trusted {
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null) return false;
	if (targetRoot != ecrs.registry.invalidEntity && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, targetRoot))
		return true;
	if (fp.dynarray.size(evaluation.levels) == 0) return false;

	auto path = joinPreludePath(preludeDir, "reference/backends.comptime_x64.doir");
	if (path.isNull) return false;
	scope(exit) fp.string.free(path);

	version(DoirPhaseProfile) immutable t0 = bc.thread.monotonicNanoseconds();
	const cached = obtainDefaultBackendBytes(evaluation, preludeDir, fp.string.slice(path), diskCache);
	version(DoirPhaseProfile) immutable t1 = bc.thread.monotonicNanoseconds();
	if (cached.length == 0) return false;
	immutable spliced = spliceComptimeTargetBytes(evaluation, cached, fp.string.slice(path), targetRoot);
	version(DoirPhaseProfile) {
		immutable t2 = bc.thread.monotonicNanoseconds();
		cast(void) fp.io.print(fp.io.Console.error, "[PROF] ensureDefaultComptimeTarget: obtain=", (t1 - t0) / 1_000_000, "ms splice=", (t2 - t1) / 1_000_000, "ms bytes=", cached.length, "\n");
	}
	return spliced;
}

/// Copies the compiled `.bin.doir` snapshot for `reference/backends.comptime_x64.doir` into `output` so embedders can persist it for warm zero-parse Core JIT startup (`roadmap.md` Phase 13).
///
/// Params:
///   evaluation = Active evaluation holding `compiler.doir` at its bottom level.
///   preludeDir = Directory holding `reference/backends.comptime_x64.doir`.
///   diskCache = Optional on-disk `.bin.doir` backend cache callbacks, or null.
///   output = Receives a copy of the `.bin.doir` bytes.
///
/// Returns: True on success, false if unreadable or allocation fails.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// fp.dynarray.DynamicArray!ubyte bytes;
/// assert(!exportDefaultBackendBytes(evaluation, "/nonexistent/", null, bytes));
/// ---
bool exportDefaultBackendBytes(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] preludeDir, const(BackendDiskCache)* diskCache, ref fp.dynarray.DynamicArray!ubyte output) @trusted {
	if (evaluation.store is null || evaluation.strings is null || evaluation.positions is null) return false;
	auto path = joinPreludePath(preludeDir, "reference/backends.comptime_x64.doir");
	if (path.isNull) return false;
	scope(exit) fp.string.free(path);
	const cached = obtainDefaultBackendBytes(evaluation, preludeDir, fp.string.slice(path), diskCache);
	if (cached.length == 0) return false;
	return fp.dynarray.concatenate(output, cached);
}

private bool spliceComptimeTargetBytes(ref doir.core.evaluation.Evaluation evaluation, const(ubyte)[] payload, const(char)[] virtualPath, ref ecrs.registry.EntityId targetRoot) @trusted {
	doir.core.evaluation.WriteLog* savedWrites = null;
	std.algorithm.mutation.swap(savedWrites, evaluation.writes);
	immutable savedCreateHook = evaluation.demand.createEntity;
	immutable savedPendingAt = evaluation.pendingAt;
	immutable savedReason = evaluation.pendingReason;
	evaluation.demand.createEntity = null;
	scope(exit) {
		std.algorithm.mutation.swap(savedWrites, evaluation.writes);
		evaluation.demand.createEntity = savedCreateHook;
		evaluation.pendingAt = savedPendingAt;
		evaluation.pendingReason = savedReason;
	}

	immutable loadedRoot = doir.core.modules.loadModuleInterface(evaluation, ecrs.registry.invalidEntity, payload, virtualPath, 0, doir.core.modules.TargetCheck.ignore);
	if (loadedRoot == ecrs.registry.invalidEntity) return false;
	targetRoot = findNamedChild(evaluation, loadedRoot, "x64_comptime_jit");
	return targetRoot != ecrs.registry.invalidEntity;
}


// --- process-static backend `.bin.doir` cache --------------------------------

private struct ProcessBackendCache {
	fp.string.String path;
	fp.dynarray.DynamicArray!ubyte bytes;
	ulong sourceHash = 0;
}

private __gshared ProcessBackendCache processCache;

private const(char)[] findCompilerText(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] preludeDir, ref fp.string.String ownedFallback) @trusted {
	const levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length != 0) {
		immutable builtinRoot = levels[$ - 1];
		foreach (ref file; fp.dynarray.slice(evaluation.files))
			if (file.root == builtinRoot && fp.string.size(file.text) != 0)
				return fp.string.slice(file.text);
	}
	auto compPath = joinPreludePath(preludeDir, "reference/compiler.doir");
	if (compPath.isNull) return null;
	scope(exit) fp.string.free(compPath);
	auto loaded = doir.core.evaluation.readSourceFile(evaluation, fp.string.slice(compPath));
	if (loaded.isNull) return null;
	ownedFallback = loaded.get;
	loaded = typeof(loaded).init;
	return fp.string.slice(ownedFallback);
}

private const(ubyte)[] obtainDefaultBackendBytes(ref const doir.core.evaluation.Evaluation evaluation, const(char)[] preludeDir, const(char)[] backendPath, const(BackendDiskCache)* diskCache) @trusted {
	auto text = doir.core.evaluation.readSourceFile(evaluation, backendPath);
	if (text.isNull) return null;
	scope(exit) fp.string.free(text.get);
	fp.string.String ownedCompiler;
	scope(exit) fp.string.free(ownedCompiler);
	const compilerText = findCompilerText(evaluation, preludeDir, ownedCompiler);
	if (compilerText.length == 0) return null;
	const primaryText = fp.string.slice(text.get);
	immutable hash = doir.core.modules.hashText(primaryText) ^ doir.core.modules.hashText(compilerText);
	if (fp.dynarray.size(processCache.bytes) != 0 && processCache.sourceHash == hash && fp.string.slice(processCache.path) == backendPath)
		return fp.dynarray.slice(processCache.bytes);

	fp.dynarray.DynamicArray!ubyte diskBytes;
	if (diskCache !is null && diskCache.check !is null
		&& diskCache.check(cast(void*) diskCache.context, backendPath, primaryText, hash, evaluation.readFile, diskBytes)) {
		storeProcessCache(backendPath, hash, fp.dynarray.slice(diskBytes));
		fp.dynarray.free(diskBytes);
		return fp.dynarray.slice(processCache.bytes);
	}
	fp.dynarray.free(diskBytes);

	fp.dynarray.DynamicArray!ubyte built;
	scope(exit) fp.dynarray.free(built);
	if (!compileDefaultBackendToBytes(evaluation, backendPath, primaryText, compilerText, hash, diskCache, built))
		return null;
	storeProcessCache(backendPath, hash, fp.dynarray.slice(built));
	return fp.dynarray.slice(processCache.bytes);
}

private void storeProcessCache(const(char)[] backendPath, ulong hash, const(ubyte)[] payload) @trusted {
	fp.string.free(processCache.path);
	fp.dynarray.free(processCache.bytes);
	std.typecons.Nullable!(fp.string.String) copied;
	copied = fp.string.clone(backendPath);
	if (!copied.isNull) processCache.path = copied.get;
	cast(void) fp.dynarray.concatenate(processCache.bytes, payload);
	processCache.sourceHash = hash;
}

private bool addTextFile(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, const(char)[] path, const(char)[] text) {
	auto cloned = fp.string.clone(text);
	if (cloned.isNull) return false;
	if (!doir.core.evaluation.addFile(evaluation, root, path, cloned.get)) {
		fp.string.free(cloned.get);
		return false;
	}
	return true;
}

private bool compileDefaultBackendToBytes(ref const doir.core.evaluation.Evaluation sourceEval, const(char)[] backendPath, const(char)[] primaryText, const(char)[] compilerText, ulong hash, const(BackendDiskCache)* diskCache, ref fp.dynarray.DynamicArray!ubyte output) @trusted {
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	evaluation.profile = doir.core.profile.Profile.full;
	evaluation.readFile = sourceEval.readFile;
	evaluation.readFileHook = sourceEval.readFileHook;
	evaluation.readFileContext = cast(void*) sourceEval.readFileContext;

	doir.core.emission.Emission tempEmission;
	scope(exit) doir.core.emission.free(tempEmission);
	evaluation.builtinHook = &backendBuildFold;
	evaluation.builtinContext = &tempEmission;

	auto builtinParsed = doir.core.parse.parse(store, strings, positions, compilerText);
	auto backendParsed = doir.core.parse.parse(store, strings, positions, primaryText);
	if (builtinParsed.isNull || backendParsed.isNull) return false;
	if (!addTextFile(evaluation, builtinParsed.get.root, "reference/compiler.doir", compilerText)
		|| !addTextFile(evaluation, backendParsed.get.root, backendPath, primaryText))
		return false;
	if (!doir.core.evaluation.addLevel(evaluation, backendParsed.get.root)
		|| !doir.core.evaluation.addLevel(evaluation, builtinParsed.get.root))
		return false;
	if (!doir.core.paste.pasteFiles(evaluation, backendParsed.get.root)) return false;

	immutable okBuiltin = doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, builtinParsed.get.root);
	if (!okBuiltin) return false;
	immutable targetNs = findNamedChild(evaluation, backendParsed.get.root, "x64_comptime_jit");
	if (targetNs == ecrs.registry.invalidEntity) return false;
	cast(void) doir.core.semantics.evaluate(evaluation, targetNs, null);
	if (!doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, targetNs))
		return false;
	immutable objectNs = findNamedChild(evaluation, targetNs, "object");
	if (objectNs != ecrs.registry.invalidEntity
		&& !doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(evaluation, objectNs))
		return false;

	fp.dynarray.DynamicArray!(doir.core.modules.PastedInput) pasted;
	scope(exit) fp.dynarray.free(pasted);
	foreach (ref file; fp.dynarray.slice(evaluation.files)) {
		if (file.root == builtinParsed.get.root || file.root == backendParsed.get.root) continue;
		if (!fp.dynarray.pushBack(pasted, doir.core.modules.PastedInput(fp.string.slice(file.path), doir.core.modules.hashText(fp.string.slice(file.text)))))
			return false;
	}
	doir.core.modules.WriteOptions opts;
	opts.sourcePath = backendPath;
	opts.sourceHash = doir.core.modules.hashText(primaryText);
	opts.pasted = fp.dynarray.slice(pasted);
	opts.includeAll = true;
	opts.eagerBodies = true;
	opts.overrideSensitivity = true;
	opts.targetSensitivity = doir.core.evaluation.TargetSensitivity.machineNamespace;
	opts.targetFingerprint = hash;
	std.typecons.Nullable!(doir.core.modules.SerializedModule) writtenOpt;
	writtenOpt = doir.core.modules.writeModule(evaluation, backendParsed.get.root, opts);
	if (writtenOpt.isNull) return false;
	auto written = writtenOpt.get;
	scope(exit) doir.core.modules.free(written);
	if (!fp.dynarray.concatenate(output, fp.dynarray.slice(written.bytes))) return false;
	if (diskCache !is null && diskCache.save !is null)
		diskCache.save(cast(void*) diskCache.context, evaluation, tempEmission, backendParsed.get.root, backendPath, primaryText, hash);
	return true;
}

private extern(C) doir.core.host.HookResult backendBuildFold(void* host, ecrs.registry.EntityId site, ecrs.registry.EntityId call, ecrs.registry.EntityId prototype, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @trusted {
	auto evaluation = cast(doir.core.evaluation.Evaluation*) host;
	auto emission = cast(doir.core.emission.Emission*) evaluation.builtinContext;
	const given = count == 0 ? null : arguments[0 .. count];
	char[128] pathBuf;
	const path = doir.core.profile.builtinPath(*evaluation, prototype, pathBuf);
	if (path == "load_library") return doir.core.host.loadLibrary(*evaluation, site, given, *result);
	if (path == "load_from_library") return doir.core.host.loadFromLibrary(*evaluation, site, given, *result);
	if (path == "set_symbol_name") return doir.core.host.setSymbolName(*evaluation, site, given, *result);
	if (path == "paste_file") {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Pasted)(*evaluation.store, call))
			return doir.core.host.HookResult.pending;
		const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
		*result = doir.core.components.semantics.Comptime([declared is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, declared.type)], 0, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if ((path == "shift_right" && count == 2) || (path == "truncate_to_byte" && count == 1)) {
		ulong value = given[0].bits & 0xFF;
		if (count == 2) value = given[1].bits >= 64 ? 0 : given[0].bits >> given[1].bits;
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	if (path == "assembler.register_range" || path == "assembler.unified_argument_slots" || fp.string.endsWith(path, "_registers") || fp.string.endsWith(path, "_register_range") || path == "jit_backend" || fp.string.startsWith(path, "levels.")) {
		*result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}
	return doir.core.emission.foldWith(*evaluation, *emission, call, prototype, given, result);
}

private fp.string.String joinPreludePath(const(char)[] preludeDir, const(char)[] relative) {
	fp.string.String outPath;
	if (preludeDir.length != 0) {
		if (!fp.string.concatenate(outPath, preludeDir)) return fp.string.String.init;
		if (preludeDir[$ - 1] != '/' && preludeDir[$ - 1] != '\\' && !fp.string.concatenate(outPath, "/")) {
			fp.string.free(outPath);
			return fp.string.String.init;
		}
	}
	if (!fp.string.concatenate(outPath, relative)) {
		fp.string.free(outPath);
		return fp.string.String.init;
	}
	return outPath;
}

private ecrs.registry.EntityId findNamedChild(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, const(char)[] wanted) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == wanted)
			return entry;
	}
	return ecrs.registry.invalidEntity;
}


// --- W^X runtime stub slab and trap unwinding --------------------------------

private struct TrapFrame {
	ulong rbx;
	ulong rbp;
	ulong r12;
	ulong r13;
	ulong r14;
	ulong r15;
	ulong rsp;
	ulong rip;
}

private alias InvokeTrampolineFn = extern(C) ulong function(void* entry, const(ulong)* gprArgs, const(ulong)* xmmArgs, const(ulong)* stackArgs, size_t stackArgCount, TrapFrame* frame, ulong* outFltBits, ubyte* outTrapped) @nogc nothrow;

private alias UnwindTrapFn = extern(C) void function(TrapFrame* frame) @nogc nothrow;

private struct StubSlab {
	void* base = null;
	size_t mappedBytes = 0;
	InvokeTrampolineFn invoke = null;
	UnwindTrapFn unwind = null;
	void* ctDispatch = null;
	void* ctPoll = null;
	void* ctEnterFrame = null;
	void* ctExitFrame = null;
	void* lazyHelper = null;
	void* guardedHelper = null;
	void* slotStubsBase = null;
	void* lazyThunksBase = null;
	void* guardedEntriesBase = null;
}

private void freeSlab(ref StubSlab slab) @trusted {
	if (slab.base !is null) cast(void) fp.pointer.freePages(slab.base, slab.mappedBytes);
	slab = StubSlab.init;
}

private struct ByteBuf {
	ubyte* data = null;
	size_t pos = 0;
	size_t cap = 0;
	bool overflow = false;
}

private void putB(ref ByteBuf buffer, ubyte value) @trusted {
	if (buffer.pos >= buffer.cap) {
		buffer.overflow = true;
		return;
	}
	buffer.data[buffer.pos++] = value;
}

private void putBytes(T...)(ref ByteBuf buffer, T bytes) @trusted {
	static foreach (i; 0 .. T.length)
		putB(buffer, cast(ubyte) bytes[i]);
}

private void putU32(ref ByteBuf buffer, uint value) {
	putB(buffer, cast(ubyte) (value & 0xFF));
	putB(buffer, cast(ubyte) ((value >> 8) & 0xFF));
	putB(buffer, cast(ubyte) ((value >> 16) & 0xFF));
	putB(buffer, cast(ubyte) ((value >> 24) & 0xFF));
}

private void putU64(ref ByteBuf buffer, ulong value) {
	putU32(buffer, cast(uint) (value & 0xFFFF_FFFF));
	putU32(buffer, cast(uint) (value >> 32));
}

private void patchU32At(ref ByteBuf buffer, size_t at, uint value) @trusted {
	if (at + 4 > buffer.cap) return;
	buffer.data[at] = cast(ubyte) (value & 0xFF);
	buffer.data[at + 1] = cast(ubyte) ((value >> 8) & 0xFF);
	buffer.data[at + 2] = cast(ubyte) ((value >> 16) & 0xFF);
	buffer.data[at + 3] = cast(ubyte) ((value >> 24) & 0xFF);
}

private void alignTo(ref ByteBuf buffer, size_t alignment) {
	while ((buffer.pos % alignment) != 0) putB(buffer, 0x90);
}

private void emitMovAbs64(ref ByteBuf buffer, ubyte reg, ulong imm) {
	putB(buffer, cast(ubyte) (0x48 | ((reg >> 3) & 1)));
	putB(buffer, cast(ubyte) (0xB8 | (reg & 7)));
	putU64(buffer, imm);
}

private void emitSaveXmm(ref ByteBuf buffer, size_t count) {
	immutable bytes = count * 16;
	putBytes(buffer, 0x48, 0x81, 0xEC);
	putU32(buffer, cast(uint) bytes);
	foreach (k; 0 .. count) {
		putB(buffer, 0xF3);
		if (k >= 8) putB(buffer, 0x44);
		putBytes(buffer, 0x0F, 0x7F, cast(ubyte) (0x84 | ((k & 7) << 3)), 0x24);
		putU32(buffer, cast(uint) (k * 16));
	}
}

private void emitRestoreXmm(ref ByteBuf buffer, size_t count) {
	immutable bytes = count * 16;
	foreach (k; 0 .. count) {
		putB(buffer, 0xF3);
		if (k >= 8) putB(buffer, 0x44);
		putBytes(buffer, 0x0F, 0x6F, cast(ubyte) (0x84 | ((k & 7) << 3)), 0x24);
		putU32(buffer, cast(uint) (k * 16));
	}
	putBytes(buffer, 0x48, 0x81, 0xC4);
	putU32(buffer, cast(uint) bytes);
}

private void emitInvokeStackArgs(ref ByteBuf buffer) {
	putBytes(buffer, 0x4D, 0x85, 0xC0); // test r8, r8
	putBytes(buffer, 0x0F, 0x84); // jz no_stack_args
	immutable noStackPatch = buffer.pos;
	putU32(buffer, 0);
	putBytes(buffer, 0x4D, 0x8D, 0x60, 0x01); // lea r12, [r8 + 1]
	putBytes(buffer, 0x49, 0x83, 0xE4, 0xFE); // and r12, -2
	putBytes(buffer, 0x49, 0xC1, 0xE4, 0x03); // shl r12, 3
	putBytes(buffer, 0x4C, 0x29, 0xE4); // sub rsp, r12
	putBytes(buffer, 0x4D, 0x31, 0xED); // xor r13, r13
	immutable loopTop = buffer.pos;
	putBytes(buffer, 0x4D, 0x39, 0xC5); // cmp r13, r8
	putBytes(buffer, 0x73, 0x10); // jae done_copy (+16 bytes)
	putBytes(buffer, 0x4E, 0x8B, 0x34, 0xE9); // mov r14, [rcx + r13*8]
	putBytes(buffer, 0x4E, 0x89, 0x34, 0xEC); // mov [rsp + r13*8], r14
	putBytes(buffer, 0x49, 0xFF, 0xC5); // inc r13
	putBytes(buffer, 0xE9); // jmp rel32 loopTop
	putU32(buffer, cast(uint) (cast(int) loopTop - cast(int) (buffer.pos + 4)));
	patchU32At(buffer, noStackPatch, cast(uint) (buffer.pos - (noStackPatch + 4)));
}

private void emitInvokeStub(ref ByteBuf buffer) {
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putBytes(buffer, 0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57); // push rbx, r12..r15
	putBytes(buffer, 0x48, 0x83, 0xEC, 0x08); // sub rsp, 8 (16-byte aligned)
	putBytes(buffer, 0x49, 0x89, 0x59, 0x00); // mov [r9+0], rbx
	putBytes(buffer, 0x49, 0x89, 0x69, 0x08); // mov [r9+8], rbp
	putBytes(buffer, 0x4D, 0x89, 0x61, 0x10); // mov [r9+16], r12
	putBytes(buffer, 0x4D, 0x89, 0x69, 0x18); // mov [r9+24], r13
	putBytes(buffer, 0x4D, 0x89, 0x71, 0x20); // mov [r9+32], r14
	putBytes(buffer, 0x4D, 0x89, 0x79, 0x28); // mov [r9+40], r15
	putBytes(buffer, 0x49, 0x89, 0x61, 0x30); // mov [r9+48], rsp
	putBytes(buffer, 0x48, 0x8D, 0x05); // lea rax, [rip + disp32]
	immutable ripPatch = buffer.pos;
	putU32(buffer, 0);
	putBytes(buffer, 0x49, 0x89, 0x41, 0x38); // mov [r9+56], rax

	putBytes(buffer, 0x49, 0x89, 0xFB); // mov r11, rdi
	putBytes(buffer, 0x49, 0x89, 0xF2); // mov r10, rsi
	putBytes(buffer, 0x48, 0x89, 0xD0); // mov rax, rdx
	foreach (k; 0 .. 8)
		putBytes(buffer, 0xF3, 0x0F, 0x6F, cast(ubyte) (0x40 | (k << 3)), cast(ubyte) (k * 16));
	emitInvokeStackArgs(buffer);

	putBytes(buffer, 0x49, 0x8B, 0x7A, 0x00); // mov rdi, [r10+0]
	putBytes(buffer, 0x49, 0x8B, 0x72, 0x08); // mov rsi, [r10+8]
	putBytes(buffer, 0x49, 0x8B, 0x52, 0x10); // mov rdx, [r10+16]
	putBytes(buffer, 0x49, 0x8B, 0x4A, 0x18); // mov rcx, [r10+24]
	putBytes(buffer, 0x4D, 0x8B, 0x42, 0x20); // mov r8, [r10+32]
	putBytes(buffer, 0x4D, 0x8B, 0x4A, 0x28); // mov r9, [r10+40]
	putBytes(buffer, 0x31, 0xC0); // xor eax, eax
	putBytes(buffer, 0x41, 0xFF, 0xD3); // call r11

	putBytes(buffer, 0x4C, 0x8B, 0x55, 0x10); // mov r10, [rbp+16]
	putBytes(buffer, 0xF3, 0x41, 0x0F, 0x7F, 0x02); // movdqu [r10], xmm0
	putBytes(buffer, 0x4C, 0x8B, 0x55, 0x18); // mov r10, [rbp+24]
	putBytes(buffer, 0x41, 0xC6, 0x02, 0x00); // mov byte ptr [r10], 0
	putBytes(buffer, 0x48, 0x8D, 0x65, 0xD8); // lea rsp, [rbp - 40]
	putBytes(buffer, 0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x5D, 0xC3);

	immutable trapLanding = buffer.pos;
	patchU32At(buffer, ripPatch, cast(uint) (trapLanding - (ripPatch + 4)));
	putBytes(buffer, 0x4C, 0x8B, 0x55, 0x18); // mov r10, [rbp+24]
	putBytes(buffer, 0x41, 0xC6, 0x02, 0x01); // mov byte ptr [r10], 1
	putBytes(buffer, 0x31, 0xC0); // xor eax, eax
	putBytes(buffer, 0x48, 0x8D, 0x65, 0xD8); // lea rsp, [rbp - 40]
	putBytes(buffer, 0x41, 0x5F, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x5D, 0xC3);
}

private void emitUnwindStub(ref ByteBuf buffer) {
	putBytes(buffer, 0x48, 0x8B, 0x5F, 0x00); // mov rbx, [rdi+0]
	putBytes(buffer, 0x48, 0x8B, 0x6F, 0x08); // mov rbp, [rdi+8]
	putBytes(buffer, 0x4C, 0x8B, 0x67, 0x10); // mov r12, [rdi+16]
	putBytes(buffer, 0x4C, 0x8B, 0x6F, 0x18); // mov r13, [rdi+24]
	putBytes(buffer, 0x4C, 0x8B, 0x77, 0x20); // mov r14, [rdi+32]
	putBytes(buffer, 0x4C, 0x8B, 0x7F, 0x28); // mov r15, [rdi+40]
	putBytes(buffer, 0x48, 0x8B, 0x67, 0x30); // mov rsp, [rdi+48]
	putBytes(buffer, 0xFF, 0x67, 0x38); // jmp qword ptr [rdi+56]
}

private void emitCtDispatchStub(ref ByteBuf buffer, ulong runtimeAddr, ulong handlerAddr) {
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putBytes(buffer, 0x57, 0x56, 0x52, 0x51, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53); // push rdi..r11
	emitSaveXmm(buffer, 15);
	putBytes(buffer, 0x48, 0x8D, 0x75, 0x10); // lea rsi, [rbp+16]
	putBytes(buffer, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
	emitMovAbs64(buffer, 7, runtimeAddr);
	emitMovAbs64(buffer, 0, handlerAddr);
	putBytes(buffer, 0xFF, 0xD0); // call rax
	putBytes(buffer, 0x48, 0x8D, 0xA5); // lea rsp, [rbp - 304]
	putU32(buffer, cast(uint) (-304));
	emitRestoreXmm(buffer, 15);
	putBytes(buffer, 0x41, 0x5B, 0x41, 0x5A, 0x41, 0x59, 0x41, 0x58, 0x59, 0x5A, 0x5E, 0x5F);
	putBytes(buffer, 0x5D, 0xC3); // pop rbp; ret
}

private void emitVoidPreserveStub(ref ByteBuf buffer, ulong runtimeAddr, ulong handlerAddr) {
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putB(buffer, 0x50); // push rax
	putBytes(buffer, 0x57, 0x56, 0x52, 0x51, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53);
	emitSaveXmm(buffer, 15);
	putBytes(buffer, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
	emitMovAbs64(buffer, 7, runtimeAddr);
	emitMovAbs64(buffer, 0, handlerAddr);
	putBytes(buffer, 0xFF, 0xD0);
	putBytes(buffer, 0x48, 0x8D, 0xA5); // lea rsp, [rbp - 312]
	putU32(buffer, cast(uint) (-312));
	emitRestoreXmm(buffer, 15);
	putBytes(buffer, 0x41, 0x5B, 0x41, 0x5A, 0x41, 0x59, 0x41, 0x58, 0x59, 0x5A, 0x5E, 0x5F);
	putBytes(buffer, 0x58, 0x5D, 0xC3); // pop rax; pop rbp; ret
}

private void emitPollStub(ref ByteBuf buffer, ulong runtimeAddr, ulong counterAddr, ulong handlerAddr) {
	putB(buffer, 0x50); // push rax
	emitMovAbs64(buffer, 0, counterAddr);
	putBytes(buffer, 0x48, 0xFF, 0x08); // dec qword ptr [rax]
	putBytes(buffer, 0x0F, 0x85); // jnz fast_done
	immutable donePatch = buffer.pos;
	putU32(buffer, 0);
	putBytes(buffer, 0x48, 0xC7, 0x00); // mov qword ptr [rax], 1024
	putU32(buffer, 1024);
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putBytes(buffer, 0x57, 0x56, 0x52, 0x51, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53);
	emitSaveXmm(buffer, 15);
	putBytes(buffer, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
	emitMovAbs64(buffer, 7, runtimeAddr);
	emitMovAbs64(buffer, 0, handlerAddr);
	putBytes(buffer, 0xFF, 0xD0);
	putBytes(buffer, 0x48, 0x8D, 0xA5); // lea rsp, [rbp - 304]
	putU32(buffer, cast(uint) (-304));
	emitRestoreXmm(buffer, 15);
	putBytes(buffer, 0x41, 0x5B, 0x41, 0x5A, 0x41, 0x59, 0x41, 0x58, 0x59, 0x5A, 0x5E, 0x5F);
	putB(buffer, 0x5D); // pop rbp
	patchU32At(buffer, donePatch, cast(uint) (buffer.pos - (donePatch + 4)));
	putBytes(buffer, 0x58, 0xC3); // pop rax; ret
}

private void emitLazyHelperStub(ref ByteBuf buffer, ulong runtimeAddr, ulong compilerAddr) {
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putBytes(buffer, 0x57, 0x56, 0x52, 0x51, 0x41, 0x50, 0x41, 0x51); // push rdi..r9
	emitSaveXmm(buffer, 8);
	putBytes(buffer, 0x48, 0x83, 0xE4, 0xF0); // and rsp, -16
	putBytes(buffer, 0x89, 0xC6); // mov esi, eax
	emitMovAbs64(buffer, 7, runtimeAddr);
	emitMovAbs64(buffer, 0, compilerAddr);
	putBytes(buffer, 0xFF, 0xD0); // call rax
	putBytes(buffer, 0x49, 0x89, 0xC3); // mov r11, rax
	putBytes(buffer, 0x48, 0x8D, 0xA5); // lea rsp, [rbp - 176]
	putU32(buffer, cast(uint) (-176));
	emitRestoreXmm(buffer, 8);
	putBytes(buffer, 0x41, 0x59, 0x41, 0x58, 0x59, 0x5A, 0x5E, 0x5F);
	putB(buffer, 0x5D); // pop rbp
	putBytes(buffer, 0x41, 0xFF, 0xE3); // jmp r11
}

private void emitGuardedEntryHelper(ref ByteBuf buffer, ulong runtimeAddr, ulong handlerAddr) {
	putBytes(buffer, 0x55, 0x48, 0x89, 0xE5); // push rbp; mov rbp, rsp
	putBytes(buffer, 0x48, 0x81, 0xEC); // sub rsp, 208 (stays 16-byte aligned)
	putU32(buffer, 208);
	putBytes(buffer, 0x48, 0x89, 0x7D, 0xD0); // mov [rbp-48], rdi
	putBytes(buffer, 0x48, 0x89, 0x75, 0xD8); // mov [rbp-40], rsi
	putBytes(buffer, 0x48, 0x89, 0x55, 0xE0); // mov [rbp-32], rdx
	putBytes(buffer, 0x48, 0x89, 0x4D, 0xE8); // mov [rbp-24], rcx
	putBytes(buffer, 0x4C, 0x89, 0x45, 0xF0); // mov [rbp-16], r8
	putBytes(buffer, 0x4C, 0x89, 0x4D, 0xF8); // mov [rbp-8], r9
	foreach (k; 0 .. 8) {
		putBytes(buffer, 0xF3, 0x0F, 0x7F, cast(ubyte) (0x85 | (k << 3)));
		putU32(buffer, cast(uint) (-176 + cast(int) (k * 16)));
	}
	emitMovAbs64(buffer, 7, runtimeAddr); // rdi = runtime
	putBytes(buffer, 0x4C, 0x89, 0xDE); // mov rsi, r11 (slot)
	putBytes(buffer, 0x48, 0x8D, 0x55, 0xD0); // lea rdx, [rbp-48] (gprArgs)
	putBytes(buffer, 0x48, 0x8D, 0x8D); // lea rcx, [rbp-176] (xmmArgs)
	putU32(buffer, cast(uint) (-176));
	putBytes(buffer, 0x4C, 0x8D, 0x45, 0x10); // lea r8, [rbp+16] (callerStackArgs)
	putBytes(buffer, 0x4C, 0x8D, 0x8D); // lea r9, [rbp-192] (&outXmm0)
	putU32(buffer, cast(uint) (-192));
	emitMovAbs64(buffer, 0, handlerAddr); // rax = &doirNativeGuardedCall
	putBytes(buffer, 0xFF, 0xD0); // call rax
	putBytes(buffer, 0xF3, 0x0F, 0x6F, 0x85); // movdqu xmm0, [rbp-192]
	putU32(buffer, cast(uint) (-192));
	putBytes(buffer, 0xC9, 0xC3); // leave; ret
}

private bool buildStubSlab(ref StubSlab slab, void* runtimePtr, ulong* pollCounterPtr, void** slotJumpTablePtr) @trusted {
	static if (!supported) {
		return false;
	} else {
		enum size_t slabRequestBytes = 49_152;
		slab.base = fp.pointer.allocatePages(slabRequestBytes, slab.mappedBytes);
		if (slab.base is null) return false;
		ByteBuf buffer = ByteBuf(cast(ubyte*) slab.base, 0, slab.mappedBytes, false);

		immutable rtAddr = cast(ulong) cast(size_t) runtimePtr;
		size_t guardedHelperOffset = 0;
		immutable lazyHelperOffset = emitCoreRuntimeStubs(buffer, slab, rtAddr, cast(ulong) cast(size_t) pollCounterPtr, guardedHelperOffset);
		emitSlotJumpStubs(buffer, slab, slotJumpTablePtr, lazyHelperOffset, guardedHelperOffset);
		if (buffer.overflow || !fp.pointer.protectPagesExecutable(slab.base, slab.mappedBytes)) {
			freeSlab(slab);
			return false;
		}
		return true;
	}
}

private size_t emitCoreRuntimeStubs(ref ByteBuf buffer, ref StubSlab slab, ulong rtAddr, ulong counterAddr, ref size_t guardedHelperOffset) @trusted {
	alignTo(buffer, 16);
	slab.invoke = cast(InvokeTrampolineFn) (buffer.data + buffer.pos);
	emitInvokeStub(buffer);
	alignTo(buffer, 16);
	slab.unwind = cast(UnwindTrapFn) (buffer.data + buffer.pos);
	emitUnwindStub(buffer);
	alignTo(buffer, 16);
	slab.ctDispatch = buffer.data + buffer.pos;
	emitCtDispatchStub(buffer, rtAddr, cast(ulong) cast(size_t) &doirCtDispatch);
	alignTo(buffer, 16);
	slab.ctPoll = buffer.data + buffer.pos;
	emitPollStub(buffer, rtAddr, counterAddr, cast(ulong) cast(size_t) &doirCtCheckDeadline);
	alignTo(buffer, 16);
	slab.ctEnterFrame = buffer.data + buffer.pos;
	emitVoidPreserveStub(buffer, rtAddr, cast(ulong) cast(size_t) &doirCtEnterFrame);
	alignTo(buffer, 16);
	slab.ctExitFrame = buffer.data + buffer.pos;
	emitVoidPreserveStub(buffer, rtAddr, cast(ulong) cast(size_t) &doirCtExitFrame);
	alignTo(buffer, 16);
	immutable lazyHelperOffset = buffer.pos;
	slab.lazyHelper = buffer.data + buffer.pos;
	emitLazyHelperStub(buffer, rtAddr, cast(ulong) cast(size_t) &doirCtCompileLazy);
	alignTo(buffer, 16);
	guardedHelperOffset = buffer.pos;
	slab.guardedHelper = buffer.data + buffer.pos;
	emitGuardedEntryHelper(buffer, rtAddr, cast(ulong) cast(size_t) &doirNativeGuardedCall);
	return lazyHelperOffset;
}

private void emitSlotJumpStubs(ref ByteBuf buffer, ref StubSlab slab, void** slotJumpTablePtr, size_t lazyHelperOffset, size_t guardedHelperOffset) @trusted {
	alignTo(buffer, 16);
	slab.slotStubsBase = buffer.data + buffer.pos;
	foreach (slot; 0 .. maxNativeSlots) {
		immutable start = buffer.pos;
		emitMovAbs64(buffer, 0, cast(ulong) cast(size_t) &slotJumpTablePtr[slot]);
		putBytes(buffer, 0xFF, 0x20); // jmp qword ptr [rax]
		while (buffer.pos < start + 16) putB(buffer, 0x90);
	}
	alignTo(buffer, 16);
	slab.lazyThunksBase = buffer.data + buffer.pos;
	foreach (slot; 0 .. maxNativeSlots) {
		immutable start = buffer.pos;
		putB(buffer, 0xB8); // mov eax, imm32
		putU32(buffer, cast(uint) slot);
		putB(buffer, 0xE9); // jmp rel32 lazyHelper
		putU32(buffer, cast(uint) (cast(int) lazyHelperOffset - cast(int) (buffer.pos + 4)));
		while (buffer.pos < start + 16) putB(buffer, 0x90);
	}
	alignTo(buffer, 16);
	slab.guardedEntriesBase = buffer.data + buffer.pos;
	foreach (slot; 0 .. maxNativeSlots) {
		immutable start = buffer.pos;
		putBytes(buffer, 0x41, 0xBB); // mov r11d, imm32
		putU32(buffer, cast(uint) slot);
		putB(buffer, 0xE9); // jmp rel32 guardedHelper
		putU32(buffer, cast(uint) (cast(int) guardedHelperOffset - cast(int) (buffer.pos + 4)));
		while (buffer.pos < start + 16) putB(buffer, 0x90);
	}
}

private void* slotStubAddress(ref const StubSlab slab, size_t slot) @trusted {
	return cast(ubyte*) slab.slotStubsBase + slot * 16;
}

private void* lazyThunkAddress(ref const StubSlab slab, size_t slot) @trusted {
	return cast(ubyte*) slab.lazyThunksBase + slot * 16;
}

private void* guardedEntryAddress(ref const StubSlab slab, size_t slot) @trusted {
	return cast(ubyte*) slab.guardedEntriesBase + slot * 16;
}


// --- native JIT runtime state ------------------------------------------------

private struct TypeMeta {
	ulong width = 64;
	bool signed = false;
	bool isFloat = false;
	bool isVector = false;
}

private struct NativeSlot {
	doir.core.jit_loader.LoadedImage image;
	ecrs.registry.EntityId symbolEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId importEntity = ecrs.registry.invalidEntity;
	TypeMeta[doir.core.lowering.maxArguments] paramMeta;
	size_t paramCount = 0;
	TypeMeta returnMeta;
	bool compiled = false;
}

private enum NativeHookKind : ubyte { assertHook, statementHook, osCall, externalCall }

private struct NativeHookRecord {
	NativeHookKind kind = NativeHookKind.assertHook;
	ecrs.registry.EntityId statement = ecrs.registry.invalidEntity;
	const(char)[] message;
	char[64] osName = 0;
	size_t osNameLen = 0;
	TypeMeta returnMeta;
	doir.core.jit.HostExternalCallback externalCallback = null;
	void* externalUserdata = null;
	doir.core.jit.FunctionSignature externalSignature;
}

private struct NativeExternalImport {
	ecrs.registry.EntityId callee = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId importEntity = ecrs.registry.invalidEntity;
	void* entryAddress = null;
}

private struct NativeStaticBacking {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	ubyte* data = null;
	size_t sizeBytes = 0;
}

private struct NativeJitRuntime {
	doir.core.jit.JitHost* host = null;
	doir.core.evaluation.Evaluation* evaluation = null;
	ecrs.registry.EntityId targetRoot = ecrs.registry.invalidEntity;
	doir.core.emit.EmitCore emitState;
	doir.core.emission.Emission emission;
	ecrs.registry.EntityId slotLibraryEntity = ecrs.registry.invalidEntity;
	ecrs.registry.EntityId externalLibraryEntity = ecrs.registry.invalidEntity;
	fp.dynarray.DynamicArray!NativeSlot slots;
	fp.dynarray.DynamicArray!NativeHookRecord hooks;
	fp.dynarray.DynamicArray!NativeExternalImport externalImports;
	fp.dynarray.DynamicArray!NativeStaticBacking staticBackings;
	void*[maxNativeSlots] slotJumpTable;
	StubSlab slab;
	TrapFrame* activeTrapFrame = null;
	ulong pollCounter = 1024;
	doir.core.jit.JitComptimeConfig comptime;
	doir.core.jit.TrapCode trapCode = doir.core.jit.TrapCode.none;
	const(char)[] failureMessage;
	bool hookPending = false;
	bool failed = false;
	size_t compilingSlot = fp.pointer.notFound;
	bool emissionSeeded = false;
}


// --- integer width normalization helpers -------------------------------------

private ulong maskBits(ulong bits, ulong width) {
	return width >= 64 ? bits : bits & ((1UL << width) - 1);
}

private ulong signExtendBits(ulong bits, ulong width) {
	if (width == 0 || width >= 64) return bits;
	immutable masked = bits & ((1UL << width) - 1);
	immutable signBit = 1UL << (width - 1);
	return (masked & signBit) != 0 ? (masked | ~((1UL << width) - 1)) : masked;
}

private ulong normalizeForX64(ulong bits, ulong width, bool signed, bool isFloat) {
	if (isFloat) {
		if (width != 0 && width < 64) return maskBits(bits, width);
		return bits;
	}
	return signed ? signExtendBits(bits, width) : maskBits(bits, width);
}

private TypeMeta typeMetaOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId typeEntity) {
	if (typeEntity == ecrs.registry.invalidEntity) return TypeMeta(64, false, false, false);
	immutable resolved = doir.core.types.demandThrough(evaluation, typeEntity);
	if (doir.core.regalloc.registerClassOf(evaluation, resolved) == doir.core.regalloc.RegisterClass.vector)
		return TypeMeta(128, false, false, true);
	if (doir.core.types.shapeOf(*evaluation.store, resolved) != doir.core.types.Shape.base)
		return TypeMeta(64, false, false, false);
	immutable number = doir.core.regalloc.numberOf(evaluation, resolved);
	return TypeMeta(number.width == 0 ? 64 : number.width, number.signed, number.float_, false);
}


// --- trap unwinding and runtime comptime helpers -----------------------------

private void raiseTrap(NativeJitRuntime* runtime, doir.core.jit.TrapCode code, const(char)[] message, bool isPending = false) @trusted {
	runtime.trapCode = code;
	runtime.failureMessage = message;
	runtime.hookPending = isPending;
	runtime.failed = !isPending;
	if (runtime.activeTrapFrame !is null && runtime.slab.unwind !is null)
		runtime.slab.unwind(runtime.activeTrapFrame);
}

private doir.core.jit.TrapCode trapForMemoryFault(doir.core.std.memory.MemoryFault fault) {
	return fault == doir.core.std.memory.MemoryFault.outOfMemory
		? doir.core.jit.TrapCode.outOfMemory : doir.core.jit.TrapCode.memoryFault;
}

private void trapFromMemory(NativeJitRuntime* runtime, string fallback) @trusted {
	auto mem = runtime.comptime.comptimeMemory;
	immutable code = mem !is null ? trapForMemoryFault(mem.lastFault) : doir.core.jit.TrapCode.memoryFault;
	const detail = (mem !is null && mem.faultDetail.length != 0) ? mem.faultDetail : fallback;
	raiseTrap(runtime, code, detail);
}

private extern(C) void doirCtCheckDeadline(NativeJitRuntime* runtime) @trusted {
	if (runtime is null || runtime.comptime.deadlineNs == 0) return;
	if (bc.thread.monotonicNanoseconds() >= runtime.comptime.deadlineNs)
		raiseTrap(runtime, doir.core.jit.TrapCode.timeout, "IL-Steps: comptime evaluation exceeded its wall-clock deadline");
}

private extern(C) void doirCtEnterFrame(NativeJitRuntime* runtime) @trusted {
	if (runtime !is null && runtime.comptime.comptimeMemory !is null)
		doir.core.std.memory.enterFrame(*runtime.comptime.comptimeMemory);
}

private extern(C) void doirCtExitFrame(NativeJitRuntime* runtime) @trusted {
	if (runtime !is null && runtime.comptime.comptimeMemory !is null)
		doir.core.std.memory.exitFrame(*runtime.comptime.comptimeMemory);
}

private extern(C) void* doirCtCompileLazy(NativeJitRuntime* runtime, uint slot) @trusted {
	if (runtime is null || !doir.core.jit.compileLazySlot(runtime.host, slot)
		|| slot >= fp.dynarray.size(runtime.slots) || !runtime.slots[slot].compiled
		|| runtime.slots[slot].image.entryAddress is null) {
		raiseTrap(runtime, doir.core.jit.TrapCode.invalidCall, "native JIT failed to compile lazy callee");
		return null;
	}
	return runtime.slots[slot].image.entryAddress;
}

private extern(C) ulong doirCtDispatch(NativeJitRuntime* runtime, const(ulong)* frame) @trusted {
	if (runtime is null || frame is null) return 0;
	immutable fnId = frame[0];
	immutable a0 = frame[1];
	immutable a1 = frame[2];
	immutable a2 = frame[3];
	immutable a3 = frame[4];
	immutable a4 = frame[5];

	if ((fnId >= 2 && fnId <= 7) || fnId == 18) return dispatchStackOp(runtime, fnId, a0, a1, a2, a3);
	if (fnId >= 8 && fnId <= 12) return dispatchPointerOp(runtime, fnId, a0, a1, a2, a3);
	if (fnId == 13 || fnId == 14 || fnId == 19 || fnId == 20 || fnId == 21)
		return dispatchMathOp(runtime, fnId, a0, a1, a2, a3, a4);
	if (fnId >= 15 && fnId <= 17) return dispatchHookOp(runtime, fnId, a0, a1, a2);
	if (fnId == 22) return dispatchVectorMemOp(runtime, a0, a1, a2, a3, a4);
	raiseTrap(runtime, doir.core.jit.TrapCode.invalidCall, "native JIT encountered unknown comptime dispatch id");
	return 0;
}

private ulong dispatchVectorMemOp(NativeJitRuntime* runtime, ulong mode, ulong baseAddress, ulong byteWidth, ulong bufPtr, ulong byteOff) @trusted {
	auto mem = runtime.comptime.comptimeMemory;
	if (mem is null) {
		raiseTrap(runtime, doir.core.jit.TrapCode.memoryFault, "MEM-Comptime: checked vector memory operation requires ComptimeMemory");
		return 0;
	}
	doir.core.std.memory.resetFault(*mem);
	immutable bytes = byteWidth == 0 ? 1 : cast(size_t) byteWidth;
	if (mode == 0 || mode == 1) {
		const ubyte* top = doir.core.std.memory.stackTop(*mem);
		if (top is null) {
			trapFromMemory(runtime, "MEM-Stack: vector stack load or store on empty stack");
			return 0;
		}
		ubyte* address = cast(ubyte*) top + cast(size_t) baseAddress + cast(size_t) byteOff;
		if (mode == 0) {
			if (!doir.core.std.memory.checkedLoad(*mem, address, cast(ubyte*) cast(size_t) bufPtr, bytes))
				trapFromMemory(runtime, "MEM-Stack: checked vector stack.load fault");
		} else if (!doir.core.std.memory.checkedStore(*mem, address, cast(const(ubyte)*) cast(size_t) bufPtr, bytes)) {
			trapFromMemory(runtime, "MEM-Stack: checked vector stack.store fault");
		}
		return 0;
	}
	ubyte* address = cast(ubyte*) cast(size_t) baseAddress + cast(size_t) byteOff;
	if (mode == 2) {
		if (!doir.core.std.memory.checkedLoad(*mem, address, cast(ubyte*) cast(size_t) bufPtr, bytes))
			trapFromMemory(runtime, "MEM-Access: checked vector pointers.load fault");
	} else if (!doir.core.std.memory.checkedStore(*mem, address, cast(const(ubyte)*) cast(size_t) bufPtr, bytes)) {
		trapFromMemory(runtime, "MEM-Access: checked vector pointers.store fault");
	}
	return 0;
}

private ulong dispatchStackOp(NativeJitRuntime* runtime, ulong fnId, ulong a0, ulong a1, ulong a2, ulong a3) @trusted {
	auto mem = runtime.comptime.comptimeMemory;
	if (mem is null) {
		raiseTrap(runtime, doir.core.jit.TrapCode.memoryFault, "MEM-Comptime: checked stack operation requires ComptimeMemory");
		return 0;
	}
	doir.core.std.memory.resetFault(*mem);
	if (fnId == 2 || fnId == 18) {
		immutable elemBytes = a0 == 0 ? 1UL : a0;
		immutable alignBytes = a1 == 0 ? 1UL : a1;
		immutable count = fnId == 18 ? a2 : 1UL;
		if (count != 0 && elemBytes > size_t.max / count) {
			raiseTrap(runtime, doir.core.jit.TrapCode.outOfMemory, "IL-Memory: stack array allocation overflowed size_t");
			return 0;
		}
		ubyte* ptr = doir.core.std.memory.stackAllocate(*mem, cast(size_t) (elemBytes * count), cast(size_t) alignBytes);
		if (ptr is null) trapFromMemory(runtime, "IL-Memory: comptime stack allocation failed");
		return cast(ulong) cast(size_t) ptr;
	}
	if (fnId == 3) {
		ubyte* ptr = doir.core.std.memory.stackPush(*mem, cast(size_t) a0, a1 == 0 ? 1 : cast(size_t) a1);
		if (ptr is null) trapFromMemory(runtime, "MEM-Stack: comptime stack.push failed");
		return cast(ulong) cast(size_t) ptr;
	}
	if (fnId == 4) {
		if (!doir.core.std.memory.stackRestore(*mem, cast(const(ubyte)*) cast(size_t) a0))
			trapFromMemory(runtime, "MEM-Stack: comptime stack.restore pointer invalid");
		return 0;
	}
	if (fnId == 5) return cast(ulong) cast(size_t) doir.core.std.memory.stackTop(*mem);
	const ubyte* top = doir.core.std.memory.stackTop(*mem);
	if (top is null) trapFromMemory(runtime, "MEM-Stack: stack load or store on empty stack");
	ubyte* address = cast(ubyte*) top + cast(size_t) a0;
	if (fnId == 6) {
		ulong loaded;
		loaded = 0;
		if (!doir.core.std.memory.checkedLoadScalar(*mem, address, a1 == 0 ? 1 : cast(size_t) a1, loaded))
			trapFromMemory(runtime, "MEM-Stack: checked stack.load fault");
		return normalizeForX64(loaded, a2, a3 != 0, false);
	}
	if (!doir.core.std.memory.checkedStoreScalar(*mem, address, a2 == 0 ? 1 : cast(size_t) a2, a1))
		trapFromMemory(runtime, "MEM-Stack: checked stack.store fault");
	return a1;
}

private ulong dispatchPointerOp(NativeJitRuntime* runtime, ulong fnId, ulong a0, ulong a1, ulong a2, ulong a3) @trusted {
	auto mem = runtime.comptime.comptimeMemory;
	if (mem is null) {
		raiseTrap(runtime, doir.core.jit.TrapCode.memoryFault, "MEM-Comptime: checked pointer operation requires ComptimeMemory");
		return 0;
	}
	doir.core.std.memory.resetFault(*mem);
	if (fnId == 8) {
		ulong loaded;
		loaded = 0;
		if (!doir.core.std.memory.checkedLoadScalar(*mem, cast(const(ubyte)*) cast(size_t) a0, a1 == 0 ? 1 : cast(size_t) a1, loaded))
			trapFromMemory(runtime, "MEM-Access: checked pointers.load fault");
		return normalizeForX64(loaded, a2, a3 != 0, false);
	}
	if (fnId == 9) {
		if (!doir.core.std.memory.checkedStoreScalar(*mem, cast(ubyte*) cast(size_t) a0, a2 == 0 ? 1 : cast(size_t) a2, a1))
			trapFromMemory(runtime, "MEM-Access: checked pointers.store fault");
		return a1;
	}
	if (fnId == 10) {
		ptrdiff_t diff;
		diff = 0;
		if (!doir.core.std.memory.checkedDifference(*mem, cast(const(ubyte)*) cast(size_t) a0, cast(const(ubyte)*) cast(size_t) a1, diff))
			trapFromMemory(runtime, "MEM-Access: checked pointers.difference fault");
		return cast(ulong) diff;
	}
	if (fnId == 11) return checkedBitFieldLoad(runtime, mem, cast(const(ubyte)*) cast(size_t) a0, a1, a2, a3 != 0);
	return checkedBitFieldStore(runtime, mem, cast(ubyte*) cast(size_t) a0, a1, a2, a3);
}

private ulong checkedBitFieldLoad(NativeJitRuntime* runtime, doir.core.std.memory.ComptimeMemory* mem, const(ubyte)* base, ulong offsetBits, ulong widthBits, bool signed) @trusted {
	immutable byteOff = cast(size_t) (offsetBits / 8);
	immutable bitShift = cast(uint) (offsetBits % 8);
	immutable spanBytes = cast(size_t) ((bitShift + widthBits + 7) / 8);
	ulong raw;
	raw = 0;
	if (!doir.core.std.memory.checkedLoadScalar(*mem, base + byteOff, spanBytes == 0 ? 1 : spanBytes, raw))
		trapFromMemory(runtime, "MEM-Access: checked pointers.load_field fault");
	immutable shifted = bitShift == 0 ? raw : (raw >> bitShift);
	return normalizeForX64(shifted, widthBits, signed, false);
}

private ulong checkedBitFieldStore(NativeJitRuntime* runtime, doir.core.std.memory.ComptimeMemory* mem, ubyte* base, ulong value, ulong offsetBits, ulong widthBits) @trusted {
	immutable byteOff = cast(size_t) (offsetBits / 8);
	immutable bitShift = cast(uint) (offsetBits % 8);
	immutable spanBytes = cast(size_t) ((bitShift + widthBits + 7) / 8);
	immutable mask = doir.core.primitives.maskOf(widthBits);
	ulong merged = value & mask;
	if (bitShift != 0 || (widthBits % 8) != 0) {
		ulong existing;
		existing = 0;
		if (!doir.core.std.memory.checkedLoadScalar(*mem, base + byteOff, spanBytes == 0 ? 1 : spanBytes, existing))
			trapFromMemory(runtime, "MEM-Access: checked pointers.store_field read fault");
		merged = (existing & ~(mask << bitShift)) | ((value & mask) << bitShift);
	}
	if (!doir.core.std.memory.checkedStoreScalar(*mem, base + byteOff, spanBytes == 0 ? 1 : spanBytes, merged))
		trapFromMemory(runtime, "MEM-Access: checked pointers.store_field write fault");
	return value;
}

private doir.core.primitives.Operation checkedMathOperation(ulong code) {
	static immutable doir.core.primitives.Operation[10] table = [
		doir.core.primitives.Operation.divide,
		doir.core.primitives.Operation.divide,
		doir.core.primitives.Operation.remainder,
		doir.core.primitives.Operation.shiftLeft,
		doir.core.primitives.Operation.shiftRight,
		doir.core.primitives.Operation.remainder,
		doir.core.primitives.Operation.max,
		doir.core.primitives.Operation.min,
		doir.core.primitives.Operation.max,
		doir.core.primitives.Operation.min,
	];
	return code < table.length ? table[cast(size_t) code] : doir.core.primitives.Operation.divide;
}

private doir.core.primitives.Operation overflowOperation(ulong code) {
	static immutable doir.core.primitives.Operation[8] table = [
		doir.core.primitives.Operation.add,
		doir.core.primitives.Operation.add,
		doir.core.primitives.Operation.subtract,
		doir.core.primitives.Operation.multiply,
		doir.core.primitives.Operation.divide,
		doir.core.primitives.Operation.remainder,
		doir.core.primitives.Operation.shiftLeft,
		doir.core.primitives.Operation.negate,
	];
	return code < table.length ? table[cast(size_t) code] : doir.core.primitives.Operation.add;
}

private ulong dispatchMathOp(NativeJitRuntime* runtime, ulong fnId, ulong a0, ulong a1, ulong a2, ulong a3, ulong a4) @trusted {
	if (fnId == 20) {
		raiseTrap(runtime, doir.core.jit.TrapCode.assertion, "halt executed during comptime evaluation");
		return 0;
	}
	if (fnId == 13) {
		immutable isFloat = a0 >= 5 && a0 <= 7;
		immutable isBfloat = isFloat && (a2 & 2) != 0;
		immutable number = doir.core.primitives.Number(a1, isFloat ? true : (a2 != 0), isFloat, isBfloat);
		immutable operation = checkedMathOperation(a0);
		immutable left = maskBits(a3, a1);
		immutable right = maskBits(a4, a1);
		immutable ans = doir.core.primitives.evaluate(operation, number, left, right);
		if (ans.status == doir.core.primitives.Status.undefined)
			raiseTrap(runtime, doir.core.jit.TrapCode.undefinedOperation, "UB: undefined comptime integer division, remainder, or shift");
		return normalizeForX64(ans.bits, a1, a2 != 0, isFloat);
	}
	if (fnId == 14) {
		immutable number = doir.core.primitives.Number(a1, a2 != 0, false);
		immutable ans = doir.core.primitives.wouldOverflow(overflowOperation(a0), number, maskBits(a3, a1), maskBits(a4, a1));
		if (ans.status == doir.core.primitives.Status.undefined)
			raiseTrap(runtime, doir.core.jit.TrapCode.undefinedOperation, "UB: undefined comptime would_overflow operand");
		return ans.bits & 1;
	}
	if (fnId == 19) {
		immutable fromNum = doir.core.primitives.Number(a0, a1 != 0, false);
		immutable toNum = doir.core.primitives.Number(a2, a3 != 0, false);
		return doir.core.std.numbers.wouldOverflowTruncate(fromNum, toNum, maskBits(a4, a0)).bits & 1;
	}
	ulong outBits;
	outBits = 0;
	immutable inBits = maskBits(a4, a0);
	if (doir.core.std.numbers.doirCoreConvert(a0, cast(ubyte) a1, a2, cast(ubyte) a3, inBits, &outBits) != doir.core.primitives.Status.defined)
		raiseTrap(runtime, doir.core.jit.TrapCode.undefinedOperation, "N-FloatConvert: unsupported comptime numeric conversion");
	return normalizeForX64(outBits, a2, (a3 & 1) != 0, (a3 & 2) != 0);
}

private ulong dispatchHookOp(NativeJitRuntime* runtime, ulong fnId, ulong hookIndex, ulong argCount, ulong argsPtr) @trusted {
	if (hookIndex >= fp.dynarray.size(runtime.hooks)) {
		raiseTrap(runtime, doir.core.jit.TrapCode.invalidCall, "native JIT hook index out of bounds");
		return 0;
	}
	const hook = runtime.hooks[cast(size_t) hookIndex];
	const rawArgs = (argCount == 0 || argsPtr == 0) ? null : (cast(const(ulong)*) cast(size_t) argsPtr)[0 .. cast(size_t) argCount];

	if (fnId == 15) {
		if (rawArgs.length == 0 || (rawArgs[0] & 1) == 0)
			raiseTrap(runtime, doir.core.jit.TrapCode.assertion, hook.message.length != 0 ? hook.message : "runtime assertion failed");
		return 0;
	}
	if (fnId == 16) {
		ulong resultBits;
		resultBits = 0;
		if (hook.kind == NativeHookKind.externalCall)
			return dispatchNativeExternalHook(runtime, hook, rawArgs);
		bool isPending;
		isPending = false;
		if (runtime.comptime.statementCallback is null
			|| !runtime.comptime.statementCallback(runtime.comptime.statementContext, hook.statement, rawArgs.ptr, rawArgs.length, &resultBits, &isPending)) {
			raiseTrap(runtime, isPending ? doir.core.jit.TrapCode.hookPending : doir.core.jit.TrapCode.hookFailed,
				isPending ? "comptime statement hook returned pending" : "comptime statement hook failed", isPending);
		}
		return normalizeForX64(resultBits, hook.returnMeta.width, hook.returnMeta.signed, hook.returnMeta.isFloat);
	}
	const osName = hook.osName[0 .. hook.osNameLen];
	auto mem = runtime.comptime.comptimeMemory;
	if (runtime.comptime.comptimeMode && mem !is null && fp.string.startsWith(osName, "std.os.heap."))
		doir.core.std.memory.resetFault(*mem);
	ulong resultBits;
	resultBits = 0;
	if (!doir.core.std.os.callOsSymbol(runtime.comptime.osTable, osName, rawArgs, resultBits))
		raiseTrap(runtime, doir.core.jit.TrapCode.invalidCall, "native JIT: unknown std.os primitive");
	if (runtime.comptime.comptimeMode && osName == "std.os.process.exit")
		raiseTrap(runtime, doir.core.jit.TrapCode.exitCalled, "std.os.process.exit called during comptime evaluation");
	if (runtime.comptime.comptimeMode && mem !is null && fp.string.startsWith(osName, "std.os.heap.")
		&& mem.lastFault != doir.core.std.memory.MemoryFault.none)
		trapFromMemory(runtime, "MEM-Heap: comptime heap fault");
	return normalizeForX64(resultBits, hook.returnMeta.width, hook.returnMeta.signed, hook.returnMeta.isFloat);
}


private ulong dispatchNativeExternalHook(NativeJitRuntime* runtime, ref const NativeHookRecord hook, const(ulong)[] rawArgs) @trusted {
	immutable savedTrap = runtime.trapCode;
	const savedMessage = runtime.failureMessage;
	immutable savedPending = runtime.hookPending;
	immutable savedFailed = runtime.failed;
	ulong resultBits = 0;
	doir.core.jit.TrapCode outTrap = doir.core.jit.TrapCode.none;
	const(char)* outMsg = null;
	size_t outMsgLen = 0;
	immutable ok = hook.externalCallback !is null && hook.externalCallback(
		cast(void*) hook.externalUserdata,
		rawArgs.ptr,
		hook.externalSignature.paramKinds.ptr,
		hook.externalSignature.paramCount,
		hook.externalSignature.returnKind,
		&resultBits,
		&outTrap,
		&outMsg,
		&outMsgLen,
	);
	if (ok) {
		runtime.trapCode = savedTrap;
		runtime.failureMessage = savedMessage;
		runtime.hookPending = savedPending;
		runtime.failed = savedFailed;
		return normalizeForX64(resultBits, hook.returnMeta.width, hook.returnMeta.signed, hook.returnMeta.isFloat);
	}
	immutable trap = outTrap != doir.core.jit.TrapCode.none ? outTrap : doir.core.jit.TrapCode.hookFailed;
	const message = (outMsg !is null && outMsgLen != 0) ? outMsg[0 .. outMsgLen] : "host callback failed";
	raiseTrap(runtime, trap, message);
	return 0;
}

private extern(C) ulong doirNativeGuardedCall(NativeJitRuntime* runtime, size_t slot, const(ulong)* gprArgs, const(ulong)* xmmArgs, const(ulong)* callerStackArgs, ulong* outXmm0) @trusted {
	if (outXmm0 !is null) {
		outXmm0[0] = 0;
		outXmm0[1] = 0;
	}
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) return 0;
	if (!runtime.slots[slot].compiled && !doir.core.jit.compileLazySlot(runtime.host, slot))
		return 0;
	void* entry = runtime.slots[slot].image.entryAddress;
	if (entry is null) return 0;

	const refSlot = &runtime.slots[slot];
	size_t genIdx = 0, xmmIdx = 0, stackCount = 0;
	foreach (i; 0 .. refSlot.paramCount) {
		if (refSlot.paramMeta[i].isVector) {
			if (xmmIdx < 8) ++xmmIdx;
			else stackCount += 2;
		} else if (refSlot.paramMeta[i].isFloat && refSlot.paramMeta[i].width >= 32) {
			if (xmmIdx < 8) ++xmmIdx;
			else ++stackCount;
		} else {
			if (genIdx < 6) ++genIdx;
			else ++stackCount;
		}
	}

	runtime.trapCode = doir.core.jit.TrapCode.none;
	runtime.failureMessage = null;
	runtime.hookPending = false;
	runtime.failed = false;
	runtime.pollCounter = 1024;

	immutable savedDepth = runtime.comptime.comptimeMemory !is null ? runtime.comptime.comptimeMemory.currentFrame : 0;
	TrapFrame* savedTrapFrame;
	savedTrapFrame = runtime.activeTrapFrame;
	immutable savedDeadline = runtime.comptime.deadlineNs;
	if (savedTrapFrame is null && runtime.comptime.timeoutNs != 0)
		runtime.comptime.deadlineNs = bc.thread.monotonicNanoseconds() + runtime.comptime.timeoutNs;
	auto previousOs = doir.core.std.os.pushOsTable(runtime.comptime.osTable);
	TrapFrame frame;
	runtime.activeTrapFrame = &frame;
	scope(exit) {
		runtime.activeTrapFrame = savedTrapFrame;
		if (savedTrapFrame is null) runtime.comptime.deadlineNs = savedDeadline;
		doir.core.std.os.popOsTable(previousOs);
		if (runtime.comptime.comptimeMemory !is null) {
			while (runtime.comptime.comptimeMemory.currentFrame > savedDepth)
				doir.core.std.memory.exitFrame(*runtime.comptime.comptimeMemory);
		}
	}

	ulong[2] fltResult = 0;
	ubyte trapped = 0;
	immutable gprResult = runtime.slab.invoke(entry, gprArgs, xmmArgs, callerStackArgs, stackCount, &frame, fltResult.ptr, &trapped);
	if (trapped != 0 || runtime.failed || runtime.hookPending) {
		if (outXmm0 !is null) {
			outXmm0[0] = 0;
			outXmm0[1] = 0;
		}
		return 0;
	}
	if (outXmm0 !is null) {
		outXmm0[0] = fltResult[0];
		outXmm0[1] = fltResult[1];
	}
	return gprResult;
}


// --- StandaloneHooks callbacks for doir.core.emit ---------------------------------

private ecrs.registry.EntityId resolveNativeCallSymbol(void* rawRuntime, ecrs.registry.EntityId callSite) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return ecrs.registry.invalidEntity;
	immutable targetSlot = doir.core.jit.resolveCallSlot(runtime.host, callSite);
	if (targetSlot == fp.pointer.notFound || targetSlot >= fp.dynarray.size(runtime.slots))
		return ecrs.registry.invalidEntity;
	// Self-recursion targets the function's own local symbol for zero-indirection `call rel32`.
	if (targetSlot == runtime.compilingSlot)
		return runtime.slots[targetSlot].symbolEntity;
	return runtime.slots[targetSlot].importEntity;
}

private ecrs.registry.EntityId ensureExternalLibrary(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation) {
	if (runtime.externalLibraryEntity != ecrs.registry.invalidEntity) return runtime.externalLibraryEntity;
	immutable libEntity = ecrs.context.addEntity(*evaluation.store);
	if (libEntity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	doir.core.components.types.Library lib;
	immutable id = doir.core.strings.intern(*evaluation.strings, "doir-ext");
	if (!fp.dynarray.pushBack(lib.paths, id) || !ecrs.context.setComponent!(doir.core.components.types.Library)(*evaluation.store, libEntity, lib)) {
		fp.dynarray.free(lib.paths);
		return ecrs.registry.invalidEntity;
	}
	runtime.externalLibraryEntity = libEntity;
	return libEntity;
}

private ecrs.registry.EntityId resolveNativeExternalSymbol(void* rawRuntime, ecrs.registry.EntityId callee) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null || runtime.host is null || runtime.evaluation is null) return ecrs.registry.invalidEntity;
	const ext = doir.core.jit.resolveExternalForCallee(runtime.host, callee);
	if (ext is null || !ext.isNative || ext.nativeEntry is null) return ecrs.registry.invalidEntity;
	foreach (ref item; fp.dynarray.slice(runtime.externalImports))
		if (item.callee == callee) {
			item.entryAddress = cast(void*) ext.nativeEntry;
			return item.importEntity;
		}
	immutable libEntity = ensureExternalLibrary(*runtime, *runtime.evaluation);
	if (libEntity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable imp = ecrs.context.addEntity(*runtime.evaluation.store);
	if (imp == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	immutable extIndex = fp.dynarray.size(runtime.externalImports);
	char[24] buffer = void;
	buffer[0 .. 4] = "ext_";
	size_t pos = 4;
	size_t digits = extIndex;
	char[16] rev = void;
	size_t rlen = 0;
	do {
		rev[rlen++] = cast(char) ('0' + (digits % 10));
		digits /= 10;
	} while (digits != 0);
	while (rlen > 0) buffer[pos++] = rev[--rlen];
	immutable nameId = doir.core.strings.intern(*runtime.evaluation.strings, buffer[0 .. pos]);
	if (!ecrs.context.setComponent!(doir.core.components.types.ImportedFrom)(*runtime.evaluation.store, imp, doir.core.components.types.ImportedFrom([libEntity, ecrs.registry.invalidEntity]))
		|| !ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*runtime.evaluation.store, imp, doir.core.components.types.SymbolName(nameId)))
		return ecrs.registry.invalidEntity;
	if (!fp.dynarray.pushBack(runtime.externalImports, NativeExternalImport(callee, imp, cast(void*) ext.nativeEntry)))
		return ecrs.registry.invalidEntity;
	return imp;
}

private bool isNativeStatementHook(void* rawRuntime, ecrs.registry.EntityId statement, const(char)[] path, const(char)[] builtin) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return false;
	if (path.length == 0 && builtin.length == 0 && runtime.host !is null && runtime.evaluation !is null && runtime.evaluation.store !is null) {
		if (const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*runtime.evaluation.store, statement)) {
			immutable callee = doir.core.types.through(*runtime.evaluation.store, callComp.callee);
			const ext = doir.core.jit.resolveExternalForCallee(runtime.host, callee);
			if (ext !is null && !ext.isNative) return true;
		}
	}
	if (runtime.comptime.statementCallback is null) return false;
	if (runtime.evaluation !is null && runtime.evaluation.store !is null) {
		if (const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*runtime.evaluation.store, statement)) {
			immutable callee = doir.core.types.through(*runtime.evaluation.store, callComp.callee);
			if (ecrs.context.hasComponent!(doir.core.components.types.BoundQuery)(*runtime.evaluation.store, callee))
				return true;
		}
	}
	if (builtin.length != 0 && builtin != "assembler.share_register" && builtin != "assembler.pin_register" && builtin != "assembler.clobber_registers")
		return true;
	if (path.length == 0 || doir.core.lowering.isIntrinsicPrimitive(path)) return false;
	return doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision) !is null;
}

private ulong registerNativeAssert(void* rawRuntime, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return ulong.max;
	const(char)[] message = "runtime assertion failed";
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, statement);
	if (inputs !is null && fp.dynarray.size(inputs.related) >= 2 && evaluation.strings !is null) {
		const msgConst = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, inputs.related[1]);
		if (msgConst !is null && msgConst.kind == doir.core.components.semantics.ComptimeKind.bytes)
			message = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) msgConst.bits));
	}
	immutable index = fp.dynarray.size(runtime.hooks);
	if (!fp.dynarray.pushBack(runtime.hooks, NativeHookRecord(NativeHookKind.assertHook, statement, message)))
		return ulong.max;
	return index;
}

private ulong registerNativeStatementHook(void* rawRuntime, ecrs.registry.EntityId statement, ref doir.core.evaluation.Evaluation evaluation) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return ulong.max;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, statement);
	immutable meta = declared is null ? TypeMeta(64, false, false) : typeMetaOf(evaluation, declared.type);
	NativeHookRecord rec;
	rec.statement = statement;
	rec.returnMeta = meta;
	if (const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*evaluation.store, statement)) {
		immutable callee = doir.core.types.through(*evaluation.store, callComp.callee);
		const ext = doir.core.jit.resolveExternalForCallee(runtime.host, callee);
		if (ext !is null && !ext.isNative) {
			if (!doir.core.jit.signatureOf(evaluation, callee, rec.externalSignature)) return ulong.max;
			rec.kind = NativeHookKind.externalCall;
			rec.externalCallback = ext.genericCallback;
			rec.externalUserdata = cast(void*) ext.userdata;
			immutable index = fp.dynarray.size(runtime.hooks);
			return fp.dynarray.pushBack(runtime.hooks, rec) ? index : ulong.max;
		}
	}
	rec.kind = NativeHookKind.statementHook;
	immutable index = fp.dynarray.size(runtime.hooks);
	if (!fp.dynarray.pushBack(runtime.hooks, rec)) return ulong.max;
	return index;
}

private ulong registerNativeOsCall(void* rawRuntime, ecrs.registry.EntityId statement, const(char)[] path, ref doir.core.evaluation.Evaluation evaluation) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null || path.length + 4 > 64) return ulong.max;
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, statement);
	immutable meta = declared is null ? TypeMeta(64, false, false) : typeMetaOf(evaluation, declared.type);
	NativeHookRecord rec;
	rec.kind = NativeHookKind.osCall;
	rec.statement = statement;
	rec.returnMeta = meta;
	rec.osName[0] = 's';
	rec.osName[1] = 't';
	rec.osName[2] = 'd';
	rec.osName[3] = '.';
	foreach (i, character; path) rec.osName[4 + i] = character;
	rec.osNameLen = 4 + path.length;
	immutable index = fp.dynarray.size(runtime.hooks);
	if (!fp.dynarray.pushBack(runtime.hooks, rec)) return ulong.max;
	return index;
}

// bounded: `doir.core.limits.maxNesting`, checked at entry
private bool resolveNativeStaticTarget(NativeJitRuntime* runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetEntity, ulong byteOffset, ref ulong address, size_t depth = 0) @trusted {
	if (depth >= doir.core.limits.maxNesting || targetEntity == ecrs.registry.invalidEntity) return false;
	const slot = ecrs.context.findComponent!(doir.core.components.types.StaticSlot)(*evaluation.store, targetEntity);
	if (slot is null) {
		if (doir.core.evaluation.hasBody(*evaluation.store, targetEntity)) {
			immutable fnSlot = doir.core.jit.resolveFunctionSlot(runtime.host, targetEntity);
			if (fnSlot == fp.pointer.notFound || fnSlot >= maxNativeSlots) return false;
			address = cast(ulong) cast(size_t) slotStubAddress(runtime.slab, fnSlot);
			if (runtime.comptime.comptimeMemory !is null)
				cast(void) doir.core.std.memory.registerFunctionAddress(*runtime.comptime.comptimeMemory, targetEntity, address);
			return true;
		}
		if (runtime.comptime.comptimeMemory !is null) {
			immutable locality = doir.core.host_memory.isThreadLocalEntity(evaluation, targetEntity)
				? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
			immutable anchor = doir.core.std.memory.registerSymbolicTarget(*runtime.comptime.comptimeMemory, targetEntity, locality);
			if (anchor == 0) return false;
			address = cast(ulong) (cast(long) anchor + cast(long) byteOffset);
			return true;
		}
		return false;
	}
	if (runtime.comptime.comptimeMemory !is null)
		return resolveNativeComptimeStaticSlot(runtime, evaluation, targetEntity, slot, byteOffset, address, depth);
	return resolveNativeRuntimeStaticSlot(runtime, evaluation, targetEntity, slot, byteOffset, address, depth);
}

private bool resolveNativeComptimeStaticSlot(NativeJitRuntime* runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetEntity, const(doir.core.components.types.StaticSlot)* slot, ulong byteOffset, ref ulong address, size_t depth) @trusted {
	auto mem = runtime.comptime.comptimeMemory;
	immutable alreadyRegistered = doir.core.std.memory.findStaticBytes(*mem, targetEntity).length != 0;
	immutable access = slot.role == doir.core.components.types.StaticRole.readOnly
		? doir.core.std.memory.AccessMode.readOnly : doir.core.std.memory.AccessMode.readWrite;
	immutable locality = slot.role == doir.core.components.types.StaticRole.threadLocal
		? doir.core.std.memory.StaticLocality.threadLocal : doir.core.std.memory.StaticLocality.global;
	ubyte* base = doir.core.std.memory.registerStatic(*mem, targetEntity, fp.dynarray.slice(slot.bytes), cast(size_t) slot.sizeBytes, cast(size_t) slot.alignBytes, access, locality);
	if (base is null) return false;
	foreach (ref reloc; fp.dynarray.slice(slot.relocations)) {
		immutable isFn = reloc.target != ecrs.registry.invalidEntity && doir.core.evaluation.hasBody(*evaluation.store, reloc.target);
		if (alreadyRegistered && !isFn) continue;
		ulong targetBase;
		targetBase = 0;
		if (!resolveNativeStaticTarget(runtime, evaluation, reloc.target, 0, targetBase, depth + 1)) return false;
		immutable entry = doir.core.std.memory.ComptimeRelocation(cast(size_t) reloc.offset, reloc.target, reloc.addend, cast(size_t) reloc.widthBytes);
		if (!doir.core.std.memory.seedStaticRelocation(*mem, targetEntity, entry, targetBase)) return false;
	}
	address = cast(ulong) cast(size_t) (base + cast(ptrdiff_t) byteOffset);
	return true;
}

private bool patchNativeRuntimeReloc(NativeJitRuntime* runtime, ref doir.core.evaluation.Evaluation evaluation, ubyte* backing, size_t allocBytes, ulong offset, ecrs.registry.EntityId target, long addend, ulong widthBytes, size_t depth) @trusted {
	if (offset > allocBytes || allocBytes - offset < widthBytes) return true;
	ulong targetBase;
	targetBase = 0;
	if (!resolveNativeStaticTarget(runtime, evaluation, target, 0, targetBase, depth + 1)) return false;
	immutable patched = cast(ulong) (cast(long) targetBase + addend);
	foreach (i; 0 .. cast(size_t) widthBytes)
		backing[cast(size_t) offset + i] = cast(ubyte) ((patched >> (i * 8)) & 0xFF);
	return true;
}

private bool resolveNativeRuntimeStaticSlot(NativeJitRuntime* runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId targetEntity, const(doir.core.components.types.StaticSlot)* slot, ulong byteOffset, ref ulong address, size_t depth) @trusted {
	foreach (ref existing; fp.dynarray.slice(runtime.staticBackings))
		if (existing.entity == targetEntity && existing.data !is null) {
			address = cast(ulong) cast(size_t) (existing.data + cast(ptrdiff_t) byteOffset);
			return true;
		}
	immutable allocBytes = slot.sizeBytes == 0 ? 1 : cast(size_t) slot.sizeBytes;
	immutable allocAlign = slot.alignBytes == 0 ? 1 : cast(size_t) slot.alignBytes;
	auto backing = doir.core.std.memory.runtimeAllocate(allocBytes, allocAlign);
	if (backing is null) return false;
	foreach (i; 0 .. allocBytes) backing[i] = 0;
	const comptimeBytes = slot.role != doir.core.components.types.StaticRole.readOnly
		? doir.core.std.memory.findStaticBytes(evaluation.comptimeMemory, targetEntity) : null;
	const slotBytes = fp.dynarray.slice(slot.bytes);
	const initBytes = slotBytes.length != 0 ? slotBytes : comptimeBytes;
	immutable copyLen = initBytes.length < allocBytes ? initBytes.length : allocBytes;
	foreach (i; 0 .. copyLen) backing[i] = initBytes[i];
	if (!fp.dynarray.pushBack(runtime.staticBackings, NativeStaticBacking(targetEntity, backing, allocBytes))) {
		doir.core.std.memory.runtimeFree(backing);
		return false;
	}
	if (slot.role != doir.core.components.types.StaticRole.readOnly && comptimeBytes.length != 0) {
		foreach (ref reloc; doir.core.std.memory.findStaticRelocations(evaluation.comptimeMemory, targetEntity))
			if (!patchNativeRuntimeReloc(runtime, evaluation, backing, allocBytes, reloc.offset, reloc.target, reloc.addend, reloc.widthBytes, depth))
				return false;
	} else {
		foreach (ref reloc; fp.dynarray.slice(slot.relocations))
			if (!patchNativeRuntimeReloc(runtime, evaluation, backing, allocBytes, reloc.offset, reloc.target, reloc.addend, reloc.widthBytes, depth))
				return false;
	}
	address = cast(ulong) cast(size_t) (backing + cast(ptrdiff_t) byteOffset);
	return true;
}

private bool registerNativeComptimeConstant(void* rawRuntime, ref const doir.core.components.semantics.Comptime constant, ref doir.core.evaluation.Evaluation evaluation, ref ulong address) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return false;
	if (constant.kind == doir.core.components.semantics.ComptimeKind.bytes) {
		if (runtime.comptime.comptimeMode) {
			address = doir.core.components.semantics.comptimeBytesTag | (constant.bits & 0xFFFF_FFFFUL);
			return true;
		}
		if (evaluation.strings is null) return false;
		const text = doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) constant.bits));
		auto backing = doir.core.std.memory.runtimeAllocate(text.length + 1, 1);
		if (backing is null) return false;
		foreach (i, character; text) backing[i] = cast(ubyte) character;
		backing[text.length] = 0;
		if (!fp.dynarray.pushBack(runtime.staticBackings, NativeStaticBacking(ecrs.registry.invalidEntity, backing, text.length + 1))) {
			doir.core.std.memory.runtimeFree(backing);
			return false;
		}
		address = cast(ulong) cast(size_t) backing;
		return true;
	}
	if (constant.kind != doir.core.components.semantics.ComptimeKind.staticPointer) return false;
	return resolveNativeStaticTarget(runtime, evaluation, constant.entity, constant.bits, address);
}

private void* resolveNativeImageSymbol(void* rawRuntime, const(char)[] libraryPath, const(char)[] symbolName) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return null;
	if (libraryPath == "doir-comptime") {
		if (symbolName == "doir_ct_dispatch") return runtime.slab.ctDispatch;
		if (symbolName == "doir_ct_poll") return runtime.slab.ctPoll;
		if (symbolName == "doir_ct_enter_frame") return runtime.slab.ctEnterFrame;
		if (symbolName == "doir_ct_exit_frame") return runtime.slab.ctExitFrame;
		return null;
	}
	if (libraryPath == "doir-slot" && fp.string.startsWith(symbolName, "slot_")) {
		size_t parsed = 0;
		foreach (character; symbolName[5 .. $]) {
			if (character < '0' || character > '9') return null;
			parsed = parsed * 10 + cast(size_t) (character - '0');
		}
		if (parsed < maxNativeSlots) return slotStubAddress(runtime.slab, parsed);
	}
	if (libraryPath == "doir-ext" && fp.string.startsWith(symbolName, "ext_")) {
		size_t parsed = 0;
		foreach (character; symbolName[4 .. $]) {
			if (character < '0' || character > '9') return null;
			parsed = parsed * 10 + cast(size_t) (character - '0');
		}
		if (parsed < fp.dynarray.size(runtime.externalImports))
			return runtime.externalImports[parsed].entryAddress;
	}
	return null;
}


// --- emission setup and NativeEngine callbacks -------------------------------

private bool seedRuntimeEmission(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation) {
	if (runtime.emissionSeeded) return true;
	size_t maxIndex = 3;
	static immutable string[4] names = ["code", "read_only", "data", "zero"];
	static immutable uint[4] flags = [1, 0, 2, 6];
	size_t[4] indices = [0, 1, 2, 3];
	const objNs = findNamedChild(evaluation, runtime.targetRoot, "object");
	if (objNs != ecrs.registry.invalidEntity) {
		foreach (k, fieldName; names) {
			immutable member = findNamedChild(evaluation, objNs, fieldName);
			if (member == ecrs.registry.invalidEntity) continue;
			immutable resolved = doir.core.types.through(*evaluation.store, member);
			const found = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*evaluation.store, resolved);
			if (found !is null && found.kind == doir.core.components.semantics.ComptimeKind.integer && found.bits < 64) {
				indices[k] = cast(size_t) found.bits;
				if (indices[k] > maxIndex) maxIndex = indices[k];
			}
		}
	}
	foreach (i; 0 .. maxIndex + 1) {
		doir.core.emission.Section sec;
		sec.flags = 1;
		sec.alignment = 4096;
		if (!fp.dynarray.pushBack(runtime.emission.sections, sec)) return false;
	}
	foreach_reverse (k; 0 .. 4) {
		runtime.emission.sections[indices[k]].flags = flags[k];
		runtime.emission.sections[indices[k]].alignment = 4096;
	}
	runtime.emission.bitOrder = doir.core.emission.BitOrder.leastSignificantFirst;
	runtime.emission.staticPlacement = doir.core.emission.StaticPlacement.omit;
	runtime.emissionSeeded = true;
	return true;
}

private ecrs.registry.EntityId ensureSlotLibrary(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation) {
	if (runtime.slotLibraryEntity != ecrs.registry.invalidEntity) return runtime.slotLibraryEntity;
	immutable libEntity = ecrs.context.addEntity(*evaluation.store);
	if (libEntity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	doir.core.components.types.Library lib;
	immutable id = doir.core.strings.intern(*evaluation.strings, "doir-slot");
	if (!fp.dynarray.pushBack(lib.paths, id) || !ecrs.context.setComponent!(doir.core.components.types.Library)(*evaluation.store, libEntity, lib)) {
		fp.dynarray.free(lib.paths);
		return ecrs.registry.invalidEntity;
	}
	runtime.slotLibraryEntity = libEntity;
	return libEntity;
}

private bool prepareSlotEntities(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation, size_t slot) {
	if (runtime.slots[slot].symbolEntity != ecrs.registry.invalidEntity) return true;
	immutable libEntity = ensureSlotLibrary(runtime, evaluation);
	if (libEntity == ecrs.registry.invalidEntity) return false;
	immutable sym = ecrs.context.addEntity(*evaluation.store);
	immutable imp = ecrs.context.addEntity(*evaluation.store);
	if (sym == ecrs.registry.invalidEntity || imp == ecrs.registry.invalidEntity) return false;
	char[24] buffer = void;
	buffer[0 .. 5] = "slot_";
	size_t pos = 5;
	size_t digits = slot;
	char[16] rev = void;
	size_t rlen = 0;
	do {
		rev[rlen++] = cast(char) ('0' + (digits % 10));
		digits /= 10;
	} while (digits != 0);
	while (rlen > 0) buffer[pos++] = rev[--rlen];
	immutable nameId = doir.core.strings.intern(*evaluation.strings, buffer[0 .. pos]);
	if (!ecrs.context.setComponent!(doir.core.components.types.ImportedFrom)(*evaluation.store, imp, doir.core.components.types.ImportedFrom([libEntity, ecrs.registry.invalidEntity]))
		|| !ecrs.context.setComponent!(doir.core.components.types.SymbolName)(*evaluation.store, imp, doir.core.components.types.SymbolName(nameId)))
		return false;
	runtime.slots[slot].symbolEntity = sym;
	runtime.slots[slot].importEntity = imp;
	return true;
}

private bool nativeRegisterProfile(size_t targetIndex, ref doir.core.regalloc.RegisterProfile output) {
	output = nativeX64Profile(targetIndex);
	return true;
}

private void* nativeCreateRuntime(void* rawContext, doir.core.jit.JitHost* host) @trusted {
	static if (!supported) {
		return null;
	} else {
		auto context = cast(NativeJitContext*) rawContext;
		if (context is null || host is null || context.evaluation is null || context.targetRoot == ecrs.registry.invalidEntity)
			return null;
		auto runtime = cast(NativeJitRuntime*) fp.pointer.allocator(null, NativeJitRuntime.sizeof);
		if (runtime is null) return null;
		*runtime = NativeJitRuntime.init;
		runtime.host = host;
		runtime.evaluation = context.evaluation;
		runtime.targetRoot = context.targetRoot;
		if (!buildStubSlab(runtime.slab, runtime, &runtime.pollCounter, runtime.slotJumpTable.ptr)) {
			cast(void) fp.pointer.allocator(runtime, 0);
			return null;
		}
		foreach (i; 0 .. maxNativeSlots)
			runtime.slotJumpTable[i] = lazyThunkAddress(runtime.slab, i);
		return runtime;
	}
}

private void nativeDestroyRuntime(void* raw) @trusted {
	if (raw is null) return;
	auto runtime = cast(NativeJitRuntime*) raw;
	foreach (ref item; fp.dynarray.slice(runtime.slots)) {
		doir.core.jit_loader.free(item.image);
		if (runtime.evaluation !is null && runtime.evaluation.store !is null) {
			if (item.symbolEntity != ecrs.registry.invalidEntity)
				cast(void) ecrs.context.removeEntity(*runtime.evaluation.store, item.symbolEntity);
			if (item.importEntity != ecrs.registry.invalidEntity)
				cast(void) ecrs.context.removeEntity(*runtime.evaluation.store, item.importEntity);
		}
	}
	foreach (ref ext; fp.dynarray.slice(runtime.externalImports)) {
		if (runtime.evaluation !is null && runtime.evaluation.store !is null && ext.importEntity != ecrs.registry.invalidEntity)
			cast(void) ecrs.context.removeEntity(*runtime.evaluation.store, ext.importEntity);
	}
	if (runtime.evaluation !is null && runtime.evaluation.store !is null) {
		if (runtime.slotLibraryEntity != ecrs.registry.invalidEntity)
			cast(void) ecrs.context.removeEntity(*runtime.evaluation.store, runtime.slotLibraryEntity);
		if (runtime.externalLibraryEntity != ecrs.registry.invalidEntity)
			cast(void) ecrs.context.removeEntity(*runtime.evaluation.store, runtime.externalLibraryEntity);
	}
	foreach (ref backing; fp.dynarray.slice(runtime.staticBackings))
		if (backing.data !is null) doir.core.std.memory.runtimeFree(backing.data);
	fp.dynarray.free(runtime.staticBackings);
	fp.dynarray.free(runtime.externalImports);
	fp.dynarray.free(runtime.slots);
	fp.dynarray.free(runtime.hooks);
	doir.core.emit.free(runtime.emitState);
	doir.core.emission.free(runtime.emission);
	freeSlab(runtime.slab);
	cast(void) fp.pointer.allocator(runtime, 0);
}

private size_t nativeAllocateSlot(void* raw) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null) return fp.pointer.notFound;
	immutable slot = fp.dynarray.size(runtime.slots);
	if (slot >= maxNativeSlots) return fp.pointer.notFound;
	if (!fp.dynarray.pushBack(runtime.slots, NativeSlot.init)) return fp.pointer.notFound;
	runtime.slotJumpTable[slot] = lazyThunkAddress(runtime.slab, slot);
	return slot;
}

private void* nativeCreateLazyStub(void* raw, size_t slot) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || slot >= maxNativeSlots) return null;
	return slotStubAddress(runtime.slab, slot);
}

private doir.core.emission.TargetRelocationOutcome applyNativePlaceRelocation(void* rawRuntime, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.emission.Relocation reloc, ulong targetAddr, ulong placeAddr, ubyte* sectionBytes, size_t sectionSize) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null) return doir.core.emission.TargetRelocationOutcome.unresolved;
	return doir.core.emit.applyTargetRelocation(runtime.emitState, evaluation, runtime.emission, runtime.targetRoot, reloc.site, reloc.section, reloc.offset, cast(ulong) reloc.kind, targetAddr, placeAddr, reloc.addend, sectionBytes, sectionSize);
}

private bool applyNativeImageRelocation(void* rawRuntime, size_t sectionHandle, ulong offset, ulong kind, ulong targetAddr, ulong placeAddr, long addend, ubyte* sectionData, size_t sectionSize) @trusted {
	auto runtime = cast(NativeJitRuntime*) rawRuntime;
	if (runtime is null || runtime.evaluation is null) return false;
	immutable savedBuiltinHook = runtime.evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = runtime.evaluation.builtinContext;
	runtime.evaluation.builtinHook = &backendBuildFold;
	runtime.evaluation.builtinContext = &runtime.emission;
	scope(exit) {
		runtime.evaluation.builtinHook = savedBuiltinHook;
		runtime.evaluation.builtinContext = savedBuiltinContext;
	}
	return doir.core.emit.applyTargetRelocation(runtime.emitState, *runtime.evaluation, runtime.emission, runtime.targetRoot, runtime.targetRoot, sectionHandle, offset, kind, targetAddr, placeAddr, addend, sectionData, sectionSize)
		== doir.core.emission.TargetRelocationOutcome.resolved;
}

private bool placeNativeSlot(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId symEntity, ref doir.core.emission.Contribution contribution, ref doir.core.emission.PlacedObject placed) @trusted {
	doir.core.emission.PlacedContribution[1] items = [doir.core.emission.PlacedContribution(symEntity, &contribution)];
	immutable savedBuiltinHook = evaluation.builtinHook;
	void* savedBuiltinContext;
	savedBuiltinContext = evaluation.builtinContext;
	immutable savedEnsureEvaluated = evaluation.demand.ensureEvaluated;
	evaluation.builtinHook = &backendBuildFold;
	evaluation.builtinContext = &runtime.emission;
	evaluation.demand.ensureEvaluated = null;
	scope(exit) {
		evaluation.builtinHook = savedBuiltinHook;
		evaluation.builtinContext = savedBuiltinContext;
		evaluation.demand.ensureEvaluated = savedEnsureEvaluated;
	}
	return doir.core.emission.placeSections(evaluation, runtime.emission, runtime.targetRoot, symEntity, items[], null, placed, null, &applyNativePlaceRelocation, &runtime);
}

private bool emitAndPlaceNativeSlot(ref NativeJitRuntime runtime, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId symEntity, ref const doir.core.lowering.LoweredFunction lowered, const(doir.core.regalloc.AllocationResult)* allocation, const(doir.core.regalloc.RegisterProfile)* profile, ref doir.core.emit.StandaloneHooks hooks, ref doir.core.emission.PlacedObject placed, ref uint codeSize) @trusted {
	doir.core.evaluation.WriteLog* savedWrites;
	savedWrites = evaluation.writes;
	immutable savedLogOwner = evaluation.logOwner;
	immutable savedRecordRead = evaluation.demand.recordRead;
	evaluation.writes = null;
	evaluation.logOwner = ecrs.registry.invalidEntity;
	evaluation.demand.recordRead = null;
	scope(exit) {
		evaluation.writes = savedWrites;
		evaluation.logOwner = savedLogOwner;
		evaluation.demand.recordRead = savedRecordRead;
	}
	doir.core.emission.Contribution contribution;
	scope(exit) doir.core.emission.free(contribution);
	version(DoirPhaseProfile) {
		__gshared size_t profSlots = 0;
		__gshared ulong profEmitNs = 0, profPlaceNs = 0, profLines = 0;
		immutable ts0 = bc.thread.monotonicNanoseconds();
	}
	immutable emitted = doir.core.emit.emitStandaloneFunction(runtime.emitState, evaluation, runtime.emission, runtime.targetRoot, lowered.source, symEntity, lowered, *allocation, *profile, contribution, &hooks);
	version(DoirPhaseProfile) immutable ts1 = bc.thread.monotonicNanoseconds();
	if (emitted != doir.core.lowering.Lowered.done) return false;
	codeSize = cast(uint) (fp.dynarray.size(contribution.sections) > 0 ? fp.dynarray.size(contribution.sections[0].bytes) : 0);
	immutable placedOk = placeNativeSlot(runtime, evaluation, symEntity, contribution, placed);
	version(DoirPhaseProfile) {
		immutable ts2 = bc.thread.monotonicNanoseconds();
		++profSlots;
		profEmitNs += (ts1 - ts0);
		profPlaceNs += (ts2 - ts1);
		if (const blk = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, lowered.root))
			profLines += fp.dynarray.size(blk.related);
		cast(void) fp.io.print(fp.io.Console.error, "[PROF] nativeSlot #", profSlots, " irLines=", profLines, " emitTot=", profEmitNs / 1_000_000, "ms placeTot=", profPlaceNs / 1_000_000, "ms\n");
	}
	return placedOk;
}

private bool isDirectUserCall(ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement) {
	foreach (ref item; fp.dynarray.slice(lowered.callees))
		if (item.callSite == statement) return true;
	return false;
}

private bool isNativeSupportedLowered(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered) {
	if (lowered.isRuntimeVariadic) return false;
	if (evaluation.targetPointerBits != 0 && evaluation.targetPointerBits != size_t.sizeof * 8)
		return false;
	auto store = evaluation.store;
	if (doir.core.regalloc.isFrameBackedValueType(evaluation, doir.core.regalloc.loweredReturnTypeOf(*store, lowered)))
		return false;
	foreach (parameter; doir.core.regalloc.loweredParametersOf(*store, lowered)) {
		if (const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter))
			if (doir.core.regalloc.isFrameBackedValueType(evaluation, declared.type)) return false;
	}
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, lowered.root);
	if (block is null) return false;
	foreach (statement; fp.dynarray.slice(block.related)) {
		const callComp = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, statement);
		if (callComp is null) continue;
		immutable callee = doir.core.types.through(*store, callComp.callee);
		char[256] pathBuf;
		const path = doir.core.folding.stdPath(evaluation, callee, pathBuf);
		if (fp.string.startsWith(path, "variadic.") && path != "variadic.available") return false;
		if (!doir.core.lowering.isIndirectCall(lowered, statement) && !isDirectUserCall(lowered, statement)) continue;
		if (const retDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, statement))
			if (doir.core.regalloc.isFrameBackedValueType(evaluation, retDecl.type)) return false;
		if (const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, statement)) {
			foreach (operand; fp.dynarray.slice(inputs.related))
				if (const opDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, operand))
					if (doir.core.regalloc.isFrameBackedValueType(evaluation, opDecl.type)) return false;
		}
	}
	return true;
}

private bool nativeCompileSlot(void* raw, size_t slot, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, const(doir.core.regalloc.AllocationResult)* allocation, const(doir.core.regalloc.RegisterProfile)* profile, ref doir.core.jit.JitCompiledSlot output) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || allocation is null || profile is null || slot >= fp.dynarray.size(runtime.slots))
		return false;
	if (!isNativeSupportedLowered(evaluation, lowered))
		return false;
	// Exclude JIT compilation time from the comptime execution deadline (`IL-Steps`).
	immutable compileStartNs = bc.thread.monotonicNanoseconds();
	scope(exit) {
		if (runtime.comptime.deadlineNs != 0)
			runtime.comptime.deadlineNs += bc.thread.monotonicNanoseconds() - compileStartNs;
	}
	if (!seedRuntimeEmission(*runtime, evaluation) || !prepareSlotEntities(*runtime, evaluation, slot))
		return false;

	// Ensure every direct callee has a reserved slot and detached import entity before emitting.
	foreach (ref callee; fp.dynarray.slice(lowered.callees)) {
		immutable calleeSlot = doir.core.jit.resolveCallSlot(runtime.host, callee.callSite);
		if (calleeSlot == fp.pointer.notFound || calleeSlot >= fp.dynarray.size(runtime.slots)
			|| !prepareSlotEntities(*runtime, evaluation, calleeSlot))
			return false;
	}

	recordSlotTypes(runtime.slots[slot], evaluation, lowered);
	immutable savedCompilingSlot = runtime.compilingSlot;
	runtime.compilingSlot = slot;
	scope(exit) runtime.compilingSlot = savedCompilingSlot;

	doir.core.emit.StandaloneHooks hooks;
	hooks.context = runtime;
	hooks.comptimeMode = runtime.comptime.comptimeMode;
	hooks.hasComptimeMemory = runtime.comptime.comptimeMemory !is null;
	hooks.pollDeadline = runtime.comptime.deadlineNs != 0 || runtime.comptime.timeoutNs != 0 || runtime.comptime.enableDeadlinePoll;
	hooks.checkedArith = true;
	hooks.resolveCallSymbol = &resolveNativeCallSymbol;
	hooks.resolveExternalSymbol = &resolveNativeExternalSymbol;
	hooks.isStatementHook = &isNativeStatementHook;
	hooks.registerStatementHook = &registerNativeStatementHook;
	hooks.registerOsCall = &registerNativeOsCall;
	hooks.registerAssert = &registerNativeAssert;
	hooks.registerComptimeConstant = &registerNativeComptimeConstant;

	doir.core.emission.PlacedObject placed;
	scope(exit) doir.core.emission.free(placed);
	immutable symEntity = runtime.slots[slot].symbolEntity;
	uint codeSize;
	codeSize = 0;
	immutable savedActiveTarget = evaluation.activeTarget;
	evaluation.activeTarget = 0;
	scope(exit) evaluation.activeTarget = savedActiveTarget;
	if (!emitAndPlaceNativeSlot(*runtime, evaluation, symEntity, lowered, allocation, profile, hooks, placed, codeSize))
		return false;

	doir.core.jit_loader.LoadedImage image;
	if (!doir.core.jit_loader.loadImage(placed, image, &resolveNativeImageSymbol, runtime, &applyNativeImageRelocation, runtime))
		return false;
	if (image.entryAddress is null) {
		doir.core.jit_loader.free(image);
		return false;
	}
	doir.core.jit_loader.free(runtime.slots[slot].image);
	runtime.slots[slot].image = image;
	runtime.slots[slot].compiled = true;
	runtime.slotJumpTable[slot] = image.entryAddress;

	output.entry = guardedEntryAddress(runtime.slab, slot);
	output.codeSize = codeSize;
	output.isNativeEntry = true;
	return true;
}

private void recordSlotTypes(ref NativeSlot slot, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered) {
	slot.paramCount = 0;
	foreach (parameter; fp.dynarray.slice(lowered.parameters)) {
		if (slot.paramCount >= slot.paramMeta.length) break;
		const declaration = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, parameter);
		slot.paramMeta[slot.paramCount++] = declaration is null ? TypeMeta(64, false, false) : typeMetaOf(evaluation, declaration.type);
	}
	slot.returnMeta = TypeMeta(64, false, false);
	const fnDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, lowered.source);
	if (fnDecl !is null) {
		immutable fnType = doir.core.types.demandThrough(evaluation, fnDecl.type);
		if (const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*evaluation.store, fnType))
			slot.returnMeta = typeMetaOf(evaluation, returned.type);
	}
}

private bool nativeCallSlot(void* raw, size_t slot, const(ulong)[] arguments, const(doir.core.regalloc.RegisterClass)[] argumentClasses, doir.core.regalloc.RegisterClass returnClass, ref ulong result) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) return false;
	if (!runtime.slots[slot].compiled && !doir.core.jit.compileLazySlot(runtime.host, slot))
		return false;
	void* entry = runtime.slots[slot].image.entryAddress;
	if (entry is null) return false;

	ulong[6] gprArgs = 0;
	ulong[16] xmmArgs = 0;
	ulong[doir.core.lowering.maxArguments] stackArgs = 0;
	size_t genIdx = 0, xmmIdx = 0, stackCount = 0;
	const refSlot = &runtime.slots[slot];
	foreach (i, value; arguments) {
		immutable meta = i < refSlot.paramCount ? refSlot.paramMeta[i] : TypeMeta(64, false, false, false);
		immutable isFlt = (i < argumentClasses.length && argumentClasses[i] == doir.core.regalloc.RegisterClass.floating)
			|| (meta.isFloat && meta.width >= 32);
		immutable norm = normalizeForX64(value, meta.width, meta.signed, meta.isFloat);
		if (isFlt) {
			if (xmmIdx < 8) {
				xmmArgs[xmmIdx * 2] = norm;
				++xmmIdx;
			} else if (stackCount < stackArgs.length) {
				stackArgs[stackCount++] = norm;
			}
		} else {
			if (genIdx < 6) gprArgs[genIdx++] = norm;
			else if (stackCount < stackArgs.length) stackArgs[stackCount++] = norm;
		}
	}

	runtime.trapCode = doir.core.jit.TrapCode.none;
	runtime.failureMessage = null;
	runtime.hookPending = false;
	runtime.failed = false;
	runtime.pollCounter = 1024;

	immutable savedDepth = runtime.comptime.comptimeMemory !is null ? runtime.comptime.comptimeMemory.currentFrame : 0;
	TrapFrame* savedTrapFrame;
	savedTrapFrame = runtime.activeTrapFrame;
	immutable savedDeadline = runtime.comptime.deadlineNs;
	if (savedTrapFrame is null && runtime.comptime.timeoutNs != 0)
		runtime.comptime.deadlineNs = bc.thread.monotonicNanoseconds() + runtime.comptime.timeoutNs;
	auto previousOs = doir.core.std.os.pushOsTable(runtime.comptime.osTable);
	TrapFrame frame;
	runtime.activeTrapFrame = &frame;
	scope(exit) {
		runtime.activeTrapFrame = savedTrapFrame;
		if (savedTrapFrame is null) runtime.comptime.deadlineNs = savedDeadline;
		doir.core.std.os.popOsTable(previousOs);
		if (runtime.comptime.comptimeMemory !is null) {
			while (runtime.comptime.comptimeMemory.currentFrame > savedDepth)
				doir.core.std.memory.exitFrame(*runtime.comptime.comptimeMemory);
		}
	}

	immutable returnMeta = refSlot.returnMeta;
	ulong[2] fltResult = 0;
	ubyte trapped;
	trapped = 0;
	immutable gprResult = runtime.slab.invoke(entry, gprArgs.ptr, xmmArgs.ptr, stackArgs.ptr, stackCount, &frame, fltResult.ptr, &trapped);
	if (trapped != 0 || runtime.failed || runtime.hookPending) return false;
	if (returnClass == doir.core.regalloc.RegisterClass.floating || (returnMeta.isFloat && returnMeta.width >= 32))
		result = fltResult[0];
	else
		result = maskBits(gprResult, returnMeta.width);
	return true;
}

private void* nativeAddressOfSlot(void* raw, size_t slot) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) return null;
	return guardedEntryAddress(runtime.slab, slot);
}

private const(char)[] nativeLastFailure(const(void)* raw) @trusted {
	const runtime = cast(const(NativeJitRuntime)*) raw;
	return runtime is null ? null : runtime.failureMessage;
}

private void nativeConfigureComptime(void* raw, ref doir.core.jit.JitComptimeConfig config) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null) return;
	runtime.comptime = config;
}

private doir.core.jit.TrapCode nativeLastTrapCode(const(void)* raw) @trusted {
	const runtime = cast(const(NativeJitRuntime)*) raw;
	return runtime is null ? doir.core.jit.TrapCode.none : runtime.trapCode;
}

private void nativeClearTrap(void* raw) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null) return;
	runtime.trapCode = doir.core.jit.TrapCode.none;
	runtime.failureMessage = null;
	runtime.hookPending = false;
	runtime.failed = false;
}

private void nativeResetSlot(void* raw, size_t slot) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || slot >= fp.dynarray.size(runtime.slots)) return;
	runtime.slots[slot].compiled = false;
	if (slot < maxNativeSlots)
		runtime.slotJumpTable[slot] = lazyThunkAddress(runtime.slab, slot);
}

private bool nativeStatementClobbers(void* raw, ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.lowering.LoweredFunction lowered, ecrs.registry.EntityId statement, ref ulong[doir.core.regalloc.maskWordCount] outMask) @trusted {
	auto runtime = cast(NativeJitRuntime*) raw;
	if (runtime is null || runtime.targetRoot == ecrs.registry.invalidEntity) return false;
	return doir.core.emit.resolveStatementEmitterClobbers(evaluation, lowered, runtime.targetRoot, statement, outMask);
}

private static immutable doir.core.jit.NativeEngine nativeX64Engine = doir.core.jit.NativeEngine(
	"x64",
	&nativeRegisterProfile,
	&nativeCreateRuntime,
	&nativeDestroyRuntime,
	&nativeAllocateSlot,
	&nativeCreateLazyStub,
	&nativeCompileSlot,
	&nativeCallSlot,
	&nativeAddressOfSlot,
	&nativeLastFailure,
	&nativeConfigureComptime,
	&nativeLastTrapCode,
	&nativeClearTrap,
	&nativeResetSlot,
	&nativeStatementClobbers,
);


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.comptime;
	static import doir.core.machine;

	private struct NativeTestWorld {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId program = ecrs.registry.invalidEntity;
		ecrs.registry.EntityId targetRoot = ecrs.registry.invalidEntity;
	}

	private void closeWorld(ref NativeTestWorld world) {
		doir.core.evaluation.free(world.evaluation);
		doir.core.positions.free(world.positions);
		doir.core.strings.free(world.strings);
		ecrs.context.free(world.store);
	}

	private void openWorld(ref NativeTestWorld world, const(char)[] source) {
		world.store = ecrs.context.create();
		world.evaluation = doir.core.evaluation.Evaluation(&world.store, &world.strings, &world.positions);
		world.evaluation.profile = doir.core.profile.Profile.full;
		const(char)[] baseDir = "";
		auto stdText = fp.io.readFile("std/standard.doir");
		if (stdText.isNull) {
			baseDir = "..";
			stdText = fp.io.readFile("../std/standard.doir");
		}
		assert(!stdText.isNull, "reads std/standard.doir");
		auto compPath = joinPreludePath(baseDir, "reference/compiler.doir");
		assert(!compPath.isNull, "builds compiler.doir path");
		scope(exit) fp.string.free(compPath);
		auto compText = fp.io.readFile(fp.string.slice(compPath));
		assert(!compText.isNull, "reads reference/compiler.doir");
		auto machText = fp.string.clone(doir.core.machine.source);
		assert(!machText.isNull, "clones machine");
		auto progText = fp.string.clone(source);
		assert(!progText.isNull, "clones program");

		immutable pRoot = doir.core.parse.parse(world.store, world.strings, world.positions, fp.string.slice(progText.get)).get.root;
		immutable sRoot = doir.core.parse.parse(world.store, world.strings, world.positions, fp.string.slice(stdText.get)).get.root;
		immutable mRoot = doir.core.parse.parse(world.store, world.strings, world.positions, fp.string.slice(machText.get)).get.root;
		immutable cRoot = doir.core.parse.parse(world.store, world.strings, world.positions, fp.string.slice(compText.get)).get.root;
		auto stdPath = joinPreludePath(baseDir, "std/standard.doir");
		assert(!stdPath.isNull, "builds standard.doir path");
		scope(exit) fp.string.free(stdPath);
		assert(doir.core.evaluation.addFile(world.evaluation, pRoot, "test.doir", progText.get), "adds prog");
		assert(doir.core.evaluation.addFile(world.evaluation, sRoot, fp.string.slice(stdPath), stdText.get), "adds std");
		assert(doir.core.evaluation.addFile(world.evaluation, mRoot, "machine", machText.get), "adds mach");
		assert(doir.core.evaluation.addFile(world.evaluation, cRoot, fp.string.slice(compPath), compText.get), "adds comp");
		assert(doir.core.evaluation.addLevel(world.evaluation, pRoot), "lvl prog");
		assert(doir.core.evaluation.addLevel(world.evaluation, sRoot), "lvl std");
		assert(doir.core.evaluation.addLevel(world.evaluation, mRoot), "lvl mach");
		assert(doir.core.evaluation.addLevel(world.evaluation, cRoot), "lvl comp");
		assert(doir.core.paste.pasteFiles(world.evaluation, sRoot), "pastes std");
		world.program = pRoot;
		world.evaluation.program = pRoot;
		foreach_reverse (lvl; fp.dynarray.slice(world.evaluation.levels)[1 .. $])
			assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(world.evaluation, lvl), "evaluates prelude");
		assert(ensureDefaultComptimeTarget(world.evaluation, baseDir, null, world.targetRoot), "loads cached x64_comptime_jit target");
	}
}

@system unittest { // Full-path DOIR-backend native JIT executes fib(20), lazy calls, floats, checked ComptimeMemory, N-Undefined, IL-Steps timeout, and assert identically to Mizu
	static if (supported) {
		NativeTestWorld world;
		openWorld(world,
			"u64_ptr : type = compiler.pointer(std.u64)\n"
			~ "fib : (n: std.u64) -> std.u64 = {\n"
			~ "\tone_c : std.u64 = 1\n\ttwo_c : std.u64 = 2\n"
			~ "\tone : std.u64 = std.comptime_to_runtime(one_c)\n\ttwo : std.u64 = std.comptime_to_runtime(two_c)\n"
			~ "\tbase : std.u1 = std.integer.is_less_equal(n, one)\n"
			~ "\tbase_b : block = {\n\t\t_ : _ = std.block_result(n)\n\t}\n"
			~ "\trec_b : block = {\n"
			~ "\t\tn1 : std.u64 = std.integer.subtract(n, one)\n\t\tn2 : std.u64 = std.integer.subtract(n, two)\n"
			~ "\t\tf1 : std.u64 = fib(n1)\n\t\tf2 : std.u64 = fib(n2)\n"
			~ "\t\tsum : std.u64 = std.integer.add(f1, f2)\n\t\t_ : _ = std.block_result(sum)\n\t}\n"
			~ "\tout : std.u64 = std.if(base, base_b, rec_b)\n\t_ : _ = std.return(out)\n}\n"
			~ "div_zero : (a: std.u64, b: std.u64) -> std.u64 = {\n"
			~ "\tq : std.u64 = std.integer.divide(a, b)\n\t_ : _ = std.return(q)\n}\n"
			~ "uaf : (sz: std.pointer_sized, al: std.pointer_sized) -> std.u8 = {\n"
			~ "\tp : std.null_terminated_string = std.os.heap.allocate(sz, al)\n\t_ : void = std.os.heap.free(p)\n"
			~ "\tv : std.u8 = std.pointers.load(p)\n\t_ : _ = std.return(v)\n}\n"
			~ "spin : () -> std.u64 = {\n"
			~ "\tc : block = {\n\t\tt : std.u1 = 1\n\t\t_ : _ = std.block_result(t)\n\t}\n"
			~ "\tb : block = {\n\t\t_ : _ = std.block_result(std.nothing)\n\t}\n"
			~ "\t_ : void = std.while(c, b)\n\tz : std.u64 = 0\n\t_ : _ = std.return(z)\n}\n"
			~ "n20 : std.u64 = 20\n"
			~ "fib20 : std.u64 = fib(n20)\n");
		scope(exit) closeWorld(world);

		NativeJitContext context = NativeJitContext(&world.evaluation, world.targetRoot);
		doir.core.comptime.ComptimeRunner runner;
		scope(exit) doir.core.comptime.free(runner);
		runner.nativeEngine = nativeEngine();
		runner.nativeContext = &context;
		runner.host = doir.core.comptime.ComptimeHost.jit;
		runner.timeout = 2.0;
		doir.core.comptime.installComptimeHook(world.evaluation, runner);

		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(world.evaluation, world.program), "evaluates fib20 natively");
		immutable fib20Decl = findNamedChild(world.evaluation, world.program, "fib20");
		assert(fib20Decl != ecrs.registry.invalidEntity, "finds fib20 declaration");
		const folded = doir.core.folding.valueOf(world.evaluation, fib20Decl);
		assert(!folded.isNull, "fib20 folded");
		assert(folded.get.bits == 6765, "native DOIR-backend JIT computed fib(20) == 6765");

		// Direct JIT trap tests: div0, use-after-free, and IL-Steps timeout.
		doir.core.std.memory.ComptimeMemory memory;
		scope(exit) doir.core.std.memory.free(memory);
		auto osContext = doir.core.std.os.ComptimeOsContext(&memory);
		auto osTable = doir.core.std.os.comptimeOsTable(&osContext);
		auto jit = doir.core.jit.create(world.evaluation);
		scope(exit) doir.core.jit.free(jit);
		assert(doir.core.jit.setNativeEngine(jit, nativeEngine(), &context), "attaches native engine");
		doir.core.jit.JitComptimeConfig config;
		config.comptimeMode = true;
		config.comptimeMemory = &memory;
		config.osTable = &osTable;
		config.deadlineNs = bc.thread.monotonicNanoseconds() + 50_000_000UL;
		doir.core.jit.setComptimeConfig(jit, config);

		ulong answer;
		answer = 0;
		ulong[2] divArgs = [10, 0];
		assert(!doir.core.jit.call(jit, "div_zero", divArgs[], answer), "div0 traps cleanly");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.undefinedOperation, "reports undefinedOperation");

		ulong[2] uafArgs = [16, 8];
		assert(!doir.core.jit.call(jit, "uaf", uafArgs[], answer), "use-after-free traps cleanly");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.memoryFault, "reports memoryFault");

		assert(!doir.core.jit.call(jit, "spin", null, answer), "infinite loop traps on deadline");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.timeout, "reports TrapCode.timeout");
	}
}

@system unittest { // Core JIT runtime mode: raw C callbacks, re-entrant generic callbacks, raw C pointers, and trap-safe addressOf
	static if (supported) {
		static struct NativeCbState {
			doir.core.jit.Jit* jit = null;
			ulong bias = 0;
			bool forceTrap = false;
		}
		static extern(C) ulong rawMulAdd(ulong left, ulong right, ulong extra) @nogc nothrow {
			return left * right + extra;
		}
		static extern(C) double rawScale(double value, long factor) @nogc nothrow {
			return value * cast(double) factor;
		}
		static extern(C) bool nativeHostBounce(
			void* raw,
			const(ulong)* argBits,
			const(doir.core.jit.ValueKind)* argKinds,
			size_t argCount,
			doir.core.jit.ValueKind returnKind,
			ulong* resultBits,
			doir.core.jit.TrapCode* outTrap,
			const(char)** outMsg,
			size_t* outMsgLen,
		) @nogc nothrow {
			auto state = cast(NativeCbState*) raw;
			if (state.forceTrap) {
				static immutable char[12] reason = "native fault";
				*outTrap = doir.core.jit.TrapCode.hookFailed;
				*outMsg = reason.ptr;
				*outMsgLen = reason.length;
				return false;
			}
			assert(argCount == 1, "host_bounce receives 1 arg");
			assert(argKinds[0] == doir.core.jit.ValueKind.u64, "host_bounce arg kind is u64");
			assert(returnKind == doir.core.jit.ValueKind.u64, "host_bounce return kind is u64");
			ulong[1] reArgs = [argBits[0]];
			ulong nested;
			nested = 0;
			assert(doir.core.jit.call(*state.jit, "double_it", reArgs[], nested), "re-entrant Core JIT call succeeds");
			*resultBits = nested + state.bias;
			return true;
		}

		NativeTestWorld world;
		openWorld(world,
			"u64_ptr : type = compiler.pointer(std.u64)\n"
			~ "host_mul_add : (a: std.u64, b: std.u64, c: std.u64) -> std.u64\n"
			~ "host_scale : (v: std.f64, k: std.i64) -> std.f64\n"
			~ "host_bounce : (x: std.u64) -> std.u64\n"
			~ "double_it : (x: std.u64) -> std.u64 = {\n\tret : std.u64 = std.integer.add(x, x)\n\t_ : _ = std.return(ret)\n}\n"
			~ "call_hosts : (a: std.u64, b: std.u64) -> std.u64 = {\n"
			~ "\tone : std.u64 = host_mul_add(a, b, a)\n"
			~ "\ttwo : std.u64 = host_bounce(one)\n"
			~ "\t_ : _ = std.return(two)\n}\n"
			~ "mix_float : (v: std.f64, k: std.i64) -> std.f64 = {\n"
			~ "\ts : std.f64 = host_scale(v, k)\n"
			~ "\t_ : _ = std.return(s)\n}\n"
			~ "bump_ptr : (p: u64_ptr, delta: std.u64) -> std.u64 = {\n"
			~ "\told : std.u64 = std.pointers.load(p)\n"
			~ "\tnext : std.u64 = std.integer.add(old, delta)\n"
			~ "\t_ : std.u64 = std.pointers.store(p, next)\n"
			~ "\t_ : _ = std.return(next)\n}\n"
			~ "bad_div : (a: std.u64, b: std.u64) -> std.u64 = {\n"
			~ "\tq : std.u64 = std.integer.divide(a, b)\n\t_ : _ = std.return(q)\n}\n");
		scope(exit) closeWorld(world);
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(world.evaluation, world.program), "evaluates Core JIT runtime test program");

		NativeJitContext context = NativeJitContext(&world.evaluation, world.targetRoot);
		auto jit = doir.core.jit.create(world.evaluation);
		scope(exit) doir.core.jit.free(jit);
		assert(doir.core.jit.setNativeEngine(jit, nativeEngine(), &context), "attaches Core JIT native engine");

		NativeCbState cbState = NativeCbState(&jit, 5, false);
		assert(doir.core.jit.registerNativeFunction(jit, "host_mul_add", cast(void*) &rawMulAdd), "registers raw C u64 callback");
		assert(doir.core.jit.registerNativeFunction(jit, "host_scale", cast(void*) &rawScale), "registers raw C float callback");
		assert(doir.core.jit.registerHostFunction(jit, "host_bounce", &nativeHostBounce, &cbState), "registers re-entrant generic callback");

		assert(doir.core.jit.compileNamed(jit, "call_hosts"), "compiles call_hosts natively");
		assert(doir.core.jit.compileNamed(jit, "mix_float"), "compiles mix_float natively");
		assert(doir.core.jit.compileNamed(jit, "bump_ptr"), "compiles bump_ptr natively");
		assert(doir.core.jit.compileNamed(jit, "bad_div"), "compiles bad_div natively");

		alias TwoU64Fn = extern(C) ulong function(ulong, ulong) @nogc nothrow;
		alias MixFloatFn = extern(C) double function(double, long) @nogc nothrow;
		alias BumpPtrFn = extern(C) ulong function(ulong*, ulong) @nogc nothrow;

		const rawCallHosts = doir.core.jit.addressOf(jit, "call_hosts");
		assert(rawCallHosts !is null, "Core JIT addressOf returns guarded native entry");
		auto directCallHosts = cast(TwoU64Fn) rawCallHosts;
		assert(directCallHosts(3, 4) == 35, "direct native C call with raw + re-entrant generic callbacks returns 35");

		const rawMix = doir.core.jit.addressOf(jit, "mix_float");
		assert(rawMix !is null, "Core JIT addressOf returns float native entry");
		auto directMix = cast(MixFloatFn) rawMix;
		assert(directMix(2.5, 6) == 15.0, "direct native float C call returns 15.0");

		ulong hostCell = 100;
		const rawBump = doir.core.jit.addressOf(jit, "bump_ptr");
		assert(rawBump !is null, "Core JIT addressOf returns pointer native entry");
		auto directBump = cast(BumpPtrFn) rawBump;
		assert(directBump(&hostCell, 23) == 123, "Core JIT runtime mode mutates raw host C pointer directly");
		assert(hostCell == 123, "host C variable updated in place");

		cbState.forceTrap = true;
		assert(directCallHosts(3, 4) == 0, "trapping generic callback through guarded addressOf returns 0 safely");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.hookFailed, "records TrapCode.hookFailed from guarded addressOf");
		assert(doir.core.jit.lastFailure(jit) == "native fault", "preserves trap message from guarded addressOf");
		cbState.forceTrap = false;

		const rawDiv = doir.core.jit.addressOf(jit, "bad_div");
		assert(rawDiv !is null, "Core JIT addressOf returns bad_div entry");
		auto directDiv = cast(TwoU64Fn) rawDiv;
		assert(directDiv(10, 0) == 0, "div-by-zero through guarded addressOf returns 0 safely");
		assert(doir.core.jit.lastTrapCode(jit) == doir.core.jit.TrapCode.undefinedOperation, "records TrapCode.undefinedOperation from guarded addressOf");
	}
}

@system unittest { // FP-Bind, FP-Call, and O(1) direct & indirect B-Tail in Native x86-64 JIT
	static if (supported) {
		NativeTestWorld world;
		openWorld(world,
			"affine : (k: std.u64, b: std.u64, x: std.u64) -> std.u64 = {\n"
			~ "\tp : std.u64 = std.integer.multiply(k, x)\n\ts : std.u64 = std.integer.add(p, b)\n\t_ : _ = std.return(s)\n}\n"
			~ "c3 : std.u64 = 3\nc7 : std.u64 = 7\n"
			~ "unary_t : type = (x: std.u64) -> std.u64\n"
			~ "unary_ptr : type = std.types.function_pointer(unary_t)\n"
			~ "affine_bound : _ = std.functions.bind_arguments(affine, c3, c7)\n"
			~ "even_sum : (n: std.u64, acc: std.u64) -> std.u64 = {\n"
			~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n"
			~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
			~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta1 : std.u64 = std.integer.add(acc, o)\n\t\t_ : _ = tail odd_sum(n1, a1)\n\t}\n"
			~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
			~ "odd_sum : (n: std.u64, acc: std.u64) -> std.u64 = {\n"
			~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc2 : std.u64 = 2\n"
			~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tt : std.u64 = std.comptime_to_runtime(c2)\n"
			~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
			~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta2 : std.u64 = std.integer.add(acc, t)\n\t\t_ : _ = tail even_sum(n1, a2)\n\t}\n"
			~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
			~ "hop_t : type = (n: std.u64, acc: std.u64, cur_raw: std.u64, next_raw: std.u64) -> std.u64\n"
			~ "hop_ptr : type = std.types.function_pointer(hop_t)\n"
			~ "hop_a : hop_t = {\n"
			~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc3v : std.u64 = 3\n"
			~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tthree : std.u64 = std.comptime_to_runtime(c3v)\n"
			~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
			~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta3 : std.u64 = std.integer.add(acc, three)\n"
			~ "\t\tcallee : hop_ptr = std.reinterpret_bits(next_raw)\n\t\t_ : _ = tail callee(n1, a3, next_raw, cur_raw)\n\t}\n"
			~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
			~ "hop_b : hop_t = {\n"
			~ "\tc0 : std.u64 = 0\n\tc1 : std.u64 = 1\n\tc5v : std.u64 = 5\n"
			~ "\tz : std.u64 = std.comptime_to_runtime(c0)\n\to : std.u64 = std.comptime_to_runtime(c1)\n\tfive : std.u64 = std.comptime_to_runtime(c5v)\n"
			~ "\tdone : std.u1 = std.integer.is_equal(n, z)\n\tret_b : block = { _ : _ = std.return(acc) ; }\n"
			~ "\tgo_b : block = {\n\t\tn1 : std.u64 = std.integer.subtract(n, o)\n\t\ta5 : std.u64 = std.integer.add(acc, five)\n"
			~ "\t\tcallee : hop_ptr = std.reinterpret_bits(next_raw)\n\t\t_ : _ = tail callee(n1, a5, next_raw, cur_raw)\n\t}\n"
			~ "\t_ : void = std.if(done, ret_b, go_b)\n\t_ : _ = std.return(acc)\n}\n"
			~ "probe_fp_tail : (x: std.u64, steps: std.u64) -> std.u64 = {\n"
			~ "\tc0 : std.u64 = 0\n\tz : std.u64 = std.comptime_to_runtime(c0)\n"
			~ "\tfp_ct : unary_ptr = std.functions.address(affine_bound)\n\tfp_rt : unary_ptr = std.comptime_to_runtime(fp_ct)\n"
			~ "\tb_val : std.u64 = fp_rt(x)\n"
			~ "\td_val : std.u64 = even_sum(steps, z)\n"
			~ "\tha_ct : hop_ptr = std.functions.address(hop_a)\n\thb_ct : hop_ptr = std.functions.address(hop_b)\n"
			~ "\tha_rt : hop_ptr = std.comptime_to_runtime(ha_ct)\n\thb_rt : hop_ptr = std.comptime_to_runtime(hb_ct)\n"
			~ "\tha_raw : std.u64 = std.reinterpret_bits(ha_rt)\n\thb_raw : std.u64 = std.reinterpret_bits(hb_rt)\n"
			~ "\ti_val : std.u64 = hop_a(steps, z, ha_raw, hb_raw)\n"
			~ "\ts1 : std.u64 = std.integer.add(b_val, d_val)\n\ttotal : std.u64 = std.integer.add(s1, i_val)\n\t_ : _ = std.return(total)\n}\n");
		scope(exit) closeWorld(world);
		assert(doir.core.evaluation.evaluateFile!((ref state, declaration) => doir.core.semantics.evaluate(state, declaration, null))(world.evaluation, world.program), "evaluates native FP/tail test program");

		NativeJitContext context = NativeJitContext(&world.evaluation, world.targetRoot);
		auto jit = doir.core.jit.create(world.evaluation);
		scope(exit) doir.core.jit.free(jit);
		assert(doir.core.jit.setNativeEngine(jit, nativeEngine(), &context), "attaches native engine for FP/tail test");

		ulong[2] callArgs = [10, 500_000];
		ulong answer;
		answer = 0;
		assert(doir.core.jit.call(jit, "probe_fp_tail", callArgs[], answer), "executes FP-Bind, FP-Call, and 500k direct+indirect tail calls in Native JIT");
		// 37 + (250000*1 + 250000*2 = 750000) + (250000*3 + 250000*5 = 2000000) = 2750037
		assert(answer == 2_750_037, "Native JIT FP-Bind + direct/indirect O(1) tail recursion matches expected total");
	}
}
