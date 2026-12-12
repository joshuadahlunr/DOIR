/// Native host implementation of `std.os` (`DOIR/std/standard.os.doir`) built exclusively over `libfp` and `bc-threads`, routed through an injectable `OsTable` so embedders can sandbox OS calls and comptime evaluation redirects `std.os.heap` to `ComptimeMemory` and traps `std.os.process.exit`.
///
/// Examples:
/// ---
/// auto table = hostOsTable();
/// Instant now;
/// assert(table.timeMonotonic(table.context, &now) == 0);
/// assert(now.nanoseconds < 1_000_000_000);
/// assert(table.memoryPageSize(table.context) > 0);
/// ---
module doir.core.std.os;

static import bc.condition;
static import bc.platform;
static import bc.spinlock;
static import bc.thread;
static import doir.core.std.memory;
static import fp.dynarray;
static import fp.io.console;
static import fp.io.descriptor;
static import fp.io.directory;
static import fp.io.file;
static import fp.os;
static import fp.pointer;

version(unittest) static import fp.string;
version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Layout-compatible mirror of `std.os.time.instant` (`seconds` and `nanoseconds` as `pointer_sized`).
struct Instant {
	size_t seconds = 0; /// Whole seconds since the clock's origin.
	size_t nanoseconds = 0; /// Sub-second nanoseconds (`< 1_000_000_000`).
}

/// Entry-point signature for `std.os.threads.start` (`(argument: byte_pointer) -> void`).
alias ThreadEntry = extern(C) void function(ubyte* argument) @nogc nothrow;

/// Trap hook invoked when comptime code calls `std.os.process.exit(status)` instead of terminating the host process.
alias ComptimeExitHook = extern(C) void function(void* trapContext, ubyte status) @nogc nothrow;

/// Injectable table of every `std.os` primitive (`files`, `directories`, `process`, `memory`, `time`, `threads`, `heap`).
struct OsTable {
	void* context = null; /// User or comptime context passed as the first argument to every entry.

	extern(C) ptrdiff_t function(void*) @nogc nothrow filesStandardInput = null; /// `std.os.files.standard_input`.
	extern(C) ptrdiff_t function(void*) @nogc nothrow filesStandardOutput = null; /// `std.os.files.standard_output`.
	extern(C) ptrdiff_t function(void*) @nogc nothrow filesStandardError = null; /// `std.os.files.standard_error`.
	extern(C) ptrdiff_t function(void*, const(char)*, size_t, size_t) @nogc nothrow filesOpen = null; /// `std.os.files.open`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t) @nogc nothrow filesClose = null; /// `std.os.files.close`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t, ubyte*, size_t) @nogc nothrow filesRead = null; /// `std.os.files.read`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t, const(ubyte)*, size_t) @nogc nothrow filesWrite = null; /// `std.os.files.write`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t, ptrdiff_t, size_t) @nogc nothrow filesSeek = null; /// `std.os.files.seek`.
	extern(C) ptrdiff_t function(void*, const(char)*) @nogc nothrow filesRemove = null; /// `std.os.files.remove`.
	extern(C) ptrdiff_t function(void*, const(char)*, const(char)*) @nogc nothrow filesRename = null; /// `std.os.files.rename`.

	extern(C) ptrdiff_t function(void*, const(char)*, size_t) @nogc nothrow directoriesCreate = null; /// `std.os.directories.create`.
	extern(C) ptrdiff_t function(void*, const(char)*) @nogc nothrow directoriesRemove = null; /// `std.os.directories.remove`.
	extern(C) ptrdiff_t function(void*, const(char)*) @nogc nothrow directoriesOpen = null; /// `std.os.directories.open`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t, ubyte*, size_t) @nogc nothrow directoriesNext = null; /// `std.os.directories.next`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t) @nogc nothrow directoriesClose = null; /// `std.os.directories.close`.
	extern(C) ptrdiff_t function(void*, ubyte*, size_t) @nogc nothrow directoriesCurrent = null; /// `std.os.directories.current`.
	extern(C) ptrdiff_t function(void*, const(char)*) @nogc nothrow directoriesChange = null; /// `std.os.directories.change`.

	extern(C) void function(void*, ubyte) @nogc nothrow processExit = null; /// `std.os.process.exit`.
	extern(C) size_t function(void*) @nogc nothrow processArgumentCount = null; /// `std.os.process.argument_count`.
	extern(C) ptrdiff_t function(void*, size_t, ubyte*, size_t) @nogc nothrow processArgument = null; /// `std.os.process.argument`.
	extern(C) ptrdiff_t function(void*, const(char)*, ubyte*, size_t) @nogc nothrow processEnvironment = null; /// `std.os.process.environment`.

	extern(C) size_t function(void*) @nogc nothrow memoryPageSize = null; /// `std.os.memory.page_size`.
	extern(C) ubyte* function(void*, size_t, size_t) @nogc nothrow memoryMap = null; /// `std.os.memory.map`.
	extern(C) ptrdiff_t function(void*, ubyte*, size_t) @nogc nothrow memoryUnmap = null; /// `std.os.memory.unmap`.
	extern(C) ptrdiff_t function(void*, ubyte*, size_t, size_t) @nogc nothrow memoryProtect = null; /// `std.os.memory.protect`.

	extern(C) ptrdiff_t function(void*, Instant*) @nogc nothrow timeMonotonic = null; /// `std.os.time.monotonic`.
	extern(C) ptrdiff_t function(void*, Instant*) @nogc nothrow timeWallClock = null; /// `std.os.time.wall_clock`.
	extern(C) ptrdiff_t function(void*, size_t, size_t) @nogc nothrow timeSleep = null; /// `std.os.time.sleep`.

	extern(C) ptrdiff_t function(void*, ubyte*, ubyte*) @nogc nothrow threadsStart = null; /// `std.os.threads.start`.
	extern(C) ptrdiff_t function(void*, ptrdiff_t) @nogc nothrow threadsJoin = null; /// `std.os.threads.join`.
	extern(C) ptrdiff_t function(void*) @nogc nothrow threadsYield = null; /// `std.os.threads.yield`.
	extern(C) ubyte* function(void*) @nogc nothrow threadsCreateLock = null; /// `std.os.threads.create_lock`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsFreeLock = null; /// `std.os.threads.free_lock`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsAcquire = null; /// `std.os.threads.acquire`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsRelease = null; /// `std.os.threads.release`.
	extern(C) ubyte* function(void*) @nogc nothrow threadsCreateCondition = null; /// `std.os.threads.create_condition`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsFreeCondition = null; /// `std.os.threads.free_condition`.
	extern(C) void function(void*, ubyte*, ubyte*) @nogc nothrow threadsWait = null; /// `std.os.threads.wait`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsWakeOne = null; /// `std.os.threads.wake_one`.
	extern(C) void function(void*, ubyte*) @nogc nothrow threadsWakeAll = null; /// `std.os.threads.wake_all`.

	extern(C) ubyte* function(void*, size_t, size_t) @nogc nothrow heapAllocate = null; /// `std.os.heap.allocate`.
	extern(C) ubyte* function(void*, ubyte*, size_t, size_t) @nogc nothrow heapReallocate = null; /// `std.os.heap.reallocate`.
	extern(C) void function(void*, ubyte*) @nogc nothrow heapFree = null; /// `std.os.heap.free`.
}

/// Context backing a comptime `OsTable`: routes `std.os.heap` to `memory` and traps `std.os.process.exit` instead of exiting the compiler.
struct ComptimeOsContext {
	doir.core.std.memory.ComptimeMemory* memory = null; /// Active comptime memory tracker.
	ComptimeExitHook onExit = null; /// Optional backend trap unwind callback invoked by `std.os.process.exit`.
	void* trapContext = null; /// Opaque backend state passed to `onExit`.
	bool exitCalled = false; /// True if `std.os.process.exit` was called during this comptime evaluation.
	ubyte exitStatus = 0; /// Status byte passed to `std.os.process.exit`.
}


// --- table constructors and thread-local activation --------------------------

/// Returns the default `OsTable` backed by the live host operating system via `libfp` and `bc-threads`.
///
/// Returns: Populated host `OsTable`.
///
/// Examples:
/// ---
/// const table = hostOsTable();
/// assert(table.filesOpen !is null);
/// assert(table.heapAllocate !is null);
/// ---
OsTable hostOsTable() {
	OsTable table;
	table.filesStandardInput = &hostFilesStandardInput;
	table.filesStandardOutput = &hostFilesStandardOutput;
	table.filesStandardError = &hostFilesStandardError;
	table.filesOpen = &hostFilesOpen;
	table.filesClose = &hostFilesClose;
	table.filesRead = &hostFilesRead;
	table.filesWrite = &hostFilesWrite;
	table.filesSeek = &hostFilesSeek;
	table.filesRemove = &hostFilesRemove;
	table.filesRename = &hostFilesRename;
	table.directoriesCreate = &hostDirectoriesCreate;
	table.directoriesRemove = &hostDirectoriesRemove;
	table.directoriesOpen = &hostDirectoriesOpen;
	table.directoriesNext = &hostDirectoriesNext;
	table.directoriesClose = &hostDirectoriesClose;
	table.directoriesCurrent = &hostDirectoriesCurrent;
	table.directoriesChange = &hostDirectoriesChange;
	table.processExit = &hostProcessExit;
	table.processArgumentCount = &hostProcessArgumentCount;
	table.processArgument = &hostProcessArgument;
	table.processEnvironment = &hostProcessEnvironment;
	table.memoryPageSize = &hostMemoryPageSize;
	table.memoryMap = &hostMemoryMap;
	table.memoryUnmap = &hostMemoryUnmap;
	table.memoryProtect = &hostMemoryProtect;
	table.timeMonotonic = &hostTimeMonotonic;
	table.timeWallClock = &hostTimeWallClock;
	table.timeSleep = &hostTimeSleep;
	table.threadsStart = &hostThreadsStart;
	table.threadsJoin = &hostThreadsJoin;
	table.threadsYield = &hostThreadsYield;
	table.threadsCreateLock = &hostThreadsCreateLock;
	table.threadsFreeLock = &hostThreadsFreeLock;
	table.threadsAcquire = &hostThreadsAcquire;
	table.threadsRelease = &hostThreadsRelease;
	table.threadsCreateCondition = &hostThreadsCreateCondition;
	table.threadsFreeCondition = &hostThreadsFreeCondition;
	table.threadsWait = &hostThreadsWait;
	table.threadsWakeOne = &hostThreadsWakeOne;
	table.threadsWakeAll = &hostThreadsWakeAll;
	table.heapAllocate = &hostHeapAllocate;
	table.heapReallocate = &hostHeapReallocate;
	table.heapFree = &hostHeapFree;
	return table;
}

/// Returns an `OsTable` for comptime execution (`OS-Comptime`): live host OS calls, budgeted `ComptimeMemory` heap, and trapped `process.exit`.
///
/// Params:
///   context = Borrowed `ComptimeOsContext` that must outlive calls through the returned table.
///
/// Returns: Comptime `OsTable`.
///
/// Examples:
/// ---
/// doir.core.std.memory.ComptimeMemory memory;
/// scope(exit) doir.core.std.memory.free(memory);
/// ComptimeOsContext state = ComptimeOsContext(&memory);
/// auto table = comptimeOsTable(&state);
/// ubyte* block = table.heapAllocate(table.context, 16, 8);
/// assert(block !is null);
/// assert(memory.liveBytes == 16);
/// table.heapFree(table.context, block);
/// assert(memory.liveBytes == 0);
/// ---
OsTable comptimeOsTable(ComptimeOsContext* context) {
	OsTable table = hostOsTable();
	table.context = context;
	table.processExit = &comptimeProcessExit;
	table.heapAllocate = &comptimeHeapAllocate;
	table.heapReallocate = &comptimeHeapReallocate;
	table.heapFree = &comptimeHeapFree;
	return table;
}

/// Bitmask controlling which `std.os.*` areas are enabled in a `sandboxedOsTable` (`OS-Unsupported`, `roadmap.md` Phase 13).
enum OsPolicy : uint {
	denyAll = 0u, /// Deny every `std.os.*` call.
	allowHeap = 1u << 0, /// Permit `std.os.heap.*`.
	allowTime = 1u << 1, /// Permit `std.os.time.*`.
	allowFiles = 1u << 2, /// Permit `std.os.files.*`.
	allowDirs = 1u << 3, /// Permit `std.os.directories.*`.
	allowProcess = 1u << 4, /// Permit `std.os.process.*`.
	allowMemory = 1u << 5, /// Permit `std.os.memory.*`.
	allowThreads = 1u << 6, /// Permit `std.os.threads.*`.
	sandboxed = allowHeap | allowTime, /// Default embedder sandbox: pure heap and clocks only.
	live = 0x7Fu, /// Permit every `std.os.*` family on the live host OS.
}

/// Returns an `OsTable` filtered by `policyBits` (`OsPolicy`), routing every denied family to stubs that fail with `std.os.errors.unsupported` (`OS-Unsupported`).
///
/// Params:
///   policyBits = Bitmask of `OsPolicy` flags (defaults to `OsPolicy.sandboxed`).
///
/// Returns: Policy-filtered `OsTable`.
///
/// Examples:
/// ---
/// auto table = sandboxedOsTable(OsPolicy.sandboxed);
/// Instant now;
/// assert(table.timeMonotonic(table.context, &now) == 0);
/// assert(table.filesStandardOutput(table.context) < 0);
/// ---
OsTable sandboxedOsTable(uint policyBits = OsPolicy.sandboxed) {
	OsTable table = hostOsTable();
	if ((policyBits & OsPolicy.allowFiles) == 0) applyDeniedFiles(table);
	if ((policyBits & OsPolicy.allowDirs) == 0) applyDeniedDirs(table);
	if ((policyBits & OsPolicy.allowProcess) == 0) applyDeniedProcess(table);
	if ((policyBits & OsPolicy.allowMemory) == 0) applyDeniedMemory(table);
	if ((policyBits & OsPolicy.allowTime) == 0) applyDeniedTime(table);
	if ((policyBits & OsPolicy.allowThreads) == 0) applyDeniedThreads(table);
	if ((policyBits & OsPolicy.allowHeap) == 0) applyDeniedHeap(table);
	return table;
}

/// Installs `table` as this thread's active `OsTable` for direct C-ABI `std.os.*` symbol calls and returns the previous active pointer (restore with `popOsTable`).
///
/// Params:
///   table = Replacement `OsTable` pointer, or null to revert to the default host table.
///
/// Returns: Previously installed `OsTable` pointer (may be null).
///
/// Examples:
/// ---
/// auto table = hostOsTable();
/// auto previous = pushOsTable(&table);
/// assert(activeOsTable() is &table);
/// popOsTable(previous);
/// ---
OsTable* pushOsTable(OsTable* table) {
	auto previous = currentThreadOsTable;
	currentThreadOsTable = table;
	return previous;
}

/// Restores the thread's active `OsTable` pointer returned by `pushOsTable`.
///
/// Params:
///   previous = Pointer returned by `pushOsTable`.
///
/// Examples:
/// ---
/// popOsTable(pushOsTable(null));
/// ---
void popOsTable(OsTable* previous) {
	currentThreadOsTable = previous;
}

/// Returns this thread's active `OsTable`, defaulting to the live host `OsTable` if none was pushed.
///
/// Returns: Non-null pointer to the active `OsTable`.
///
/// Examples:
/// ---
/// assert(activeOsTable() !is null);
/// ---
OsTable* activeOsTable() @trusted {
	if (currentThreadOsTable !is null) return currentThreadOsTable;
	if (!defaultHostTableReady) {
		defaultHostTable = hostOsTable();
		defaultHostTableReady = true;
	}
	return &defaultHostTable;
}


// --- symbol lookup and portable invocation -----------------------------------

/// Resolves a `std.os.*` symbol name to its directly `extern(C)`-callable trampoline (for `x64` JIT native calls), or null if `symbolName` is not a `std.os` symbol.
///
/// Params:
///   symbolName = Fully qualified `std.os.*` symbol name (e.g. `"std.os.files.open"`).
///
/// Returns: Function pointer matching the C ABI of `symbolName`, or null if unknown.
///
/// Examples:
/// ---
/// assert(resolveOsSymbol("std.os.files.open") !is null);
/// assert(resolveOsSymbol("std.os.heap.allocate") !is null);
/// assert(resolveOsSymbol("std.not_os") is null);
/// ---
void* resolveOsSymbol(const(char)[] symbolName) @trusted {
	if (void* found = resolveFilesSymbol(symbolName)) return found;
	if (void* found = resolveDirectoriesSymbol(symbolName)) return found;
	if (void* found = resolveProcessMemoryTimeSymbol(symbolName)) return found;
	return resolveThreadsHeapSymbol(symbolName);
}

/// Invokes a `std.os.*` symbol portably by name over `table` using 64-bit bit-pattern `arguments` (used by `mizu` VM on every platform including WASI without libffi).
///
/// Params:
///   table = `OsTable` to dispatch through, or null to use `activeOsTable`.
///   symbolName = Fully qualified `std.os.*` symbol name.
///   arguments = Argument 64-bit bit patterns in parameter order.
///   result = Receives the 64-bit return bit pattern (`0` for void functions).
///
/// Returns: True if `symbolName` was recognized and dispatched, false otherwise.
///
/// Examples:
/// ---
/// ulong page = 0;
/// assert(callOsSymbol(null, "std.os.memory.page_size", null, page));
/// assert(page > 0);
/// assert(!callOsSymbol(null, "std.unknown", null, page));
/// ---
bool callOsSymbol(OsTable* table, const(char)[] symbolName, const(ulong)[] arguments, ref ulong result) @trusted {
	result = 0;
	auto active = table !is null ? table : activeOsTable();
	if (callFilesSymbol(active, symbolName, arguments, result)) return true;
	if (callDirectoriesSymbol(active, symbolName, arguments, result)) return true;
	if (callProcessMemoryTimeSymbol(active, symbolName, arguments, result)) return true;
	return callThreadsHeapSymbol(active, symbolName, arguments, result);
}


private void applyDeniedFiles(ref OsTable table) {
	table.filesStandardInput = &denyRet0;
	table.filesStandardOutput = &denyRet0;
	table.filesStandardError = &denyRet0;
	table.filesOpen = &denyFilesOpen;
	table.filesClose = &denyRet1;
	table.filesRead = &denyFilesRead;
	table.filesWrite = &denyFilesWrite;
	table.filesSeek = &denyFilesSeek;
	table.filesRemove = &denyStr1;
	table.filesRename = &denyStr2;
}

private void applyDeniedDirs(ref OsTable table) {
	table.directoriesCreate = &denyDirCreate;
	table.directoriesRemove = &denyStr1;
	table.directoriesOpen = &denyStr1;
	table.directoriesNext = &denyFilesRead;
	table.directoriesClose = &denyRet1;
	table.directoriesCurrent = &denyBuf2;
	table.directoriesChange = &denyStr1;
}

private void applyDeniedProcess(ref OsTable table) {
	table.processExit = &denyProcessExit;
	table.processArgumentCount = &denyZero;
	table.processArgument = &denyProcessArg;
	table.processEnvironment = &denyProcessEnv;
}

private void applyDeniedMemory(ref OsTable table) {
	table.memoryPageSize = &denyZero;
	table.memoryMap = &denyPtr2;
	table.memoryUnmap = &denyUnmap;
	table.memoryProtect = &denyProtect;
}

private void applyDeniedTime(ref OsTable table) {
	table.timeMonotonic = &denyInstant;
	table.timeWallClock = &denyInstant;
	table.timeSleep = &denySleep;
}

private void applyDeniedThreads(ref OsTable table) {
	table.threadsStart = &denyThreadsStart;
	table.threadsJoin = &denyRet1;
	table.threadsYield = &denyRet0;
	table.threadsCreateLock = &denyPtr0;
	table.threadsFreeLock = &denyVoidPtr1;
	table.threadsAcquire = &denyVoidPtr1;
	table.threadsRelease = &denyVoidPtr1;
	table.threadsCreateCondition = &denyPtr0;
	table.threadsFreeCondition = &denyVoidPtr1;
	table.threadsWait = &denyVoidPtr2;
	table.threadsWakeOne = &denyVoidPtr1;
	table.threadsWakeAll = &denyVoidPtr1;
}

private void applyDeniedHeap(ref OsTable table) {
	table.heapAllocate = &denyPtr2;
	table.heapReallocate = &denyHeapRealloc;
	table.heapFree = &denyVoidPtr1;
}

// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyRet0(void*) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyRet1(void*, ptrdiff_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyStr1(void*, const(char)*) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyStr2(void*, const(char)*, const(char)*) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyFilesOpen(void*, const(char)*, size_t, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyFilesRead(void*, ptrdiff_t, ubyte*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyFilesWrite(void*, ptrdiff_t, const(ubyte)*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyFilesSeek(void*, ptrdiff_t, ptrdiff_t, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyDirCreate(void*, const(char)*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyBuf2(void*, ubyte*, size_t) { return fail(fp.os.OsError.unsupported); }
private extern(C) void denyProcessExit(void*, ubyte) {}
// wrapper: OsTable sandboxed denial stub
private extern(C) size_t denyZero(void*) { return 0; }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyProcessArg(void*, size_t, ubyte*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyProcessEnv(void*, const(char)*, ubyte*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ubyte* denyPtr0(void*) { return null; }
// wrapper: OsTable sandboxed denial stub
private extern(C) ubyte* denyPtr2(void*, size_t, size_t) { return null; }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyUnmap(void*, ubyte*, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyProtect(void*, ubyte*, size_t, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyInstant(void*, Instant*) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denySleep(void*, size_t, size_t) { return fail(fp.os.OsError.unsupported); }
// wrapper: OsTable sandboxed denial stub
private extern(C) ptrdiff_t denyThreadsStart(void*, ubyte*, ubyte*) { return fail(fp.os.OsError.unsupported); }
private extern(C) void denyVoidPtr1(void*, ubyte*) {}
private extern(C) void denyVoidPtr2(void*, ubyte*, ubyte*) {}
// wrapper: OsTable sandboxed denial stub
private extern(C) ubyte* denyHeapRealloc(void*, ubyte*, size_t, size_t) { return null; }

// --- thread-local state and handle tables ------------------------------------

private OsTable* currentThreadOsTable = null;
private __gshared OsTable defaultHostTable;
private __gshared bool defaultHostTableReady = false;

private struct DirectorySlot {
	fp.io.directory.Directory handle;
	bool active = false;
}

private __gshared bc.spinlock.SpinLock directoryLock;
private __gshared fp.dynarray.DynamicArray!DirectorySlot directorySlots;

private static if (bc.platform.threadingSupported) {
	private struct ThreadSlot {
		bc.thread.Thread handle;
		bool active = false;
	}

	private __gshared bc.spinlock.SpinLock threadLock;
	private __gshared fp.dynarray.DynamicArray!ThreadSlot threadSlots;

	// wrapper: bridges D closure trampoline in bc.thread.create to extern(C) ThreadEntry
	private void runThreadEntry(ThreadEntry entry, ubyte* argument) @trusted {
		entry(argument);
	}
}

private const(char)[] cStringSlice(const(char)* text) @trusted {
	if (text is null) return null;
	size_t length = 0;
	while (text[length] != '\0') ++length;
	return text[0 .. length];
}

private ptrdiff_t fail(fp.os.OsError code) {
	return -cast(ptrdiff_t) code;
}


// --- default host implementations --------------------------------------------

private extern(C) ptrdiff_t hostFilesStandardInput(void*) {
	immutable raw = fp.io.console.Console.input.raw;
	return raw >= 0 ? cast(ptrdiff_t) raw : fail(fp.os.OsError.unsupported);
}

private extern(C) ptrdiff_t hostFilesStandardOutput(void*) {
	immutable raw = fp.io.console.Console.output.raw;
	return raw >= 0 ? cast(ptrdiff_t) raw : fail(fp.os.OsError.unsupported);
}

private extern(C) ptrdiff_t hostFilesStandardError(void*) {
	immutable raw = fp.io.console.Console.error.raw;
	return raw >= 0 ? cast(ptrdiff_t) raw : fail(fp.os.OsError.unsupported);
}

private extern(C) ptrdiff_t hostFilesOpen(void*, const(char)* path, size_t flags, size_t permissions) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	immutable opened = fp.io.descriptor.openWithFlags(cStringSlice(path), cast(uint) flags, cast(uint) permissions);
	if (opened.error != fp.os.OsError.none) return fail(opened.error);
	return cast(ptrdiff_t) opened.descriptor.raw;
}

private extern(C) ptrdiff_t hostFilesClose(void*, ptrdiff_t handle) {
	if (handle < 0 || handle > int.max) return fail(fp.os.OsError.invalidArgument);
	return fp.io.descriptor.close(fp.io.descriptor.Descriptor(cast(int) handle)) ? 0 : fail(fp.os.lastErrno());
}

private extern(C) ptrdiff_t hostFilesRead(void*, ptrdiff_t handle, ubyte* buffer, size_t byteCount) @trusted {
	if (handle < 0 || handle > int.max) return fail(fp.os.OsError.invalidArgument);
	if (byteCount > 0 && buffer is null) return fail(fp.os.OsError.invalidArgument);
	char[] slice = byteCount == 0 ? null : (cast(char*) buffer)[0 .. byteCount];
	immutable got = fp.io.descriptor.readSome(fp.io.descriptor.Descriptor(cast(int) handle), slice);
	return got < 0 ? fail(fp.os.lastErrno()) : got;
}

private extern(C) ptrdiff_t hostFilesWrite(void*, ptrdiff_t handle, const(ubyte)* buffer, size_t byteCount) @trusted {
	if (handle < 0 || handle > int.max) return fail(fp.os.OsError.invalidArgument);
	if (byteCount > 0 && buffer is null) return fail(fp.os.OsError.invalidArgument);
	const(char)[] slice = byteCount == 0 ? null : (cast(const(char)*) buffer)[0 .. byteCount];
	immutable wrote = fp.io.descriptor.writeSome(fp.io.descriptor.Descriptor(cast(int) handle), slice);
	return wrote < 0 ? fail(fp.os.lastErrno()) : wrote;
}

private extern(C) ptrdiff_t hostFilesSeek(void*, ptrdiff_t handle, ptrdiff_t offset, size_t origin) {
	if (handle < 0 || handle > int.max || origin > fp.io.descriptor.SeekOrigin.end) return fail(fp.os.OsError.invalidArgument);
	immutable moved = fp.io.descriptor.seek(fp.io.descriptor.Descriptor(cast(int) handle), cast(long) offset, cast(fp.io.descriptor.SeekOrigin) origin);
	if (moved < 0) return fail(fp.os.lastErrno());
	return cast(ptrdiff_t) moved;
}

private extern(C) ptrdiff_t hostFilesRemove(void*, const(char)* path) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	return fp.io.file.removeFile(cStringSlice(path)) ? 0 : fail(fp.os.lastErrno());
}

private extern(C) ptrdiff_t hostFilesRename(void*, const(char)* from, const(char)* to) @trusted {
	if (from is null || to is null) return fail(fp.os.OsError.invalidArgument);
	immutable error = fp.io.file.renameFile(cStringSlice(from), cStringSlice(to));
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostDirectoriesCreate(void*, const(char)* path, size_t permissions) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	immutable error = fp.io.directory.createDirectory(cStringSlice(path), cast(uint) permissions);
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostDirectoriesRemove(void*, const(char)* path) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	immutable error = fp.io.directory.removeDirectory(cStringSlice(path));
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostDirectoriesOpen(void*, const(char)* path) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	auto opened = fp.io.directory.openDirectory(cStringSlice(path));
	if (opened.error != fp.os.OsError.none) return fail(opened.error);
	bc.spinlock.lockForWriting(directoryLock);
	scope(exit) bc.spinlock.unlockForWriting(directoryLock);
	foreach (i, ref slot; fp.dynarray.slice(directorySlots)) {
		if (!slot.active) {
			slot = DirectorySlot(opened.directory, true);
			return cast(ptrdiff_t) (i + 1);
		}
	}
	if (!fp.dynarray.pushBack(directorySlots, DirectorySlot(opened.directory, true))) {
		cast(void) fp.io.directory.closeDirectory(opened.directory);
		return fail(fp.os.OsError.outOfMemory);
	}
	return cast(ptrdiff_t) fp.dynarray.size(directorySlots);
}

private extern(C) ptrdiff_t hostDirectoriesNext(void*, ptrdiff_t handle, ubyte* buffer, size_t capacity) @trusted {
	if (handle <= 0 || (capacity > 0 && buffer is null)) return fail(fp.os.OsError.invalidArgument);
	bc.spinlock.lockForWriting(directoryLock);
	scope(exit) bc.spinlock.unlockForWriting(directoryLock);
	immutable index = cast(size_t) (handle - 1);
	if (index >= fp.dynarray.size(directorySlots) || !directorySlots[index].active) return fail(fp.os.OsError.invalidArgument);
	char[] slice = capacity == 0 ? null : (cast(char*) buffer)[0 .. capacity];
	return fp.io.directory.nextEntry(directorySlots[index].handle, slice);
}

private extern(C) ptrdiff_t hostDirectoriesClose(void*, ptrdiff_t handle) @trusted {
	if (handle <= 0) return fail(fp.os.OsError.invalidArgument);
	fp.io.directory.Directory target;
	{
		bc.spinlock.lockForWriting(directoryLock);
		scope(exit) bc.spinlock.unlockForWriting(directoryLock);
		immutable index = cast(size_t) (handle - 1);
		if (index >= fp.dynarray.size(directorySlots) || !directorySlots[index].active) return fail(fp.os.OsError.invalidArgument);
		target = directorySlots[index].handle;
		directorySlots[index] = DirectorySlot.init;
	}
	immutable error = fp.io.directory.closeDirectory(target);
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostDirectoriesCurrent(void*, ubyte* buffer, size_t capacity) @trusted {
	if (capacity > 0 && buffer is null) return fail(fp.os.OsError.invalidArgument);
	char[] slice = capacity == 0 ? null : (cast(char*) buffer)[0 .. capacity];
	return fp.io.directory.currentDirectory(slice);
}

private extern(C) ptrdiff_t hostDirectoriesChange(void*, const(char)* path) @trusted {
	if (path is null) return fail(fp.os.OsError.invalidArgument);
	immutable error = fp.io.directory.changeDirectory(cStringSlice(path));
	return error == fp.os.OsError.none ? 0 : fail(error);
}

// wrapper: OsTable C-ABI entry for std.os.process.exit
private extern(C) void hostProcessExit(void*, ubyte status) {
	fp.os.exitProcess(status);
}

// wrapper: OsTable C-ABI entry for std.os.process.argument_count
private extern(C) size_t hostProcessArgumentCount(void*) {
	return fp.os.argumentCount();
}

private extern(C) ptrdiff_t hostProcessArgument(void*, size_t index, ubyte* buffer, size_t capacity) @trusted {
	if (capacity > 0 && buffer is null) return fail(fp.os.OsError.invalidArgument);
	char[] slice = capacity == 0 ? null : (cast(char*) buffer)[0 .. capacity];
	return fp.os.copyArgument(index, slice);
}

private extern(C) ptrdiff_t hostProcessEnvironment(void*, const(char)* name, ubyte* buffer, size_t capacity) @trusted {
	if (name is null || (capacity > 0 && buffer is null)) return fail(fp.os.OsError.invalidArgument);
	char[] slice = capacity == 0 ? null : (cast(char*) buffer)[0 .. capacity];
	return fp.os.copyEnvironment(cStringSlice(name), slice);
}

// wrapper: OsTable C-ABI entry for std.os.memory.page_size
private extern(C) size_t hostMemoryPageSize(void*) {
	return fp.pointer.pageSize();
}

// wrapper: OsTable C-ABI entry for std.os.memory.map
private extern(C) ubyte* hostMemoryMap(void*, size_t byteCount, size_t protection) {
	return fp.os.mapMemory(byteCount, cast(uint) protection);
}

private extern(C) ptrdiff_t hostMemoryUnmap(void*, ubyte* address, size_t byteCount) {
	immutable error = fp.os.unmapMemory(address, byteCount);
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostMemoryProtect(void*, ubyte* address, size_t byteCount, size_t protection) {
	immutable error = fp.os.protectMemory(address, byteCount, cast(uint) protection);
	return error == fp.os.OsError.none ? 0 : fail(error);
}

private extern(C) ptrdiff_t hostTimeMonotonic(void*, Instant* output) @trusted {
	if (output is null) return fail(fp.os.OsError.invalidArgument);
	immutable nanoseconds = bc.thread.monotonicNanoseconds();
	output.seconds = cast(size_t) (nanoseconds / 1_000_000_000);
	output.nanoseconds = cast(size_t) (nanoseconds % 1_000_000_000);
	return 0;
}

private extern(C) ptrdiff_t hostTimeWallClock(void*, Instant* output) @trusted {
	if (output is null) return fail(fp.os.OsError.invalidArgument);
	immutable wall = bc.thread.wallClock();
	output.seconds = cast(size_t) wall.seconds;
	output.nanoseconds = cast(size_t) wall.nanoseconds;
	return 0;
}

private extern(C) ptrdiff_t hostTimeSleep(void*, size_t seconds, size_t nanoseconds) {
	immutable extraSeconds = nanoseconds / 1_000_000_000;
	immutable remNanoseconds = nanoseconds % 1_000_000_000;
	ulong totalSeconds = seconds;
	if (totalSeconds > ulong.max - extraSeconds) totalSeconds = ulong.max;
	else totalSeconds += extraSeconds;
	enum ulong maxChunkSeconds = 1_000_000;
	while (totalSeconds > 0) {
		immutable step = totalSeconds > maxChunkSeconds ? maxChunkSeconds : totalSeconds;
		if (!bc.thread.sleep(step * 1_000_000_000UL)) return fail(fp.os.OsError.other);
		totalSeconds -= step;
	}
	if (remNanoseconds > 0 && !bc.thread.sleep(remNanoseconds)) return fail(fp.os.OsError.other);
	return 0;
}

private extern(C) ptrdiff_t hostThreadsStart(void*, ubyte* entryAddress, ubyte* argument) @trusted {
	static if (!bc.platform.threadingSupported) {
		return fail(fp.os.OsError.unsupported);
	} else {
		if (entryAddress is null) return fail(fp.os.OsError.invalidArgument);
		auto entry = cast(ThreadEntry) entryAddress;
		auto created = bc.thread.create(&runThreadEntry, entry, argument);
		if (created.isNull) return fail(fp.os.OsError.outOfMemory);
		bc.spinlock.lockForWriting(threadLock);
		scope(exit) bc.spinlock.unlockForWriting(threadLock);
		foreach (i, ref slot; fp.dynarray.slice(threadSlots)) {
			if (!slot.active) {
				slot = ThreadSlot(created.get, true);
				return cast(ptrdiff_t) (i + 1);
			}
		}
		if (!fp.dynarray.pushBack(threadSlots, ThreadSlot(created.get, true))) {
			auto detached = created.get;
			bc.thread.detach(detached);
			return fail(fp.os.OsError.outOfMemory);
		}
		return cast(ptrdiff_t) fp.dynarray.size(threadSlots);
	}
}

private extern(C) ptrdiff_t hostThreadsJoin(void*, ptrdiff_t handle) @trusted {
	static if (!bc.platform.threadingSupported) {
		return fail(fp.os.OsError.unsupported);
	} else {
		if (handle <= 0) return fail(fp.os.OsError.invalidArgument);
		bc.thread.Thread target;
		{
			bc.spinlock.lockForWriting(threadLock);
			scope(exit) bc.spinlock.unlockForWriting(threadLock);
			immutable index = cast(size_t) (handle - 1);
			if (index >= fp.dynarray.size(threadSlots) || !threadSlots[index].active) return fail(fp.os.OsError.invalidArgument);
			target = threadSlots[index].handle;
			threadSlots[index] = ThreadSlot.init;
		}
		bc.thread.join(target);
		return 0;
	}
}

private extern(C) ptrdiff_t hostThreadsYield(void*) {
	bc.thread.yield();
	return 0;
}

// wrapper: OsTable C-ABI entry for std.os.threads.create_lock
private extern(C) ubyte* hostThreadsCreateLock(void*) @trusted {
	return cast(ubyte*) bc.condition.createLock();
}

// wrapper: OsTable C-ABI entry for std.os.threads.free_lock
private extern(C) void hostThreadsFreeLock(void*, ubyte* lock) @trusted {
	bc.condition.freeLock(cast(bc.condition.Lock*) lock);
}

private extern(C) void hostThreadsAcquire(void*, ubyte* lock) @trusted {
	if (lock !is null) bc.condition.acquire(cast(bc.condition.Lock*) lock);
}

private extern(C) void hostThreadsRelease(void*, ubyte* lock) @trusted {
	if (lock !is null) bc.condition.release(cast(bc.condition.Lock*) lock);
}

// wrapper: OsTable C-ABI entry for std.os.threads.create_condition
private extern(C) ubyte* hostThreadsCreateCondition(void*) @trusted {
	return cast(ubyte*) bc.condition.createCondition();
}

// wrapper: OsTable C-ABI entry for std.os.threads.free_condition
private extern(C) void hostThreadsFreeCondition(void*, ubyte* condition) @trusted {
	bc.condition.freeCondition(cast(bc.condition.Condition*) condition);
}

private extern(C) void hostThreadsWait(void*, ubyte* condition, ubyte* lock) @trusted {
	if (condition !is null && lock !is null)
		bc.condition.wait(cast(bc.condition.Condition*) condition, cast(bc.condition.Lock*) lock);
}

private extern(C) void hostThreadsWakeOne(void*, ubyte* condition) @trusted {
	if (condition !is null) bc.condition.wakeOne(cast(bc.condition.Condition*) condition);
}

private extern(C) void hostThreadsWakeAll(void*, ubyte* condition) @trusted {
	if (condition !is null) bc.condition.wakeAll(cast(bc.condition.Condition*) condition);
}

// wrapper: OsTable C-ABI entry for std.os.heap.allocate
private extern(C) ubyte* hostHeapAllocate(void*, size_t byteCount, size_t alignment) {
	return doir.core.std.memory.runtimeAllocate(byteCount, alignment);
}

// wrapper: OsTable C-ABI entry for std.os.heap.reallocate
private extern(C) ubyte* hostHeapReallocate(void*, ubyte* pointer, size_t newSize, size_t alignment) {
	return doir.core.std.memory.runtimeReallocate(pointer, newSize, alignment);
}

// wrapper: OsTable C-ABI entry for std.os.heap.free
private extern(C) void hostHeapFree(void*, ubyte* pointer) {
	doir.core.std.memory.runtimeFree(pointer);
}


// --- comptime overrides ------------------------------------------------------

private extern(C) void comptimeProcessExit(void* rawContext, ubyte status) @trusted {
	if (rawContext is null) return;
	auto state = cast(ComptimeOsContext*) rawContext;
	state.exitCalled = true;
	state.exitStatus = status;
	if (state.onExit !is null) state.onExit(state.trapContext, status);
}

private extern(C) ubyte* comptimeHeapAllocate(void* rawContext, size_t byteCount, size_t alignment) @trusted {
	if (rawContext is null) return null;
	auto state = cast(ComptimeOsContext*) rawContext;
	if (state.memory is null) return null;
	return doir.core.std.memory.heapAllocate(*state.memory, byteCount, alignment);
}

private extern(C) ubyte* comptimeHeapReallocate(void* rawContext, ubyte* pointer, size_t newSize, size_t alignment) @trusted {
	if (rawContext is null) return null;
	auto state = cast(ComptimeOsContext*) rawContext;
	if (state.memory is null) return null;
	return doir.core.std.memory.heapReallocate(*state.memory, pointer, newSize, alignment);
}

private extern(C) void comptimeHeapFree(void* rawContext, ubyte* pointer) @trusted {
	if (rawContext is null) return;
	auto state = cast(ComptimeOsContext*) rawContext;
	if (state.memory is null) return;
	cast(void) doir.core.std.memory.heapFree(*state.memory, pointer);
}


// --- helper compositions (`write_all`, `read_all`, `size`, `print`) ----------

private ptrdiff_t writeAllViaTable(OsTable* table, ptrdiff_t handle, const(ubyte)* buffer, size_t byteCount) @trusted {
	size_t moved = 0;
	while (moved < byteCount) {
		immutable wrote = table.filesWrite(table.context, handle, buffer + moved, byteCount - moved);
		if (wrote > 0) {
			moved += cast(size_t) wrote;
			continue;
		}
		if (wrote == fail(fp.os.OsError.interrupted)) continue;
		if (wrote < 0) return wrote;
		break;
	}
	return cast(ptrdiff_t) moved;
}

private ptrdiff_t readAllViaTable(OsTable* table, ptrdiff_t handle, ubyte* buffer, size_t byteCount) @trusted {
	size_t moved = 0;
	while (moved < byteCount) {
		immutable got = table.filesRead(table.context, handle, buffer + moved, byteCount - moved);
		if (got > 0) {
			moved += cast(size_t) got;
			continue;
		}
		if (got == fail(fp.os.OsError.interrupted)) continue;
		if (got < 0) return got;
		break;
	}
	return cast(ptrdiff_t) moved;
}

private ptrdiff_t fileSizeViaTable(OsTable* table, ptrdiff_t handle) {
	immutable here = table.filesSeek(table.context, handle, 0, fp.io.descriptor.SeekOrigin.current);
	if (here < 0) return here;
	immutable end = table.filesSeek(table.context, handle, 0, fp.io.descriptor.SeekOrigin.end);
	immutable restored = table.filesSeek(table.context, handle, here, fp.io.descriptor.SeekOrigin.start);
	return restored < 0 ? restored : end;
}

private ptrdiff_t printViaTable(OsTable* table, const(char)* message) @trusted {
	if (message is null) return fail(fp.os.OsError.invalidArgument);
	immutable output = table.filesStandardOutput(table.context);
	if (output < 0) return output;
	const text = cStringSlice(message);
	return writeAllViaTable(table, output, cast(const(ubyte)*) text.ptr, text.length);
}


// --- direct C-ABI dispatch trampolines for native JIT calls ------------------

private extern(C) ptrdiff_t abiFilesStandardInput() { auto table = activeOsTable(); return table.filesStandardInput(table.context); }
private extern(C) ptrdiff_t abiFilesStandardOutput() { auto table = activeOsTable(); return table.filesStandardOutput(table.context); }
private extern(C) ptrdiff_t abiFilesStandardError() { auto table = activeOsTable(); return table.filesStandardError(table.context); }
private extern(C) ptrdiff_t abiFilesOpen(const(char)* path, size_t flags, size_t perms) { auto table = activeOsTable(); return table.filesOpen(table.context, path, flags, perms); }
private extern(C) ptrdiff_t abiFilesClose(ptrdiff_t handle) { auto table = activeOsTable(); return table.filesClose(table.context, handle); }
private extern(C) ptrdiff_t abiFilesRead(ptrdiff_t handle, ubyte* buffer, size_t byteCount) { auto table = activeOsTable(); return table.filesRead(table.context, handle, buffer, byteCount); }
private extern(C) ptrdiff_t abiFilesWrite(ptrdiff_t handle, const(ubyte)* buffer, size_t byteCount) { auto table = activeOsTable(); return table.filesWrite(table.context, handle, buffer, byteCount); }
private extern(C) ptrdiff_t abiFilesSeek(ptrdiff_t handle, ptrdiff_t offset, size_t origin) { auto table = activeOsTable(); return table.filesSeek(table.context, handle, offset, origin); }
private extern(C) ptrdiff_t abiFilesRemove(const(char)* path) { auto table = activeOsTable(); return table.filesRemove(table.context, path); }
private extern(C) ptrdiff_t abiFilesRename(const(char)* from, const(char)* to) { auto table = activeOsTable(); return table.filesRename(table.context, from, to); }
// wrapper: C-ABI symbol trampoline for std.os.files.write_all
private extern(C) ptrdiff_t abiFilesWriteAll(ptrdiff_t handle, const(ubyte)* buffer, size_t byteCount) { return writeAllViaTable(activeOsTable(), handle, buffer, byteCount); }
// wrapper: C-ABI symbol trampoline for std.os.files.read_all
private extern(C) ptrdiff_t abiFilesReadAll(ptrdiff_t handle, ubyte* buffer, size_t byteCount) { return readAllViaTable(activeOsTable(), handle, buffer, byteCount); }
// wrapper: C-ABI symbol trampoline for std.os.files.size
private extern(C) ptrdiff_t abiFilesSize(ptrdiff_t handle) { return fileSizeViaTable(activeOsTable(), handle); }
// wrapper: C-ABI symbol trampoline for std.os.files.print
private extern(C) ptrdiff_t abiFilesPrint(const(char)* message) { return printViaTable(activeOsTable(), message); }

private extern(C) ptrdiff_t abiDirectoriesCreate(const(char)* path, size_t perms) { auto table = activeOsTable(); return table.directoriesCreate(table.context, path, perms); }
private extern(C) ptrdiff_t abiDirectoriesRemove(const(char)* path) { auto table = activeOsTable(); return table.directoriesRemove(table.context, path); }
private extern(C) ptrdiff_t abiDirectoriesOpen(const(char)* path) { auto table = activeOsTable(); return table.directoriesOpen(table.context, path); }
private extern(C) ptrdiff_t abiDirectoriesNext(ptrdiff_t handle, ubyte* buffer, size_t capacity) { auto table = activeOsTable(); return table.directoriesNext(table.context, handle, buffer, capacity); }
private extern(C) ptrdiff_t abiDirectoriesClose(ptrdiff_t handle) { auto table = activeOsTable(); return table.directoriesClose(table.context, handle); }
private extern(C) ptrdiff_t abiDirectoriesCurrent(ubyte* buffer, size_t capacity) { auto table = activeOsTable(); return table.directoriesCurrent(table.context, buffer, capacity); }
private extern(C) ptrdiff_t abiDirectoriesChange(const(char)* path) { auto table = activeOsTable(); return table.directoriesChange(table.context, path); }

private extern(C) void abiProcessExit(ubyte status) { auto table = activeOsTable(); table.processExit(table.context, status); }
private extern(C) size_t abiProcessArgumentCount() { auto table = activeOsTable(); return table.processArgumentCount(table.context); }
private extern(C) ptrdiff_t abiProcessArgument(size_t index, ubyte* buffer, size_t capacity) { auto table = activeOsTable(); return table.processArgument(table.context, index, buffer, capacity); }
private extern(C) ptrdiff_t abiProcessEnvironment(const(char)* name, ubyte* buffer, size_t capacity) { auto table = activeOsTable(); return table.processEnvironment(table.context, name, buffer, capacity); }

private extern(C) size_t abiMemoryPageSize() { auto table = activeOsTable(); return table.memoryPageSize(table.context); }
private extern(C) ubyte* abiMemoryMap(size_t byteCount, size_t protection) { auto table = activeOsTable(); return table.memoryMap(table.context, byteCount, protection); }
private extern(C) ptrdiff_t abiMemoryUnmap(ubyte* address, size_t byteCount) { auto table = activeOsTable(); return table.memoryUnmap(table.context, address, byteCount); }
private extern(C) ptrdiff_t abiMemoryProtect(ubyte* address, size_t byteCount, size_t protection) { auto table = activeOsTable(); return table.memoryProtect(table.context, address, byteCount, protection); }

private extern(C) ptrdiff_t abiTimeMonotonic(Instant* output) { auto table = activeOsTable(); return table.timeMonotonic(table.context, output); }
private extern(C) ptrdiff_t abiTimeWallClock(Instant* output) { auto table = activeOsTable(); return table.timeWallClock(table.context, output); }
private extern(C) ptrdiff_t abiTimeSleep(size_t seconds, size_t nanoseconds) { auto table = activeOsTable(); return table.timeSleep(table.context, seconds, nanoseconds); }

private extern(C) ptrdiff_t abiThreadsStart(ubyte* entry, ubyte* argument) { auto table = activeOsTable(); return table.threadsStart(table.context, entry, argument); }
private extern(C) ptrdiff_t abiThreadsJoin(ptrdiff_t handle) { auto table = activeOsTable(); return table.threadsJoin(table.context, handle); }
private extern(C) ptrdiff_t abiThreadsYield() { auto table = activeOsTable(); return table.threadsYield(table.context); }
private extern(C) ubyte* abiThreadsCreateLock() { auto table = activeOsTable(); return table.threadsCreateLock(table.context); }
private extern(C) void abiThreadsFreeLock(ubyte* lock) { auto table = activeOsTable(); table.threadsFreeLock(table.context, lock); }
private extern(C) void abiThreadsAcquire(ubyte* lock) { auto table = activeOsTable(); table.threadsAcquire(table.context, lock); }
private extern(C) void abiThreadsRelease(ubyte* lock) { auto table = activeOsTable(); table.threadsRelease(table.context, lock); }
private extern(C) ubyte* abiThreadsCreateCondition() { auto table = activeOsTable(); return table.threadsCreateCondition(table.context); }
private extern(C) void abiThreadsFreeCondition(ubyte* condition) { auto table = activeOsTable(); table.threadsFreeCondition(table.context, condition); }
private extern(C) void abiThreadsWait(ubyte* condition, ubyte* lock) { auto table = activeOsTable(); table.threadsWait(table.context, condition, lock); }
private extern(C) void abiThreadsWakeOne(ubyte* condition) { auto table = activeOsTable(); table.threadsWakeOne(table.context, condition); }
private extern(C) void abiThreadsWakeAll(ubyte* condition) { auto table = activeOsTable(); table.threadsWakeAll(table.context, condition); }

private extern(C) ubyte* abiHeapAllocate(size_t byteCount, size_t alignment) { auto table = activeOsTable(); return table.heapAllocate(table.context, byteCount, alignment); }
private extern(C) ubyte* abiHeapReallocate(ubyte* pointer, size_t newSize, size_t alignment) { auto table = activeOsTable(); return table.heapReallocate(table.context, pointer, newSize, alignment); }
private extern(C) void abiHeapFree(ubyte* pointer) { auto table = activeOsTable(); table.heapFree(table.context, pointer); }


// --- symbol lookup helpers ---------------------------------------------------

private void* resolveFilesSymbol(const(char)[] name) @trusted {
	if (name == "std.os.files.standard_input") return cast(void*) &abiFilesStandardInput;
	if (name == "std.os.files.standard_output") return cast(void*) &abiFilesStandardOutput;
	if (name == "std.os.files.standard_error") return cast(void*) &abiFilesStandardError;
	if (name == "std.os.files.open") return cast(void*) &abiFilesOpen;
	if (name == "std.os.files.close") return cast(void*) &abiFilesClose;
	if (name == "std.os.files.read") return cast(void*) &abiFilesRead;
	if (name == "std.os.files.write") return cast(void*) &abiFilesWrite;
	if (name == "std.os.files.seek") return cast(void*) &abiFilesSeek;
	if (name == "std.os.files.remove") return cast(void*) &abiFilesRemove;
	if (name == "std.os.files.rename") return cast(void*) &abiFilesRename;
	if (name == "std.os.files.write_all") return cast(void*) &abiFilesWriteAll;
	if (name == "std.os.files.read_all") return cast(void*) &abiFilesReadAll;
	if (name == "std.os.files.size") return cast(void*) &abiFilesSize;
	if (name == "std.os.files.print") return cast(void*) &abiFilesPrint;
	return null;
}

private void* resolveDirectoriesSymbol(const(char)[] name) @trusted {
	if (name == "std.os.directories.create") return cast(void*) &abiDirectoriesCreate;
	if (name == "std.os.directories.remove") return cast(void*) &abiDirectoriesRemove;
	if (name == "std.os.directories.open") return cast(void*) &abiDirectoriesOpen;
	if (name == "std.os.directories.next") return cast(void*) &abiDirectoriesNext;
	if (name == "std.os.directories.close") return cast(void*) &abiDirectoriesClose;
	if (name == "std.os.directories.current") return cast(void*) &abiDirectoriesCurrent;
	if (name == "std.os.directories.change") return cast(void*) &abiDirectoriesChange;
	return null;
}

private void* resolveProcessMemoryTimeSymbol(const(char)[] name) @trusted {
	if (name == "std.os.process.exit") return cast(void*) &abiProcessExit;
	if (name == "std.os.process.argument_count") return cast(void*) &abiProcessArgumentCount;
	if (name == "std.os.process.argument") return cast(void*) &abiProcessArgument;
	if (name == "std.os.process.environment") return cast(void*) &abiProcessEnvironment;
	if (name == "std.os.memory.page_size") return cast(void*) &abiMemoryPageSize;
	if (name == "std.os.memory.map") return cast(void*) &abiMemoryMap;
	if (name == "std.os.memory.unmap") return cast(void*) &abiMemoryUnmap;
	if (name == "std.os.memory.protect") return cast(void*) &abiMemoryProtect;
	if (name == "std.os.time.monotonic") return cast(void*) &abiTimeMonotonic;
	if (name == "std.os.time.wall_clock") return cast(void*) &abiTimeWallClock;
	if (name == "std.os.time.sleep") return cast(void*) &abiTimeSleep;
	return null;
}

private void* resolveThreadsHeapSymbol(const(char)[] name) @trusted {
	if (name == "std.os.threads.start") return cast(void*) &abiThreadsStart;
	if (name == "std.os.threads.join") return cast(void*) &abiThreadsJoin;
	if (name == "std.os.threads.yield") return cast(void*) &abiThreadsYield;
	if (name == "std.os.threads.create_lock") return cast(void*) &abiThreadsCreateLock;
	if (name == "std.os.threads.free_lock") return cast(void*) &abiThreadsFreeLock;
	if (name == "std.os.threads.acquire") return cast(void*) &abiThreadsAcquire;
	if (name == "std.os.threads.release") return cast(void*) &abiThreadsRelease;
	if (name == "std.os.threads.create_condition") return cast(void*) &abiThreadsCreateCondition;
	if (name == "std.os.threads.free_condition") return cast(void*) &abiThreadsFreeCondition;
	if (name == "std.os.threads.wait") return cast(void*) &abiThreadsWait;
	if (name == "std.os.threads.wake_one") return cast(void*) &abiThreadsWakeOne;
	if (name == "std.os.threads.wake_all") return cast(void*) &abiThreadsWakeAll;
	if (name == "std.os.heap.allocate") return cast(void*) &abiHeapAllocate;
	if (name == "std.os.heap.reallocate") return cast(void*) &abiHeapReallocate;
	if (name == "std.os.heap.free") return cast(void*) &abiHeapFree;
	return null;
}


// --- portable invocation helpers (Mizu / WASI) -------------------------------

private ulong argOf(const(ulong)[] arguments, size_t index) {
	return index < arguments.length ? arguments[index] : 0;
}

private bool callFilesSymbol(OsTable* table, const(char)[] name, const(ulong)[] arguments, ref ulong result) @trusted {
	if (name == "std.os.files.standard_input") { result = cast(ulong) table.filesStandardInput(table.context); return true; }
	if (name == "std.os.files.standard_output") { result = cast(ulong) table.filesStandardOutput(table.context); return true; }
	if (name == "std.os.files.standard_error") { result = cast(ulong) table.filesStandardError(table.context); return true; }
	if (name == "std.os.files.open") { result = cast(ulong) table.filesOpen(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.close") { result = cast(ulong) table.filesClose(table.context, cast(ptrdiff_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.files.read") { result = cast(ulong) table.filesRead(table.context, cast(ptrdiff_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.write") { result = cast(ulong) table.filesWrite(table.context, cast(ptrdiff_t) argOf(arguments, 0), cast(const(ubyte)*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.seek") { result = cast(ulong) table.filesSeek(table.context, cast(ptrdiff_t) argOf(arguments, 0), cast(ptrdiff_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.remove") { result = cast(ulong) table.filesRemove(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.files.rename") { result = cast(ulong) table.filesRename(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0), cast(const(char)*) cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.files.write_all") { result = cast(ulong) writeAllViaTable(table, cast(ptrdiff_t) argOf(arguments, 0), cast(const(ubyte)*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.read_all") { result = cast(ulong) readAllViaTable(table, cast(ptrdiff_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.files.size") { result = cast(ulong) fileSizeViaTable(table, cast(ptrdiff_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.files.print") { result = cast(ulong) printViaTable(table, cast(const(char)*) cast(size_t) argOf(arguments, 0)); return true; }
	return false;
}

private bool callDirectoriesSymbol(OsTable* table, const(char)[] name, const(ulong)[] arguments, ref ulong result) @trusted {
	if (name == "std.os.directories.create") { result = cast(ulong) table.directoriesCreate(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.directories.remove") { result = cast(ulong) table.directoriesRemove(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.directories.open") { result = cast(ulong) table.directoriesOpen(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.directories.next") { result = cast(ulong) table.directoriesNext(table.context, cast(ptrdiff_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.directories.close") { result = cast(ulong) table.directoriesClose(table.context, cast(ptrdiff_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.directories.current") { result = cast(ulong) table.directoriesCurrent(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.directories.change") { result = cast(ulong) table.directoriesChange(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0)); return true; }
	return false;
}

private bool callProcessMemoryTimeSymbol(OsTable* table, const(char)[] name, const(ulong)[] arguments, ref ulong result) @trusted {
	if (name == "std.os.process.exit") { table.processExit(table.context, cast(ubyte) argOf(arguments, 0)); return true; }
	if (name == "std.os.process.argument_count") { result = cast(ulong) table.processArgumentCount(table.context); return true; }
	if (name == "std.os.process.argument") { result = cast(ulong) table.processArgument(table.context, cast(size_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.process.environment") { result = cast(ulong) table.processEnvironment(table.context, cast(const(char)*) cast(size_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.memory.page_size") { result = cast(ulong) table.memoryPageSize(table.context); return true; }
	if (name == "std.os.memory.map") { result = cast(ulong) cast(size_t) table.memoryMap(table.context, cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.memory.unmap") { result = cast(ulong) table.memoryUnmap(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.memory.protect") { result = cast(ulong) table.memoryProtect(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.time.monotonic") { result = cast(ulong) table.timeMonotonic(table.context, cast(Instant*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.time.wall_clock") { result = cast(ulong) table.timeWallClock(table.context, cast(Instant*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.time.sleep") { result = cast(ulong) table.timeSleep(table.context, cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	return false;
}

private bool callThreadsHeapSymbol(OsTable* table, const(char)[] name, const(ulong)[] arguments, ref ulong result) @trusted {
	if (name == "std.os.threads.start") { result = cast(ulong) table.threadsStart(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.threads.join") { result = cast(ulong) table.threadsJoin(table.context, cast(ptrdiff_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.yield") { result = cast(ulong) table.threadsYield(table.context); return true; }
	if (name == "std.os.threads.create_lock") { result = cast(ulong) cast(size_t) table.threadsCreateLock(table.context); return true; }
	if (name == "std.os.threads.free_lock") { table.threadsFreeLock(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.acquire") { table.threadsAcquire(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.release") { table.threadsRelease(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.create_condition") { result = cast(ulong) cast(size_t) table.threadsCreateCondition(table.context); return true; }
	if (name == "std.os.threads.free_condition") { table.threadsFreeCondition(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.wait") { table.threadsWait(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(ubyte*) cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.threads.wake_one") { table.threadsWakeOne(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.threads.wake_all") { table.threadsWakeAll(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	if (name == "std.os.heap.allocate") { result = cast(ulong) cast(size_t) table.heapAllocate(table.context, cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1)); return true; }
	if (name == "std.os.heap.reallocate") { result = cast(ulong) cast(size_t) table.heapReallocate(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0), cast(size_t) argOf(arguments, 1), cast(size_t) argOf(arguments, 2)); return true; }
	if (name == "std.os.heap.free") { table.heapFree(table.context, cast(ubyte*) cast(size_t) argOf(arguments, 0)); return true; }
	return false;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	auto table = hostOsTable();
	auto basePath = fp.testing.temporaryDirectory();
	assert(!basePath.isNull, "temporary directory created");
	scope(exit) fp.string.free(basePath);

	// Files and directories end-to-end through `OsTable` and `callOsSymbol`.
	auto dirPath = fp.io.file.joinPath(fp.string.slice(basePath), "doir-core-os-test").get;
	scope(exit) fp.string.free(dirPath);
	auto filePath = fp.io.file.joinPath(fp.string.slice(dirPath), "sample.bin").get;
	scope(exit) fp.string.free(filePath);
	auto movedPath = fp.io.file.joinPath(fp.string.slice(dirPath), "moved.bin").get;
	scope(exit) fp.string.free(movedPath);

	cast(void) table.filesRemove(table.context, filePath.ptr);
	cast(void) table.filesRemove(table.context, movedPath.ptr);
	cast(void) table.directoriesRemove(table.context, dirPath.ptr);

	assert(table.directoriesCreate(table.context, dirPath.ptr, 0x1ED) == 0, "directories.create succeeds");
	immutable flags = fp.io.descriptor.OpenFlags.read | fp.io.descriptor.OpenFlags.write | fp.io.descriptor.OpenFlags.create | fp.io.descriptor.OpenFlags.truncate;
	immutable handle = table.filesOpen(table.context, filePath.ptr, flags, 0x1A4);
	assert(handle >= 0, "files.open creates and opens file");
	immutable ubyte[5] payload = ['d', 'o', 'i', 'r', '!'];
	assert(writeAllViaTable(&table, handle, payload.ptr, payload.length) == 5, "files.write_all writes five bytes");
	assert(fileSizeViaTable(&table, handle) == 5, "files.size reports five bytes");
	assert(table.filesSeek(table.context, handle, 0, fp.io.descriptor.SeekOrigin.start) == 0, "files.seek rewinds to zero");
	ubyte[8] readBack;
	assert(readAllViaTable(&table, handle, readBack.ptr, 5) == 5, "files.read_all reads five bytes");
	assert(readBack[0 .. 5] == payload[], "file round-trips written bytes");
	assert(table.filesClose(table.context, handle) == 0, "files.close succeeds");

	assert(table.filesRename(table.context, filePath.ptr, movedPath.ptr) == 0, "files.rename succeeds");
	immutable dirHandle = table.directoriesOpen(table.context, dirPath.ptr);
	assert(dirHandle > 0, "directories.open returns positive handle");
	ubyte[64] entryName;
	immutable entrySize = table.directoriesNext(table.context, dirHandle, entryName.ptr, entryName.length);
	assert(entrySize == 9, "directories.next finds moved.bin");
	assert((cast(const(char)[]) entryName[0 .. 9]) == "moved.bin", "directory entry name matches");
	assert(table.directoriesNext(table.context, dirHandle, entryName.ptr, entryName.length) == 0, "directories.next reaches end");
	assert(table.directoriesClose(table.context, dirHandle) == 0, "directories.close succeeds");
	assert(table.filesRemove(table.context, movedPath.ptr) == 0, "files.remove deletes file");
	assert(table.directoriesRemove(table.context, dirPath.ptr) == 0, "directories.remove deletes empty directory");

	// Time, memory, and heap through both `OsTable` and `callOsSymbol`.
	Instant before, after, wall;
	assert(table.timeMonotonic(table.context, &before) == 0, "time.monotonic succeeds");
	assert(table.timeSleep(table.context, 0, 1_000_000) == 0, "time.sleep sleeps 1ms");
	assert(table.timeMonotonic(table.context, &after) == 0, "second time.monotonic succeeds");
	assert(after.seconds > before.seconds || (after.seconds == before.seconds && after.nanoseconds >= before.nanoseconds), "monotonic clock advances");
	assert(table.timeWallClock(table.context, &wall) == 0, "time.wall_clock succeeds");
	assert(wall.nanoseconds < 1_000_000_000, "wall clock nanoseconds stay below 1e9");

	ulong pageSizeResult = 0;
	assert(callOsSymbol(&table, "std.os.memory.page_size", null, pageSizeResult), "callOsSymbol dispatches memory.page_size");
	assert(pageSizeResult > 0, "page size is positive");
	version(WASI) {} else {
		ubyte* mapped = table.memoryMap(table.context, cast(size_t) pageSizeResult, fp.os.MemoryProtection.read | fp.os.MemoryProtection.write);
		assert(mapped !is null, "memory.map allocates page");
		mapped[0] = 77;
		assert(table.memoryProtect(table.context, mapped, cast(size_t) pageSizeResult, fp.os.MemoryProtection.read) == 0, "memory.protect switches to read-only");
		assert(mapped[0] == 77, "mapped page preserves value");
		assert(table.memoryUnmap(table.context, mapped, cast(size_t) pageSizeResult) == 0, "memory.unmap releases page");
	}

	// Comptime OsTable routes heap to ComptimeMemory and traps process.exit cleanly.
	doir.core.std.memory.ComptimeMemory comptimeMemory;
	scope(exit) doir.core.std.memory.free(comptimeMemory);
	static extern(C) void recordExit(void* flag, ubyte status) @nogc nothrow {
		*cast(int*) flag = cast(int) status + 100;
	}
	int trappedCode = 0;
	ComptimeOsContext comptimeState = ComptimeOsContext(&comptimeMemory, &recordExit, &trappedCode);
	auto comptimeTable = comptimeOsTable(&comptimeState);
	auto previous = pushOsTable(&comptimeTable);
	scope(exit) popOsTable(previous);
	ubyte* comptimeBlock = abiHeapAllocate(24, 8);
	assert(comptimeBlock !is null, "comptime heap.allocate succeeds through ABI trampoline");
	assert(comptimeMemory.liveBytes == 24, "comptime heap allocation accounted in ComptimeMemory");
	abiHeapFree(comptimeBlock);
	assert(comptimeMemory.liveBytes == 0, "comptime heap.free releases bytes in ComptimeMemory");
	abiProcessExit(7);
	assert(comptimeState.exitCalled, "comptime process.exit records exitCalled");
	assert(comptimeState.exitStatus == 7, "comptime process.exit records status");
	assert(trappedCode == 107, "comptime process.exit invokes trap callback without killing process");
}

@system unittest {
	// Threads, locks, and condition variables through `std.os.threads`.
	auto table = hostOsTable();
	assert(table.threadsYield(table.context) == 0, "threads.yield succeeds");
	ubyte* lock = table.threadsCreateLock(table.context);
	ubyte* condition = table.threadsCreateCondition(table.context);
	assert(lock !is null, "threads.create_lock succeeds");
	assert(condition !is null, "threads.create_condition succeeds");
	scope(exit) table.threadsFreeCondition(table.context, condition);
	scope(exit) table.threadsFreeLock(table.context, lock);

	static if (bc.platform.threadingSupported) {
		static struct SharedData {
			OsTable* table;
			ubyte* lock;
			ubyte* condition;
			bool done;
			int value;
		}
		static extern(C) void worker(ubyte* raw) @nogc nothrow {
			auto sharedData = cast(SharedData*) raw;
			sharedData.table.threadsAcquire(sharedData.table.context, sharedData.lock);
			sharedData.value = 42;
			sharedData.done = true;
			sharedData.table.threadsWakeOne(sharedData.table.context, sharedData.condition);
			sharedData.table.threadsRelease(sharedData.table.context, sharedData.lock);
		}
		SharedData sharedData = SharedData(&table, lock, condition, false, 0);
		immutable threadHandle = table.threadsStart(table.context, cast(ubyte*) &worker, cast(ubyte*) &sharedData);
		assert(threadHandle > 0, "threads.start launches thread");
		table.threadsAcquire(table.context, lock);
		while (!sharedData.done) table.threadsWait(table.context, condition, lock);
		table.threadsRelease(table.context, lock);
		assert(table.threadsJoin(table.context, threadHandle) == 0, "threads.join waits cleanly");
		assert(sharedData.value == 42, "worker thread wrote expected value");
	}
}

@system unittest {
	// Sandboxed OsTable permits heap and time while denying files, dirs, process, memory, and threads.
	auto sandbox = sandboxedOsTable(OsPolicy.sandboxed);
	Instant now;
	assert(sandbox.timeMonotonic(sandbox.context, &now) == 0, "sandboxed time.monotonic allowed");
	ubyte* mem = sandbox.heapAllocate(sandbox.context, 32, 8);
	assert(mem !is null, "sandboxed heap.allocate allowed");
	sandbox.heapFree(sandbox.context, mem);
	assert(sandbox.filesStandardOutput(sandbox.context) == fail(fp.os.OsError.unsupported), "sandboxed files denied");
	assert(sandbox.directoriesOpen(sandbox.context, ".") == fail(fp.os.OsError.unsupported), "sandboxed dirs denied");
	assert(sandbox.processEnvironment(sandbox.context, "PATH", null, 0) == fail(fp.os.OsError.unsupported), "sandboxed process denied");
	assert(sandbox.memoryPageSize(sandbox.context) == 0, "sandboxed memory denied");
	assert(sandbox.threadsYield(sandbox.context) == fail(fp.os.OsError.unsupported), "sandboxed threads denied");

	auto denied = sandboxedOsTable(OsPolicy.denyAll);
	assert(denied.timeMonotonic(denied.context, &now) == fail(fp.os.OsError.unsupported), "denyAll denies time");
	assert(denied.heapAllocate(denied.context, 16, 8) is null, "denyAll denies heap");
}
