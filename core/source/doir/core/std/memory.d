/// Native runtime aligned heap (`runtimeAllocate`, `runtimeReallocate`, `runtimeFree`) and checked comptime memory manager (`ComptimeMemory`) enforcing `MEM-Heap`, `MEM-Stack`, `MEM-Static`, `MEM-String`, `MEM-Access`, `MEM-Comptime`, and `IL-Memory` identically across folding, `x64`, and `mizu`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 16, 8);
/// assert(block !is null);
/// assert(checkedStoreScalar(memory, block, 8, 0x1122_3344_5566_7788UL));
/// ulong loaded = 0;
/// assert(checkedLoadScalar(memory, block, 8, loaded));
/// assert(loaded == 0x1122_3344_5566_7788UL);
/// assert(heapFree(memory, block));
/// ---
module doir.core.std.memory;

static import doir.core.components.semantics;
static import doir.core.limits;
static import ecrs.registry;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;

version(unittest) static import fp.algorithms;
version(unittest) static import fp.testing;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Kind of allocation tracked by `ComptimeMemory`.
enum RegionKind : ubyte {
	heap, /// Allocation from `std.os.heap` during comptime (`MEM-Heap`).
	stack, /// Allocation from `std.stack.allocate` or `std.stack.push` (`MEM-Stack`).
	staticWritable, /// Zero-initialized writable static storage (`MEM-Static`).
	staticReadOnly, /// Initialized read-only static storage (`MEM-Static`).
	staticThreadLocal, /// Per-thread writable static storage (`MEM-TLS`).
	stringLiteral, /// Read-only string literal bytes (`MEM-String`).
	symbolicTarget, /// Non-dereferenceable address window for a function or external symbol (`I-Extern`, `FP-Address`).
}

/// Storage locality of a static or external target (`MEM-Static`, `MEM-TLS`).
enum StaticLocality : ubyte {
	global, /// Process-wide static or external symbol.
	threadLocal, /// Per-thread symbol whose address cannot be stored into static storage (`MEM-TLS`).
}

/// Classification returned by `resolvePointerTarget` when inspecting a stored pointer address.
enum PointerTargetKind : ubyte {
	unknown, /// Not a tracked comptime region address (e.g. null or plain integer).
	escaping, /// Points into comptime stack, heap, or unallocated string literal (`MEM-Escape`).
	threadLocal, /// Points into thread-local storage (`MEM-TLS`).
	relocatable, /// Points to a non-TLS `StaticSlot`, function, or external symbol (`MEM-Static`, `O-Reloc`).
}

/// Decoded provenance of a pointer value tracked by `ComptimeMemory`.
struct ResolvedPointerTarget {
	PointerTargetKind kind = PointerTargetKind.unknown; /// Target classification.
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity; /// Referenced `StaticSlot`, function, or extern symbol entity.
	long addend = 0; /// Signed byte offset relative to `target`.
}

/// One pointer relocation recorded inside a `ComptimeMemory` region (`MEM-Static`, `O-Reloc`).
struct ComptimeRelocation {
	size_t offset = 0; /// Byte offset inside the owning region.
	ecrs.registry.EntityId target = ecrs.registry.invalidEntity; /// Target `StaticSlot`, function, or extern entity.
	long addend = 0; /// Signed byte offset from `target`.
	size_t widthBytes = 8; /// Relocation slot width in bytes (`4` or `8`).
}

/// Access mode for static storage registration and range checks.
enum AccessMode : ubyte {
	readOnly, /// Readable only; writes fault with `MemoryFault.writeToReadOnly`.
	readWrite, /// Both readable and writable.
}

/// Specific memory violation recorded by `ComptimeMemory`.
enum MemoryFault : ubyte {
	none, /// No fault recorded.
	outOfMemory, /// Exceeded `IL-Memory` budget or host allocator refused.
	nullDereference, /// Attempted load or store through a null pointer (`MEM-Access`).
	outOfBounds, /// Access fell outside any live allocation's byte bounds (`MEM-Access`).
	writeToReadOnly, /// Attempted store into read-only static or string memory (`MEM-String`).
	useAfterFree, /// Attempted access or double free of a freed heap allocation (`MEM-Heap`).
	danglingStack, /// Attempted access to a stack slot whose frame already exited (`MEM-Comptime`).
	invalidFree, /// Attempted `heapFree` or `heapReallocate` on a non-heap or interior pointer (`MEM-Heap`).
	invalidAlignment, /// Alignment was zero or not a power of two (`MEM-Heap`).
	stackUnderflow, /// `stackRestore` did not match a live dynamic `stack.push` block in the current frame (`MEM-Stack`).
	unmatchedPointerDifference, /// `pointers.difference` received pointers to different allocations (`MEM-Access`).
	escapingPointer, /// Attempted to store a comptime stack, heap, or string-literal pointer into static storage (`MEM-Escape`).
	tlsStaticPointer, /// Attempted to store a thread-local address into static storage (`MEM-TLS`).
	externComptimeAccess, /// Attempted to dereference an external symbol or function address at comptime (`I-Extern`).
}

/// One allocation or registered byte range tracked by `ComptimeMemory`.
struct Region {
	ubyte* base = null; /// Base address in host memory (or symbolic window start).
	size_t size = 0; /// Logical size in bytes (may be 0 for zero-sized allocations).
	size_t alignment = 1; /// Alignment in bytes.
	ulong frameDepth = 0; /// Owning comptime call frame for `RegionKind.stack`.
	ecrs.registry.EntityId staticEntity = ecrs.registry.invalidEntity; /// Associated `StaticSlot`, function, or extern entity.
	RegionKind kind = RegionKind.heap; /// Allocation category.
	bool live = false; /// False after free or stack-frame exit.
	bool owned = false; /// True if `ComptimeMemory` frees `base` via `runtimeFree`.
	StaticLocality locality = StaticLocality.global; /// Whether this region is thread-local.
	size_t anchorAddress = 0; /// Zero-offset anchor address for `RegionKind.symbolicTarget`.
	fp.dynarray.DynamicArray!ComptimeRelocation relocations; /// Pointer relocations stored in this region; owned.
}

/// One stack allocation entry inside a comptime call frame.
struct StackEntry {
	size_t regionIndex = 0; /// Index into `ComptimeMemory.regions`.
	ulong frameDepth = 0; /// Call frame that pushed this entry.
	size_t size = 0; /// Byte size pushed or allocated.
	bool dynamic = false; /// True for `std.stack.push` entries reclaimable via `std.stack.restore`.
}

/// Checked memory tracker for one comptime evaluation (`MEM-Comptime`, `IL-Memory`).
struct ComptimeMemory {
	fp.dynarray.DynamicArray!Region regions; /// All live and retired regions for bounds and UAF detection.
	fp.dynarray.DynamicArray!size_t liveByBase; /// Indices of the live `regions`, ordered by base address; live regions never overlap.
	size_t retiredLow = size_t.max; /// Lowest address any retired region started at.
	size_t retiredHigh = 0; /// Highest address any retired region ended at.
	fp.dynarray.DynamicArray!StackEntry stackEntries; /// Active stack entries in LIFO order.
	ulong liveBytes = 0; /// Total currently live comptime heap + stack bytes.
	ulong memoryLimit = doir.core.limits.maxComptimeMemory; /// `IL-Memory` cap (default 64 MiB).
	ulong currentFrame = 0; /// Active comptime frame nesting depth.
	size_t nextSymbolicSlot = 0; /// Next monotonic symbolic sentinel window index.
	MemoryFault lastFault = MemoryFault.none; /// Most recent fault code.
	string faultDetail = null; /// Human-readable diagnostic detail for `lastFault`.
}


// --- unchecked runtime aligned heap ------------------------------------------

/// Allocates `byteCount` bytes aligned to `alignment` (a power of two) through `fp.pointer.allocator`, zero-initialized; returns null on invalid alignment, overflow, or refusal.
///
/// Params:
///   byteCount = Number of bytes requested (`0` yields a unique non-null aligned pointer).
///   alignment = Required power-of-two byte alignment.
///
/// Returns: Aligned byte pointer released with `runtimeFree`, or null on failure.
///
/// Examples:
/// ---
/// ubyte* block = runtimeAllocate(32, 64);
/// assert(block !is null);
/// assert((cast(size_t) block & 63) == 0);
/// runtimeFree(block);
/// ---
ubyte* runtimeAllocate(size_t byteCount, size_t alignment) @trusted {
	if (!isValidAlignment(alignment)) return null;
	immutable effectiveAlign = alignment < AlignedHeader.alignof ? AlignedHeader.alignof : alignment;
	immutable effectiveBytes = byteCount == 0 ? 1 : byteCount;
	if (effectiveBytes > size_t.max - AlignedHeader.sizeof - effectiveAlign) return null;
	immutable total = effectiveBytes + AlignedHeader.sizeof + effectiveAlign;
	void* raw = fp.pointer.allocator(null, total);
	if (raw is null) return null;
	immutable baseAddress = cast(size_t) raw + AlignedHeader.sizeof;
	immutable alignedAddress = (baseAddress + effectiveAlign - 1) & ~(effectiveAlign - 1);
	auto header = cast(AlignedHeader*) (alignedAddress - AlignedHeader.sizeof);
	*header = AlignedHeader(raw, byteCount, alignment);
	auto result = cast(ubyte*) alignedAddress;
	fp.lifecycle.fill(result[0 .. effectiveBytes], cast(ubyte) 0);
	return result;
}

/// Resizes an aligned block from `runtimeAllocate` to `newSize` bytes with `alignment`, preserving `min(oldSize, newSize)` bytes; leaves `pointer` valid if allocation is refused.
///
/// Params:
///   pointer = Existing pointer from `runtimeAllocate`, or null (behaves like `runtimeAllocate`).
///   newSize = New requested byte size.
///   alignment = Power-of-two byte alignment for the resized block.
///
/// Returns: Resized aligned pointer, or null on refusal (with `pointer` still valid).
///
/// Examples:
/// ---
/// ubyte* block = runtimeAllocate(4, 8);
/// block[0] = 99;
/// ubyte* grown = runtimeReallocate(block, 64, 32);
/// assert(grown !is null);
/// assert(grown[0] == 99);
/// runtimeFree(grown);
/// ---
ubyte* runtimeReallocate(ubyte* pointer, size_t newSize, size_t alignment) @trusted {
	if (pointer is null) return runtimeAllocate(newSize, alignment);
	if (!isValidAlignment(alignment)) return null;
	auto oldHeader = cast(AlignedHeader*) (cast(size_t) pointer - AlignedHeader.sizeof);
	ubyte* fresh = runtimeAllocate(newSize, alignment);
	if (fresh is null) return null;
	immutable preserved = oldHeader.size < newSize ? oldHeader.size : newSize;
	if (preserved > 0) fp.lifecycle.copy(fresh[0 .. preserved], pointer[0 .. preserved]);
	runtimeFree(pointer);
	return fresh;
}

/// Releases an aligned block returned by `runtimeAllocate` or `runtimeReallocate`; null is a no-op.
///
/// Params:
///   pointer = Block pointer to free, or null.
///
/// Examples:
/// ---
/// runtimeFree(null);
/// ---
void runtimeFree(ubyte* pointer) @trusted {
	if (pointer is null) return;
	auto header = cast(AlignedHeader*) (cast(size_t) pointer - AlignedHeader.sizeof);
	cast(void) fp.pointer.allocator(header.raw, 0);
}


// --- ComptimeMemory lifecycle ------------------------------------------------

/// Releases all owned regions and internal arrays held by `memory` and resets it to `.init`.
///
/// Params:
///   memory = Comptime memory tracker to release.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(heapAllocate(memory, 8, 8) !is null);
/// free(memory);
/// assert(memory.liveBytes == 0);
/// ---
void free(ref ComptimeMemory memory) @trusted {
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		fp.dynarray.free(region.relocations);
		if (region.owned && region.base !is null) {
			runtimeFree(region.base);
			region.base = null;
			region.owned = false;
			region.live = false;
		}
	}
	fp.dynarray.free(memory.regions);
	fp.dynarray.free(memory.liveByBase);
	fp.dynarray.free(memory.stackEntries);
	memory = ComptimeMemory.init;
}

/// Clears any recorded fault on `memory`.
///
/// Params:
///   memory = Comptime memory tracker.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// ulong loaded = 0;
/// assert(!checkedLoadScalar(memory, null, 4, loaded));
/// assert(memory.lastFault == MemoryFault.nullDereference);
/// resetFault(memory);
/// assert(memory.lastFault == MemoryFault.none);
/// ---
void resetFault(ref ComptimeMemory memory) {
	memory.lastFault = MemoryFault.none;
	memory.faultDetail = null;
}

/// Checks structural invariants of `memory`: `liveBytes` equals the sum of live heap and stack region sizes and stays within `memoryLimit`, and `liveByBase` lists exactly the live regions in address order.
///
/// Params:
///   memory = Comptime memory tracker to validate.
///
/// Returns: True when all invariants hold.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(validateInvariants(memory));
/// ---
bool validateInvariants(ref const ComptimeMemory memory) {
	ulong accounted = 0;
	size_t liveCount = 0;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live) ++liveCount;
		if (region.live && (region.kind == RegionKind.heap || region.kind == RegionKind.stack))
			accounted += region.size;
	}
	const ordered = fp.dynarray.slice(memory.liveByBase);
	if (ordered.length != liveCount) return false;
	foreach (i, index; ordered) {
		if (index >= fp.dynarray.size(memory.regions) || !memory.regions[index].live) return false;
		if (i > 0 && memory.regions[ordered[i - 1]].base > memory.regions[index].base) return false;
	}
	return accounted == memory.liveBytes && memory.liveBytes <= memory.memoryLimit;
}


// --- comptime call frames and stack ------------------------------------------

/// Starts a new comptime call frame so subsequent stack allocations belong to it (`MEM-Comptime`).
///
/// Params:
///   memory = Comptime memory tracker.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// enterFrame(memory);
/// assert(memory.currentFrame == 1);
/// exitFrame(memory);
/// assert(memory.currentFrame == 0);
/// ---
void enterFrame(ref ComptimeMemory memory) {
	++memory.currentFrame;
}

/// Ends the current comptime call frame, invalidating every stack slot created inside it so dangling references fault with `MemoryFault.danglingStack`.
///
/// Params:
///   memory = Comptime memory tracker.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// enterFrame(memory);
/// ubyte* slot = stackAllocate(memory, 8, 8);
/// exitFrame(memory);
/// ulong value = 0;
/// assert(!checkedLoadScalar(memory, slot, 8, value));
/// assert(memory.lastFault == MemoryFault.danglingStack);
/// ---
void exitFrame(ref ComptimeMemory memory) @trusted {
	if (memory.currentFrame == 0) return;
	immutable exiting = memory.currentFrame;
	while (fp.dynarray.size(memory.stackEntries) > 0) {
		immutable topIndex = fp.dynarray.size(memory.stackEntries) - 1;
		if (memory.stackEntries[topIndex].frameDepth < exiting) break;
		retireStackEntry(memory, memory.stackEntries[topIndex]);
		cast(void) fp.dynarray.removeLast(memory.stackEntries, 1);
	}
	--memory.currentFrame;
}

// wrapper: distinct API matching std.stack.allocate semantics over the comptime stack
/// Allocates a stack slot of `byteCount` bytes aligned to `alignment` in the current comptime frame (`std.stack.allocate`).
///
/// Params:
///   memory = Comptime memory tracker.
///   byteCount = Slot size in bytes.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Pointer to the zero-initialized stack slot, or null after recording a fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* slot = stackAllocate(memory, 16, 8);
/// assert(slot !is null);
/// assert(stackTop(memory) is slot);
/// ---
ubyte* stackAllocate(ref ComptimeMemory memory, size_t byteCount, size_t alignment) @trusted {
	return pushStackRegion(memory, byteCount, alignment, false);
}

// wrapper: distinct API matching std.stack.push semantics over the comptime stack
/// Pushes `byteCount` bytes aligned to `alignment` onto the comptime dynamic stack (`std.stack.push`).
///
/// Params:
///   memory = Comptime memory tracker.
///   byteCount = Bytes to push.
///   alignment = Power-of-two byte alignment (`0` defaults to `1`).
///
/// Returns: Pointer to the pushed stack region, or null after recording a fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* pushed = stackPush(memory, 12, 4);
/// assert(pushed !is null);
/// assert(stackRestore(memory, pushed));
/// ---
ubyte* stackPush(ref ComptimeMemory memory, size_t byteCount, size_t alignment) @trusted {
	return pushStackRegion(memory, byteCount, alignment == 0 ? 1 : alignment, true);
}

/// Restores the comptime dynamic stack back to before `pointer` (`std.stack.restore`), retiring `pointer` and any nested pushes above it; faults with `MemoryFault.stackUnderflow` if `pointer` does not name a live `stack.push` in the current frame.
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Pointer previously returned by `stackPush` in the current frame.
///
/// Returns: True on success, false after recording `MemoryFault.stackUnderflow`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* pushed = stackPush(memory, 8, 8);
/// assert(pushed !is null);
/// assert(stackRestore(memory, pushed));
/// assert(memory.lastFault == MemoryFault.none);
/// ---
bool stackRestore(ref ComptimeMemory memory, const(ubyte)* pointer) @trusted {
	if (pointer is null) {
		recordFault(memory, MemoryFault.stackUnderflow, "MEM-Stack: stack.restore received a null pointer");
		return false;
	}
	immutable count = fp.dynarray.size(memory.stackEntries);
	size_t matchIndex = fp.pointer.notFound;
	for (size_t i = count; i > 0; --i) {
		immutable entry = memory.stackEntries[i - 1];
		if (entry.frameDepth != memory.currentFrame) break;
		if (entry.dynamic && memory.regions[entry.regionIndex].base is pointer) {
			matchIndex = i - 1;
			break;
		}
	}
	if (matchIndex == fp.pointer.notFound) {
		recordFault(memory, MemoryFault.stackUnderflow, "MEM-Stack: stack.restore pointer does not match a live stack.push in the current frame");
		return false;
	}
	for (size_t i = count; i > matchIndex; --i) {
		immutable entry = memory.stackEntries[i - 1];
		if (!entry.dynamic) continue;
		retireStackEntry(memory, entry);
	}
	size_t writeIndex = matchIndex;
	foreach (i; matchIndex .. count) {
		immutable entry = memory.stackEntries[i];
		if (!entry.dynamic) memory.stackEntries[writeIndex++] = entry;
	}
	if (writeIndex < count) cast(void) fp.dynarray.removeLast(memory.stackEntries, count - writeIndex);
	return true;
}

/// Returns the pointer at the top of the current comptime stack (`std.stack.top`), or null if no stack slots are live.
///
/// Params:
///   memory = Comptime memory tracker.
///
/// Returns: Current stack top pointer, or null if empty.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(stackTop(memory) is null);
/// ---
ubyte* stackTop(ref ComptimeMemory memory) {
	immutable count = fp.dynarray.size(memory.stackEntries);
	if (count == 0) return null;
	immutable index = memory.stackEntries[count - 1].regionIndex;
	return memory.regions[index].base;
}


// --- comptime heap and static / string registration --------------------------

/// Allocates `byteCount` bytes aligned to `alignment` on the budgeted comptime heap (`std.os.heap.allocate`, `IL-Memory`).
///
/// Params:
///   memory = Comptime memory tracker.
///   byteCount = Requested byte count.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Pointer to zero-initialized heap memory, or null after recording `outOfMemory` or `invalidAlignment`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 32, 16);
/// assert(block !is null);
/// assert(memory.liveBytes == 32);
/// assert(heapFree(memory, block));
/// ---
ubyte* heapAllocate(ref ComptimeMemory memory, size_t byteCount, size_t alignment) @trusted {
	if (!isValidAlignment(alignment)) {
		recordFault(memory, MemoryFault.invalidAlignment, "MEM-Heap: alignment must be a non-zero power of two");
		return null;
	}
	if (!withinBudget(memory, byteCount)) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: comptime memory limit exceeded");
		return null;
	}
	ubyte* raw = runtimeAllocate(byteCount, alignment);
	if (raw is null) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused comptime heap allocation");
		return null;
	}
	Region region = Region(raw, byteCount, alignment, 0, ecrs.registry.invalidEntity, RegionKind.heap, true, true);
	if (!addRegion(memory, region)) {
		runtimeFree(raw);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused comptime region record");
		return null;
	}
	memory.liveBytes += byteCount;
	assert(validateInvariants(memory), "heapAllocate preserves ComptimeMemory invariants");
	return raw;
}

/// Resizes a live comptime heap allocation to `newSize` bytes with `alignment` (`std.os.heap.reallocate`), leaving `pointer` valid on refusal (`MEM-Heap`).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Live comptime heap base pointer, or null.
///   newSize = Requested byte count.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Resized pointer, or null after recording a fault (leaving `pointer` valid on budget/host refusal).
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 8, 8);
/// assert(checkedStoreScalar(memory, block, 4, 42));
/// ubyte* resized = heapReallocate(memory, block, 32, 8);
/// assert(resized !is null);
/// ulong loaded = 0;
/// assert(checkedLoadScalar(memory, resized, 4, loaded));
/// assert(loaded == 42);
/// assert(heapFree(memory, resized));
/// ---
ubyte* heapReallocate(ref ComptimeMemory memory, ubyte* pointer, size_t newSize, size_t alignment) @trusted {
	if (pointer is null) return heapAllocate(memory, newSize, alignment);
	if (!isValidAlignment(alignment)) {
		recordFault(memory, MemoryFault.invalidAlignment, "MEM-Heap: alignment must be a non-zero power of two");
		return null;
	}
	immutable existingIndex = findHeapBase(memory, pointer);
	if (existingIndex == fp.pointer.notFound) return null;
	immutable oldSize = memory.regions[existingIndex].size;
	if (newSize > oldSize && !withinBudget(memory, newSize - oldSize)) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: comptime memory limit exceeded on reallocate");
		return null;
	}
	ubyte* fresh = runtimeAllocate(newSize, alignment);
	if (fresh is null) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused comptime reallocate");
		return null;
	}
	immutable preserved = oldSize < newSize ? oldSize : newSize;
	if (preserved > 0) fp.lifecycle.copy(fresh[0 .. preserved], pointer[0 .. preserved]);
	Region replacement = Region(fresh, newSize, alignment, 0, ecrs.registry.invalidEntity, RegionKind.heap, true, true);
	foreach (ref reloc; fp.dynarray.slice(memory.regions[existingIndex].relocations)) {
		if (reloc.offset + reloc.widthBytes <= preserved && !fp.dynarray.pushBack(replacement.relocations, reloc)) {
			fp.dynarray.free(replacement.relocations);
			runtimeFree(fresh);
			recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused comptime relocation record");
			return null;
		}
	}
	if (!addRegion(memory, replacement)) {
		runtimeFree(fresh);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused comptime region record");
		return null;
	}
	retireHeapRegion(memory, existingIndex);
	memory.liveBytes += newSize;
	assert(validateInvariants(memory), "heapReallocate preserves ComptimeMemory invariants");
	return fresh;
}

/// Frees a live comptime heap pointer (`std.os.heap.free`); null is a no-op, while non-heap, interior, or already-freed pointers fault (`MEM-Heap`).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Pointer returned by `heapAllocate` or `heapReallocate`, or null.
///
/// Returns: True if freed cleanly (or null), false after recording a fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 8, 8);
/// assert(heapFree(memory, block));
/// assert(!heapFree(memory, block));
/// assert(memory.lastFault == MemoryFault.useAfterFree);
/// ---
bool heapFree(ref ComptimeMemory memory, ubyte* pointer) @trusted {
	if (pointer is null) return true;
	immutable existingIndex = findHeapBase(memory, pointer);
	if (existingIndex == fp.pointer.notFound) return false;
	retireHeapRegion(memory, existingIndex);
	assert(validateInvariants(memory), "heapFree preserves ComptimeMemory invariants");
	return true;
}

/// Registers (or returns the existing buffer for) a `StaticSlot` entity in comptime memory (`MEM-Static`).
///
/// Params:
///   memory = Comptime memory tracker.
///   slotEntity = Entity id of the `StaticSlot`.
///   initialBytes = Initial byte payload (empty for zero-initialized storage).
///   byteCount = Total slot size in bytes.
///   alignment = Power-of-two byte alignment.
///   access = `AccessMode.readOnly` or `AccessMode.readWrite`.
///   locality = Whether this static slot is global or thread-local.
///
/// Returns: Pointer to the static buffer in comptime memory, or null on allocation refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// immutable ubyte[3] data = [1, 2, 3];
/// ubyte* first = registerStatic(memory, 7, data[], 3, 1, AccessMode.readOnly);
/// ubyte* second = registerStatic(memory, 7, data[], 3, 1, AccessMode.readOnly);
/// assert(first !is null);
/// assert(first is second);
/// ---
ubyte* registerStatic(ref ComptimeMemory memory, ecrs.registry.EntityId slotEntity, const(ubyte)[] initialBytes, size_t byteCount, size_t alignment, AccessMode access, StaticLocality locality = StaticLocality.global) @trusted {
	if (slotEntity != ecrs.registry.invalidEntity) {
		foreach (ref region; fp.dynarray.slice(memory.regions))
			if (region.live && region.staticEntity == slotEntity && region.kind != RegionKind.symbolicTarget)
				return region.base;
	}
	immutable effectiveAlign = isValidAlignment(alignment) ? alignment : 1;
	immutable effectiveSize = byteCount == 0 ? 1 : byteCount;
	ubyte* storage = runtimeAllocate(effectiveSize, effectiveAlign);
	if (storage is null) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static storage allocation");
		return null;
	}
	immutable copyBytes = initialBytes.length < effectiveSize ? initialBytes.length : effectiveSize;
	if (copyBytes > 0) fp.lifecycle.copy(storage[0 .. copyBytes], initialBytes[0 .. copyBytes]);
	immutable kind = locality == StaticLocality.threadLocal ? RegionKind.staticThreadLocal
		: (access == AccessMode.readOnly ? RegionKind.staticReadOnly : RegionKind.staticWritable);
	Region region = Region(storage, effectiveSize, effectiveAlign, 0, slotEntity, kind, true, true, locality);
	if (!addRegion(memory, region)) {
		runtimeFree(storage);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static region record");
		return null;
	}
	return storage;
}

/// Seals a registered mutable static region read-only so later comptime writes fault `writeToReadOnly` (`MEM-Static`, `MEM-Access`).
///
/// Params:
///   memory = Comptime memory tracker.
///   slotEntity = Entity id of the `StaticSlot` to freeze.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* slot = registerStatic(memory, 7, null, 4, 4, AccessMode.readWrite);
/// assert(checkedStoreScalar(memory, slot, 4, 10));
/// freezeStatic(memory, 7);
/// assert(!checkedStoreScalar(memory, slot, 4, 20));
/// assert(memory.lastFault == MemoryFault.writeToReadOnly);
/// ---
void freezeStatic(ref ComptimeMemory memory, ecrs.registry.EntityId slotEntity) {
	if (slotEntity == ecrs.registry.invalidEntity) return;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live && region.staticEntity == slotEntity && region.kind == RegionKind.staticWritable)
			region.kind = RegionKind.staticReadOnly;
	}
}

/// Seeds or updates a pre-existing relocation on a registered static region and patches its live comptime bytes (`MEM-Static`, `O-Reloc`).
///
/// Params:
///   memory = Comptime memory tracker.
///   slotEntity = Entity id of the registered `StaticSlot`.
///   reloc = Relocation metadata within `slotEntity`.
///   liveTargetBase = Live host or symbolic base address of `reloc.target` before `reloc.addend`.
///
/// Returns: True on success, false if `slotEntity` is unregistered, out of bounds, or allocation fails.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* target = registerStatic(memory, 1, null, 8, 8, AccessMode.readOnly);
/// ubyte* holder = registerStatic(memory, 2, null, 8, 8, AccessMode.readOnly);
/// assert(seedStaticRelocation(memory, 2, ComptimeRelocation(0, 1, 0, 8), cast(ulong) cast(size_t) target));
/// assert(findStaticRelocations(memory, 2).length == 1);
/// ---
bool seedStaticRelocation(ref ComptimeMemory memory, ecrs.registry.EntityId slotEntity, ComptimeRelocation reloc, ulong liveTargetBase) @trusted {
	if (slotEntity == ecrs.registry.invalidEntity || (reloc.widthBytes != 4 && reloc.widthBytes != 8)) return false;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (!region.live || region.staticEntity != slotEntity || region.kind == RegionKind.symbolicTarget || region.base is null) continue;
		if (reloc.offset > region.size || region.size - reloc.offset < reloc.widthBytes) return false;
		immutable patched = cast(ulong) (cast(long) liveTargetBase + reloc.addend);
		foreach (i; 0 .. cast(size_t) reloc.widthBytes)
			region.base[cast(size_t) reloc.offset + i] = cast(ubyte) ((patched >> (i * 8)) & 0xFF);
		foreach (ref existing; fp.dynarray.slice(region.relocations)) {
			if (existing.offset == reloc.offset) {
				existing = reloc;
				return true;
			}
		}
		if (!fp.dynarray.pushBack(region.relocations, reloc)) {
			recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static relocation record");
			return false;
		}
		return true;
	}
	return false;
}

/// Reserves a deterministic non-dereferenceable symbolic address window for an external symbol or function entity (`I-Extern`, `FP-Address`).
///
/// Params:
///   memory = Comptime memory tracker.
///   targetEntity = External global or function entity id.
///   locality = Whether the external symbol is thread-local.
///
/// Returns: Non-null anchor address for `targetEntity`, or `0` on allocation refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// immutable anchor = registerSymbolicTarget(memory, 42);
/// assert(anchor != 0);
/// assert(registerSymbolicTarget(memory, 42) == anchor);
/// const resolved = resolvePointerTarget(memory, anchor + 8);
/// assert(resolved.kind == PointerTargetKind.relocatable);
/// assert(resolved.target == 42);
/// assert(resolved.addend == 8);
/// ---
ulong registerSymbolicTarget(ref ComptimeMemory memory, ecrs.registry.EntityId targetEntity, StaticLocality locality = StaticLocality.global) @trusted {
	if (targetEntity == ecrs.registry.invalidEntity) return 0;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live && region.kind == RegionKind.symbolicTarget && region.staticEntity == targetEntity && region.size > 1)
			return region.anchorAddress;
	}
	static if (size_t.sizeof == 8) {
		enum size_t baseTag = 0x0000_4000_0000_0000UL;
		enum size_t windowStride = 0x0000_0001_0000_0000UL;
	} else {
		enum size_t baseTag = 0xC000_0000U;
		enum size_t windowStride = 0x0001_0000U;
	}
	immutable slotIdx = memory.nextSymbolicSlot;
	immutable size_t windowStart = baseTag + (slotIdx + 1) * windowStride;
	immutable size_t anchor = windowStart + (windowStride / 2);
	Region region = Region(cast(ubyte*) windowStart, windowStride, 1, 0, targetEntity, RegionKind.symbolicTarget, true, false, locality, anchor);
	if (!addRegion(memory, region)) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused symbolic target record");
		return 0;
	}
	memory.nextSymbolicSlot = slotIdx + 1;
	return anchor;
}

/// Associates a JIT-callable function stub or slot address with `fnEntity` so storing it into static storage records a relocation (`FP-Address`, `O-Reloc`).
///
/// Params:
///   memory = Comptime memory tracker.
///   fnEntity = Function declaration entity id.
///   runtimeAddress = Non-zero JIT address or tagged handle representing `fnEntity`.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// assert(registerFunctionAddress(memory, 9, 0x5000_0000_0001UL));
/// const resolved = resolvePointerTarget(memory, 0x5000_0000_0001UL);
/// assert(resolved.kind == PointerTargetKind.relocatable);
/// assert(resolved.target == 9);
/// assert(resolved.addend == 0);
/// ---
bool registerFunctionAddress(ref ComptimeMemory memory, ecrs.registry.EntityId fnEntity, ulong runtimeAddress) @trusted {
	if (fnEntity == ecrs.registry.invalidEntity || runtimeAddress == 0) return false;
	immutable targetAddress = cast(size_t) runtimeAddress;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live && region.kind == RegionKind.symbolicTarget && region.staticEntity == fnEntity && region.anchorAddress == targetAddress)
			return true;
	}
	Region region = Region(cast(ubyte*) targetAddress, 1, 1, 0, fnEntity, RegionKind.symbolicTarget, true, false, StaticLocality.global, targetAddress);
	if (!addRegion(memory, region)) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused function address record");
		return false;
	}
	return true;
}

/// Returns the recorded pointer relocations for `slotEntity` in `memory`, or empty slice if none (`MEM-Static`, `O-Reloc`).
///
/// Params:
///   memory = Comptime memory tracker.
///   slotEntity = Entity id of the `StaticSlot`.
///
/// Returns: Recorded relocations inside `slotEntity`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// assert(findStaticRelocations(memory, 5).length == 0);
/// ---
const(ComptimeRelocation)[] findStaticRelocations(ref const ComptimeMemory memory, ecrs.registry.EntityId slotEntity) @trusted {
	if (slotEntity == ecrs.registry.invalidEntity) return null;
	foreach (ref region; fp.dynarray.slice(memory.regions))
		if (region.live && region.staticEntity == slotEntity && region.kind != RegionKind.symbolicTarget)
			return fp.dynarray.slice(region.relocations);
	return null;
}

/// Looks up an exact relocation recorded at `pointer` with width `widthBytes` (`MEM-Static`).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Pointer into a tracked region.
///   widthBytes = Expected relocation width in bytes (`4` or `8`).
///   found = Receives the matching relocation when found.
///
/// Returns: True if an exact relocation exists at `pointer`, false otherwise.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ComptimeRelocation found;
/// assert(!findRelocationAt(memory, null, 8, found));
/// ---
bool findRelocationAt(ref const ComptimeMemory memory, const(ubyte)* pointer, size_t widthBytes, ref ComptimeRelocation found) @trusted {
	if (pointer is null) return false;
	immutable address = cast(size_t) pointer;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (!region.live || region.kind == RegionKind.symbolicTarget) continue;
		immutable base = cast(size_t) region.base;
		if (address < base || address >= base + region.size) continue;
		immutable off = address - base;
		foreach (ref reloc; fp.dynarray.slice(region.relocations)) {
			if (reloc.offset == off && reloc.widthBytes == widthBytes) {
				found = reloc;
				return true;
			}
		}
		return false;
	}
	return false;
}

/// Classifies a pointer bit pattern `address` against all tracked regions in `memory` (`MEM-Escape`, `MEM-TLS`, `O-Reloc`).
///
/// Params:
///   memory = Comptime memory tracker.
///   address = Candidate pointer integer value.
///
/// Returns: `ResolvedPointerTarget` naming the target entity and addend when `address` matches a region.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// assert(resolvePointerTarget(memory, 0).kind == PointerTargetKind.unknown);
/// ---
ResolvedPointerTarget resolvePointerTarget(ref const ComptimeMemory memory, ulong address) @trusted {
	if (address == 0) return ResolvedPointerTarget.init;
	if ((address & doir.core.components.semantics.comptimeBytesMask) == doir.core.components.semantics.comptimeBytesTag)
		return ResolvedPointerTarget(PointerTargetKind.escaping, ecrs.registry.invalidEntity, 0);
	immutable pointerValue = cast(size_t) address;
	immutable below = liveRegionBelow(memory, pointerValue);
	if (below != fp.pointer.notFound) {
		immutable resolved = resolveWithinRegion(memory.regions[below], pointerValue);
		if (resolved.kind != PointerTargetKind.unknown) return resolved;
	}
	// Most words that match no live region are plain integers, far from any retired one.
	if (pointerValue < memory.retiredLow || pointerValue > memory.retiredHigh) return ResolvedPointerTarget.init;
	foreach_reverse (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live) continue;
		immutable resolved = resolveWithinRegion(region, pointerValue);
		if (resolved.kind != PointerTargetKind.unknown) return resolved;
	}
	return ResolvedPointerTarget.init;
}

/// Returns the live comptime byte slice for `slotEntity` if it was materialized in `memory`, or `null` if untouched at comptime (`MEM-Static`, `MEM-TLS`).
///
/// Params:
///   memory = Comptime memory tracker.
///   slotEntity = Entity id of the `StaticSlot`.
///
/// Returns: Current comptime bytes of `slotEntity`, or `null` if not registered.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* slot = registerStatic(memory, 11, null, 4, 4, AccessMode.readWrite);
/// assert(slot !is null);
/// slot[0] = 0x5A;
/// const found = findStaticBytes(memory, 11);
/// assert(found.length == 4);
/// assert(found[0] == 0x5A);
/// assert(findStaticBytes(memory, 99).length == 0);
/// ---
const(ubyte)[] findStaticBytes(ref const ComptimeMemory memory, ecrs.registry.EntityId slotEntity) @trusted {
	if (slotEntity == ecrs.registry.invalidEntity) return null;
	foreach (ref region; fp.dynarray.slice(memory.regions))
		if (region.live && region.staticEntity == slotEntity && region.kind != RegionKind.symbolicTarget && region.base !is null)
			return region.base[0 .. region.size];
	return null;
}

/// Registers a read-only NUL-terminated copy of `text` in comptime memory (`MEM-String`), rejecting any subsequent store with `MemoryFault.writeToReadOnly`.
///
/// Params:
///   memory = Comptime memory tracker.
///   text = String bytes (excluding the trailing NUL terminator added automatically).
///
/// Returns: Pointer to the read-only NUL-terminated bytes, or null on refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* text = registerString(memory, "abc");
/// assert(text !is null);
/// assert(!checkedStoreScalar(memory, text, 1, 'x'));
/// assert(memory.lastFault == MemoryFault.writeToReadOnly);
/// ---
ubyte* registerString(ref ComptimeMemory memory, const(char)[] text) @trusted {
	immutable byteCount = text.length + 1;
	ubyte* storage = runtimeAllocate(byteCount, 1);
	if (storage is null) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused string literal storage");
		return null;
	}
	if (text.length > 0) fp.lifecycle.copy(storage[0 .. text.length], cast(const(ubyte)[]) text);
	storage[text.length] = 0;
	Region region = Region(storage, byteCount, 1, 0, ecrs.registry.invalidEntity, RegionKind.stringLiteral, true, true);
	if (!addRegion(memory, region)) {
		runtimeFree(storage);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused string region record");
		return null;
	}
	return storage;
}


// --- checked loads, stores, and pointer arithmetic ---------------------------

/// Reads `byteCount` bytes from `pointer` into `destination`, checking null, liveness, and bounds (`MEM-Access`).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Source pointer in comptime memory.
///   destination = Host buffer receiving the bytes.
///   byteCount = Number of bytes to read.
///
/// Returns: True on valid read, false after recording `lastFault`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 4, 4);
/// ubyte[4] bytes = [1, 2, 3, 4];
/// assert(checkedStore(memory, block, bytes.ptr, 4));
/// ubyte[4] readBack;
/// assert(checkedLoad(memory, block, readBack.ptr, 4));
/// assert(readBack == bytes);
/// ---
bool checkedLoad(ref ComptimeMemory memory, const(ubyte)* pointer, ubyte* destination, size_t byteCount) @trusted {
	if (byteCount == 0) return true;
	if (destination is null) return false;
	if (!validateRange(memory, pointer, byteCount, AccessMode.readOnly)) return false;
	fp.lifecycle.copy(destination[0 .. byteCount], pointer[0 .. byteCount]);
	return true;
}

/// Writes `byteCount` bytes from `source` to `pointer`, checking null, liveness, bounds, and writability (`MEM-Access`, `MEM-String`).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Destination pointer in comptime memory.
///   source = Host buffer supplying the bytes.
///   byteCount = Number of bytes to write.
///
/// Returns: True on valid write, false after recording `lastFault`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte[4] zero;
/// assert(!checkedStore(memory, null, zero.ptr, 4));
/// assert(memory.lastFault == MemoryFault.nullDereference);
/// ---
bool checkedStore(ref ComptimeMemory memory, ubyte* pointer, const(ubyte)* source, size_t byteCount) @trusted {
	if (byteCount == 0) return true;
	if (source is null) return false;
	size_t destRegionIndex = fp.pointer.notFound;
	if (!validateRangeWithRegion(memory, pointer, byteCount, AccessMode.readWrite, destRegionIndex)) return false;
	immutable destOff = cast(size_t) pointer - cast(size_t) memory.regions[destRegionIndex].base;
	if (!transferBlockRelocations(memory, destRegionIndex, destOff, source, byteCount)) return false;
	fp.lifecycle.copy(pointer[0 .. byteCount], source[0 .. byteCount]);
	return true;
}

/// Reads a little-endian scalar of `1 .. 8` bytes from `pointer` into `bits`, verifying bounds and liveness.
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Source pointer in comptime memory.
///   byteCount = Scalar width in bytes (`1 .. 8`).
///   bits = Receives the zero-extended little-endian bit pattern.
///
/// Returns: True on valid load, false after recording `lastFault`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 8, 8);
/// assert(checkedStoreScalar(memory, block, 2, 0xABCD));
/// ulong value = 0;
/// assert(checkedLoadScalar(memory, block, 2, value));
/// assert(value == 0xABCD);
/// ---
bool checkedLoadScalar(ref ComptimeMemory memory, const(ubyte)* pointer, size_t byteCount, ref ulong bits) @trusted {
	bits = 0;
	if (byteCount == 0 || byteCount > 8) return false;
	ubyte[8] raw;
	if (!checkedLoad(memory, pointer, raw.ptr, byteCount)) return false;
	ulong assembled = 0;
	foreach (i; 0 .. byteCount)
		assembled |= cast(ulong) raw[i] << (i * 8);
	bits = assembled;
	return true;
}

/// Writes the low `byteCount` (`1 .. 8`) little-endian bytes of `bits` to `pointer`, verifying bounds, liveness, and writability.
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Destination pointer in comptime memory.
///   byteCount = Scalar width in bytes (`1 .. 8`).
///   bits = Bit pattern to store.
///
/// Returns: True on valid store, false after recording `lastFault`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 8, 8);
/// assert(checkedStoreScalar(memory, block, 4, 0x1234_5678));
/// ---
bool checkedStoreScalar(ref ComptimeMemory memory, ubyte* pointer, size_t byteCount, ulong bits) @trusted {
	if (byteCount == 0 || byteCount > 8) return false;
	size_t destRegionIndex = fp.pointer.notFound;
	if (!validateRangeWithRegion(memory, pointer, byteCount, AccessMode.readWrite, destRegionIndex)) return false;
	immutable destOff = cast(size_t) pointer - cast(size_t) memory.regions[destRegionIndex].base;
	if (!trackScalarRelocation(memory, destRegionIndex, destOff, byteCount, bits)) return false;
	ubyte[8] raw;
	foreach (i; 0 .. byteCount)
		raw[i] = cast(ubyte) ((bits >> (i * 8)) & 0xFF);
	fp.lifecycle.copy(pointer[0 .. byteCount], raw[0 .. byteCount]);
	return true;
}

/// Computes `left - right` in bytes, verifying both pointers address the same live region (including one-past-the-end, `MEM-Access`).
///
/// Params:
///   memory = Comptime memory tracker.
///   left = First pointer.
///   right = Second pointer.
///   difference = Receives signed byte offset `left - right`.
///
/// Returns: True when both pointers belong to the same live region (or are both null), false after recording `lastFault`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 16, 8);
/// ptrdiff_t diff = 0;
/// assert(checkedDifference(memory, block + 12, block + 4, diff));
/// assert(diff == 8);
/// ---
bool checkedDifference(ref ComptimeMemory memory, const(ubyte)* left, const(ubyte)* right, ref ptrdiff_t difference) @trusted {
	difference = 0;
	if (left is null && right is null) return true;
	if (left is null || right is null) {
		recordFault(memory, MemoryFault.unmatchedPointerDifference, "MEM-Access: pointer difference mixes null and non-null pointers");
		return false;
	}
	immutable leftAddr = cast(size_t) left;
	immutable rightAddr = cast(size_t) right;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		if (!region.live) continue;
		immutable base = cast(size_t) region.base;
		immutable end = base + region.size;
		if (leftAddr >= base && leftAddr <= end && rightAddr >= base && rightAddr <= end) {
			difference = cast(ptrdiff_t) (leftAddr - rightAddr);
			return true;
		}
	}
	recordFault(memory, MemoryFault.unmatchedPointerDifference, "MEM-Access: pointer difference between pointers from different allocations");
	return false;
}

/// Returns `true` if `pointer` falls inside any live or retired region tracked by `memory` (used to distinguish live pointers from interned `StringId` byte handles).
///
/// Params:
///   memory = Comptime memory tracker.
///   pointer = Candidate host pointer address.
///
/// Returns: `true` if `pointer` belongs to a tracked region in `memory`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = heapAllocate(memory, 16, 8);
/// assert(ownsAddress(memory, block));
/// assert(!ownsAddress(memory, null));
/// ---
bool ownsAddress(ref const ComptimeMemory memory, const(ubyte)* pointer) @trusted {
	if (pointer is null) return false;
	immutable address = cast(size_t) pointer;
	foreach (ref region; fp.dynarray.slice(memory.regions)) {
		immutable base = cast(size_t) region.base;
		immutable span = region.size == 0 ? 1 : region.size;
		if (address >= base && address <= base + span) return true;
	}
	return false;
}


// --- C-ABI entry points for x64 JIT and Mizu ---------------------------------

/// C-ABI wrapper calling `heapAllocate` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   byteCount = Requested byte count.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Allocated pointer, or null on refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = doirCoreComptimeAlloc(&memory, 8, 8);
/// assert(block !is null);
/// assert(doirCoreComptimeFree(&memory, block));
/// ---
extern(C) ubyte* doirCoreComptimeAlloc(void* rawMemory, size_t byteCount, size_t alignment) @trusted {
	if (rawMemory is null) return null;
	return heapAllocate(*cast(ComptimeMemory*) rawMemory, byteCount, alignment);
}

/// C-ABI wrapper calling `heapReallocate` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   pointer = Existing comptime heap pointer, or null.
///   newSize = Requested byte count.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Resized pointer, or null on refusal.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte* block = doirCoreComptimeRealloc(&memory, null, 8, 8);
/// assert(block !is null);
/// ---
extern(C) ubyte* doirCoreComptimeRealloc(void* rawMemory, ubyte* pointer, size_t newSize, size_t alignment) @trusted {
	if (rawMemory is null) return null;
	return heapReallocate(*cast(ComptimeMemory*) rawMemory, pointer, newSize, alignment);
}

/// C-ABI wrapper calling `heapFree` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   pointer = Pointer to free, or null.
///
/// Returns: True on success, false on heap fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(doirCoreComptimeFree(&memory, null));
/// ---
extern(C) bool doirCoreComptimeFree(void* rawMemory, ubyte* pointer) @trusted {
	if (rawMemory is null) return false;
	return heapFree(*cast(ComptimeMemory*) rawMemory, pointer);
}

/// C-ABI wrapper calling `stackAllocate` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   byteCount = Slot size in bytes.
///   alignment = Power-of-two byte alignment.
///
/// Returns: Pointer to stack slot, or null on fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// assert(doirCoreComptimeStackAlloc(&memory, 8, 8) !is null);
/// ---
extern(C) ubyte* doirCoreComptimeStackAlloc(void* rawMemory, size_t byteCount, size_t alignment) @trusted {
	if (rawMemory is null) return null;
	return stackAllocate(*cast(ComptimeMemory*) rawMemory, byteCount, alignment);
}

/// C-ABI wrapper calling `stackRestore` on `rawMemory`; sets `*failed` to 1 on invalid restore.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   pointer = Pointer returned by `stackPush`.
///   failed = Receives `1` on underflow or invalid pointer, `0` otherwise.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// scope(exit) free(memory);
/// ubyte failed = 0;
/// ubyte* pushed = stackPush(memory, 8, 8);
/// assert(pushed !is null);
/// doirCoreComptimeStackRestore(&memory, pushed, &failed);
/// assert(failed == 0);
/// ---
extern(C) void doirCoreComptimeStackRestore(void* rawMemory, const(ubyte)* pointer, ubyte* failed) @trusted {
	if (failed !is null) *failed = 0;
	if (rawMemory is null) {
		if (failed !is null) *failed = 1;
		return;
	}
	auto memory = cast(ComptimeMemory*) rawMemory;
	resetFault(*memory);
	if (!stackRestore(*memory, pointer) && failed !is null) *failed = 1;
}

/// C-ABI wrapper calling `stackTop` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///
/// Returns: Current stack top pointer, or null.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(doirCoreComptimeStackTop(&memory) is null);
/// ---
extern(C) ubyte* doirCoreComptimeStackTop(void* rawMemory) @trusted {
	if (rawMemory is null) return null;
	return stackTop(*cast(ComptimeMemory*) rawMemory);
}

/// C-ABI wrapper calling `checkedLoadScalar` on `rawMemory`, returning `true` on success.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   pointer = Source address.
///   byteCount = Width in bytes (`1 .. 8`).
///   output = Receives loaded bits.
///
/// Returns: True on success, false on memory fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// ulong loaded = 0;
/// assert(!doirCoreComptimeLoadScalar(&memory, null, 8, &loaded));
/// ---
extern(C) bool doirCoreComptimeLoadScalar(void* rawMemory, const(ubyte)* pointer, size_t byteCount, ulong* output) @trusted {
	if (rawMemory is null || output is null) return false;
	return checkedLoadScalar(*cast(ComptimeMemory*) rawMemory, pointer, byteCount, *output);
}

/// C-ABI wrapper calling `checkedStoreScalar` on `rawMemory`, returning `true` on success.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   pointer = Destination address.
///   byteCount = Width in bytes (`1 .. 8`).
///   bits = Value bits to store.
///
/// Returns: True on success, false on memory fault.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// assert(!doirCoreComptimeStoreScalar(&memory, null, 8, 1));
/// ---
extern(C) bool doirCoreComptimeStoreScalar(void* rawMemory, ubyte* pointer, size_t byteCount, ulong bits) @trusted {
	if (rawMemory is null) return false;
	return checkedStoreScalar(*cast(ComptimeMemory*) rawMemory, pointer, byteCount, bits);
}

/// C-ABI wrapper calling `checkedDifference` on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///   left = First pointer.
///   right = Second pointer.
///   output = Receives signed byte difference.
///
/// Returns: True on success, false on unmatched pointers.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// ptrdiff_t diff = 1;
/// assert(doirCoreComptimeDiff(&memory, null, null, &diff));
/// assert(diff == 0);
/// ---
extern(C) bool doirCoreComptimeDiff(void* rawMemory, const(ubyte)* left, const(ubyte)* right, ptrdiff_t* output) @trusted {
	if (rawMemory is null || output is null) return false;
	return checkedDifference(*cast(ComptimeMemory*) rawMemory, left, right, *output);
}

/// C-ABI wrapper entering a new comptime call frame on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// doirCoreComptimeEnterFrame(&memory);
/// doirCoreComptimeExitFrame(&memory);
/// assert(memory.currentFrame == 0);
/// ---
extern(C) void doirCoreComptimeEnterFrame(void* rawMemory) @trusted {
	if (rawMemory !is null) enterFrame(*cast(ComptimeMemory*) rawMemory);
}

/// C-ABI wrapper exiting the current comptime call frame on `rawMemory`.
///
/// Params:
///   rawMemory = Pointer to `ComptimeMemory`.
///
/// Examples:
/// ---
/// ComptimeMemory memory;
/// doirCoreComptimeExitFrame(&memory);
/// assert(memory.currentFrame == 0);
/// ---
extern(C) void doirCoreComptimeExitFrame(void* rawMemory) @trusted {
	if (rawMemory !is null) exitFrame(*cast(ComptimeMemory*) rawMemory);
}


// --- helpers -----------------------------------------------------------------

private struct AlignedHeader {
	void* raw;
	size_t size;
	size_t alignment;
}

private bool isValidAlignment(size_t alignment) {
	return alignment > 0 && (alignment & (alignment - 1)) == 0;
}

private bool withinBudget(ref const ComptimeMemory memory, size_t additionalBytes) {
	if (additionalBytes > memory.memoryLimit) return false;
	return memory.liveBytes <= memory.memoryLimit - additionalBytes;
}

private void recordFault(ref ComptimeMemory memory, MemoryFault fault, string detail) {
	memory.lastFault = fault;
	memory.faultDetail = detail;
}

private ubyte* pushStackRegion(ref ComptimeMemory memory, size_t byteCount, size_t alignment, bool dynamic) @trusted {
	if (!isValidAlignment(alignment)) {
		recordFault(memory, MemoryFault.invalidAlignment, "MEM-Stack: stack alignment must be a non-zero power of two");
		return null;
	}
	if (!withinBudget(memory, byteCount)) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: comptime memory limit exceeded on stack allocation");
		return null;
	}
	ubyte* raw = runtimeAllocate(byteCount, alignment);
	if (raw is null) {
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused stack allocation");
		return null;
	}
	immutable regionIndex = fp.dynarray.size(memory.regions);
	Region region = Region(raw, byteCount, alignment, memory.currentFrame, ecrs.registry.invalidEntity, RegionKind.stack, true, true);
	if (!addRegion(memory, region)) {
		runtimeFree(raw);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused stack region record");
		return null;
	}
	StackEntry entry = StackEntry(regionIndex, memory.currentFrame, byteCount, dynamic);
	if (!fp.dynarray.pushBack(memory.stackEntries, entry)) {
		unlistLive(memory, regionIndex);
		cast(void) fp.dynarray.removeLast(memory.regions, 1);
		runtimeFree(raw);
		recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused stack entry");
		return null;
	}
	memory.liveBytes += byteCount;
	assert(validateInvariants(memory), "pushStackRegion preserves ComptimeMemory invariants");
	return raw;
}

private void retireStackEntry(ref ComptimeMemory memory, StackEntry entry) @trusted {
	auto region = &memory.regions[entry.regionIndex];
	if (!region.live) return;
	noteRetired(memory, entry.regionIndex);
	fp.dynarray.free(region.relocations);
	if (memory.liveBytes >= region.size) memory.liveBytes -= region.size;
	if (region.owned && region.base !is null) {
		runtimeFree(region.base);
		region.owned = false;
	}
}

private void retireHeapRegion(ref ComptimeMemory memory, size_t regionIndex) @trusted {
	auto region = &memory.regions[regionIndex];
	noteRetired(memory, regionIndex);
	fp.dynarray.free(region.relocations);
	if (memory.liveBytes >= region.size) memory.liveBytes -= region.size;
	if (region.owned && region.base !is null) {
		runtimeFree(region.base);
		region.owned = false;
	}
}

// Appends the live `region` to `memory.regions` and `memory.liveByBase`; returns false, leaving both as they were, when an allocation is refused.
private bool addRegion(ref ComptimeMemory memory, Region region) @trusted {
	assert(region.live, "a new region is live");

	immutable index = fp.dynarray.size(memory.regions);
	immutable position = liveUpperBound(memory, cast(size_t) region.base);
	if (!fp.dynarray.pushBack(memory.regions, region)) return false;
	if (!fp.dynarray.insert(memory.liveByBase, position, index)) {
		cast(void) fp.dynarray.removeLast(memory.regions, 1);
		return false;
	}
	return true;
}

// Position in `memory.liveByBase` just past the last region whose base is at or below `address`.
private size_t liveUpperBound(ref const ComptimeMemory memory, size_t address) @trusted {
	const ordered = fp.dynarray.slice(memory.liveByBase);
	size_t low = 0;
	size_t high = ordered.length;
	while (low < high) {
		immutable middle = low + (high - low) / 2;
		if (cast(size_t) memory.regions[ordered[middle]].base <= address) low = middle + 1;
		else high = middle;
	}
	return low;
}

// Index of the live region starting closest at or below `address`, or `fp.pointer.notFound`; since live regions never overlap, only it can contain `address`.
private size_t liveRegionBelow(ref const ComptimeMemory memory, size_t address) @trusted {
	immutable position = liveUpperBound(memory, address);
	return position == 0 ? fp.pointer.notFound : memory.liveByBase[position - 1];
}

// Removes the region at `regionIndex` from `memory.liveByBase`.
private void unlistLive(ref ComptimeMemory memory, size_t regionIndex) @trusted {
	size_t position = liveUpperBound(memory, cast(size_t) memory.regions[regionIndex].base);
	while (position > 0 && memory.liveByBase[position - 1] != regionIndex) --position;
	assert(position > 0, "a live region is listed by its base");
	cast(void) fp.dynarray.removeAt(memory.liveByBase, position - 1);
}

// Marks the live region at `regionIndex` retired and widens the range of retired addresses over it.
private void noteRetired(ref ComptimeMemory memory, size_t regionIndex) @trusted {
	auto region = &memory.regions[regionIndex];
	assert(region.live, "only a live region is retired");

	unlistLive(memory, regionIndex);
	region.live = false;
	immutable base = cast(size_t) region.base;
	immutable end = base + (region.size == 0 ? 1 : region.size);
	if (base < memory.retiredLow) memory.retiredLow = base;
	if (end > memory.retiredHigh) memory.retiredHigh = end;
}

private size_t findHeapBase(ref ComptimeMemory memory, const(ubyte)* pointer) @trusted {
	immutable address = cast(size_t) pointer;
	immutable index = liveRegionBelow(memory, address);
	if (index != fp.pointer.notFound && memory.regions[index].kind == RegionKind.heap && cast(size_t) memory.regions[index].base == address)
		return index;
	foreach_reverse (ref region; fp.dynarray.slice(memory.regions)) {
		if (!region.live && region.kind == RegionKind.heap && cast(size_t) region.base == address) {
			recordFault(memory, MemoryFault.useAfterFree, "MEM-Heap: pointer was already freed");
			return fp.pointer.notFound;
		}
	}
	recordFault(memory, MemoryFault.invalidFree, "MEM-Heap: pointer is not a live comptime heap allocation base");
	return fp.pointer.notFound;
}

// Classifies `pointerValue` against `region` alone; `unknown` when it lies outside.
private ResolvedPointerTarget resolveWithinRegion(ref const Region region, size_t pointerValue) @trusted {
	immutable base = cast(size_t) region.base;
	if (region.kind == RegionKind.symbolicTarget) {
		// A window's targets are named by their offset from its anchor; a function's one-byte region is its anchor.
		if (pointerValue < base || pointerValue >= base + region.size) return ResolvedPointerTarget.init;
		immutable kind = region.locality == StaticLocality.threadLocal ? PointerTargetKind.threadLocal : PointerTargetKind.relocatable;
		return ResolvedPointerTarget(kind, region.staticEntity, cast(long) pointerValue - cast(long) region.anchorAddress);
	}
	immutable span = region.size == 0 ? 1 : region.size;
	if (pointerValue < base || pointerValue > base + span) return ResolvedPointerTarget.init;
	if (region.kind == RegionKind.heap || region.kind == RegionKind.stack || region.kind == RegionKind.stringLiteral)
		return ResolvedPointerTarget(PointerTargetKind.escaping, ecrs.registry.invalidEntity, 0);
	immutable kind = region.kind == RegionKind.staticThreadLocal ? PointerTargetKind.threadLocal : PointerTargetKind.relocatable;
	return ResolvedPointerTarget(kind, region.staticEntity, cast(long) (pointerValue - base));
}

private bool isStaticDestination(RegionKind kind) {
	return kind == RegionKind.staticWritable || kind == RegionKind.staticThreadLocal;
}

private void eraseOverlappingRelocations(ref Region region, size_t start, size_t byteCount) {
	immutable end = start + byteCount;
	size_t writeIdx = 0;
	auto items = fp.dynarray.slice(region.relocations);
	foreach (i; 0 .. items.length) {
		immutable rStart = items[i].offset;
		immutable rEnd = rStart + items[i].widthBytes;
		if (rEnd > start && rStart < end) continue;
		if (writeIdx != i) items[writeIdx] = items[i];
		++writeIdx;
	}
	if (writeIdx < items.length)
		cast(void) fp.dynarray.removeLast(region.relocations, items.length - writeIdx);
}

private bool trackScalarRelocation(ref ComptimeMemory memory, size_t destRegionIndex, size_t destOff, size_t byteCount, ulong bits) {
	auto targetRegion = &memory.regions[destRegionIndex];
	immutable destStatic = isStaticDestination(targetRegion.kind);
	if ((byteCount == size_t.sizeof || byteCount == 8 || byteCount == 4) && bits != 0) {
		immutable resolved = resolvePointerTarget(memory, bits);
		if (resolved.kind == PointerTargetKind.escaping) {
			if (destStatic) {
				recordFault(memory, MemoryFault.escapingPointer, "MEM-Escape: cannot store a comptime stack, heap, or unallocated string pointer into static storage");
				return false;
			}
		} else if (resolved.kind == PointerTargetKind.threadLocal) {
			if (destStatic) {
				recordFault(memory, MemoryFault.tlsStaticPointer, "MEM-TLS: cannot store a thread-local address into static storage");
				return false;
			}
		} else if (resolved.kind == PointerTargetKind.relocatable) {
			eraseOverlappingRelocations(*targetRegion, destOff, byteCount);
			if (!fp.dynarray.pushBack(targetRegion.relocations, ComptimeRelocation(destOff, resolved.target, resolved.addend, byteCount))) {
				recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static relocation record");
				return false;
			}
			return true;
		}
	}
	eraseOverlappingRelocations(*targetRegion, destOff, byteCount);
	return true;
}

private bool transferBlockRelocations(ref ComptimeMemory memory, size_t destRegionIndex, size_t destOff, const(ubyte)* source, size_t byteCount) @trusted {
	immutable destStatic = isStaticDestination(memory.regions[destRegionIndex].kind);
	size_t srcRegionIndex = fp.pointer.notFound;
	immutable srcAddr = cast(size_t) source;
	immutable below = liveRegionBelow(memory, srcAddr);
	if (below != fp.pointer.notFound && memory.regions[below].kind != RegionKind.symbolicTarget
		&& srcAddr + byteCount <= cast(size_t) memory.regions[below].base + memory.regions[below].size)
		srcRegionIndex = below;
	fp.dynarray.DynamicArray!ComptimeRelocation pending;
	scope(exit) fp.dynarray.free(pending);
	if (srcRegionIndex != fp.pointer.notFound) {
		immutable srcOff = srcAddr - cast(size_t) memory.regions[srcRegionIndex].base;
		foreach (ref reloc; fp.dynarray.slice(memory.regions[srcRegionIndex].relocations)) {
			if (reloc.offset < srcOff || reloc.offset + reloc.widthBytes > srcOff + byteCount) continue;
			if (!fp.dynarray.pushBack(pending, ComptimeRelocation(destOff + (reloc.offset - srcOff), reloc.target, reloc.addend, reloc.widthBytes))) {
				recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static relocation copy");
				return false;
			}
		}
	}
	if (destStatic && byteCount >= size_t.sizeof) {
		for (size_t off = 0; off + size_t.sizeof <= byteCount; off += size_t.sizeof) {
			bool covered = false;
			foreach (ref reloc; fp.dynarray.slice(pending))
				if (reloc.offset == destOff + off) {
					covered = true;
					break;
				}
			if (covered) continue;
			ulong word = 0;
			foreach (byteIndex; 0 .. size_t.sizeof) word |= cast(ulong) source[off + byteIndex] << (byteIndex * 8);
			if (word == 0) continue;
			immutable resolved = resolvePointerTarget(memory, word);
			if (resolved.kind == PointerTargetKind.escaping) {
				recordFault(memory, MemoryFault.escapingPointer, "MEM-Escape: cannot store a comptime stack, heap, or unallocated string pointer into static storage");
				return false;
			}
			if (resolved.kind == PointerTargetKind.threadLocal) {
				recordFault(memory, MemoryFault.tlsStaticPointer, "MEM-TLS: cannot store a thread-local address into static storage");
				return false;
			}
			if (resolved.kind == PointerTargetKind.relocatable) {
				if (!fp.dynarray.pushBack(pending, ComptimeRelocation(destOff + off, resolved.target, resolved.addend, size_t.sizeof))) {
					recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static relocation record");
					return false;
				}
			}
		}
	}
	auto targetRegion = &memory.regions[destRegionIndex];
	eraseOverlappingRelocations(*targetRegion, destOff, byteCount);
	foreach (ref reloc; fp.dynarray.slice(pending)) {
		if (!fp.dynarray.pushBack(targetRegion.relocations, reloc)) {
			recordFault(memory, MemoryFault.outOfMemory, "IL-Memory: host allocator refused static relocation append");
			return false;
		}
	}
	return true;
}

private bool validateRange(ref ComptimeMemory memory, const(ubyte)* pointer, size_t byteCount, AccessMode access) @trusted {
	size_t ignored = fp.pointer.notFound;
	return validateRangeWithRegion(memory, pointer, byteCount, access, ignored);
}

private bool validateRangeWithRegion(ref ComptimeMemory memory, const(ubyte)* pointer, size_t byteCount, AccessMode access, ref size_t matchedRegion) @trusted {
	matchedRegion = fp.pointer.notFound;
	if (pointer is null) {
		recordFault(memory, MemoryFault.nullDereference, "MEM-Access: null pointer dereference");
		return false;
	}
	immutable address = cast(size_t) pointer;
	if (address > size_t.max - byteCount) {
		recordFault(memory, MemoryFault.outOfBounds, "MEM-Access: address range overflows pointer space");
		return false;
	}
	immutable end = address + byteCount;
	immutable below = liveRegionBelow(memory, address);
	if (below != fp.pointer.notFound) {
		const region = &memory.regions[below];
		immutable regionEnd = cast(size_t) region.base + region.size;
		if (region.kind == RegionKind.symbolicTarget) {
			if (address < regionEnd) {
				recordFault(memory, MemoryFault.externComptimeAccess, "I-Extern: cannot read or write external global or function address at comptime");
				return false;
			}
		} else if (end <= regionEnd) {
			if (access == AccessMode.readWrite && (region.kind == RegionKind.staticReadOnly || region.kind == RegionKind.stringLiteral)) {
				recordFault(memory, MemoryFault.writeToReadOnly, region.kind == RegionKind.stringLiteral ? "MEM-String: cannot write through a string literal pointer" : "MEM-Access: cannot write through a read-only static pointer");
				return false;
			}
			matchedRegion = below;
			return true;
		}
	}
	foreach_reverse (ref region; fp.dynarray.slice(memory.regions)) {
		if (region.live) continue;
		immutable base = cast(size_t) region.base;
		if (address >= base && address < base + (region.size == 0 ? 1 : region.size)) {
			if (region.kind == RegionKind.stack)
				recordFault(memory, MemoryFault.danglingStack, "MEM-Comptime: dereferenced pointer to an exited stack frame");
			else
				recordFault(memory, MemoryFault.useAfterFree, "MEM-Heap: dereferenced freed heap memory");
			return false;
		}
	}
	recordFault(memory, MemoryFault.outOfBounds, "MEM-Access: pointer access outside live comptime allocation bounds");
	return false;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Runtime aligned heap supports arbitrary power-of-two alignments and preserves bytes on refusal.
	assert(runtimeAllocate(16, 0) is null, "zero alignment is refused");
	assert(runtimeAllocate(16, 3) is null, "non-power-of-two alignment is refused");
	ubyte* aligned = runtimeAllocate(40, 128);
	assert(aligned !is null, "128-byte aligned allocation succeeds");
	assert((cast(size_t) aligned & 127) == 0, "returned pointer meets 128-byte alignment");
	foreach (i; 0 .. 40) aligned[i] = cast(ubyte) (i + 1);
	const previous = fp.testing.limitAllocations(0);
	immutable refusedGrow = runtimeReallocate(aligned, 128, 128) is null;
	fp.testing.restoreAllocator(previous);
	assert(refusedGrow, "spent budget refuses runtimeReallocate");
	assert(aligned[0] == 1, "refused runtimeReallocate leaves original bytes intact");
	assert(aligned[39] == 40, "refused runtimeReallocate leaves tail byte intact");
	ubyte* grown = runtimeReallocate(aligned, 128, 256);
	assert(grown !is null, "runtimeReallocate succeeds once budget restored");
	assert((cast(size_t) grown & 255) == 0, "resized pointer meets 256-byte alignment");
	assert(grown[39] == 40, "resized block keeps old bytes");
	assert(grown[127] == 0, "newly grown tail starts zeroed");
	runtimeFree(grown);
}

@system unittest {
	// ComptimeMemory catches IL-Memory, MEM-Heap, MEM-Stack, MEM-String, MEM-Static, MEM-Comptime, and MEM-Access.
	ComptimeMemory memory;
	memory.memoryLimit = 1024;
	scope(exit) free(memory);

	const overBudget = heapAllocate(memory, 2048, 8);
	assert(overBudget is null, "allocation over IL-Memory cap is refused");
	assert(memory.lastFault == MemoryFault.outOfMemory, "over-budget allocation records outOfMemory");

	resetFault(memory);
	ubyte* first = heapAllocate(memory, 16, 8);
	ubyte* second = heapAllocate(memory, 16, 8);
	assert(first !is null, "first comptime allocation succeeds");
	assert(second !is null, "second comptime allocation succeeds");
	assert(memory.liveBytes == 32, "liveBytes tracks both allocations");
	assert(checkedStoreScalar(memory, first, 8, 0xCAFE_BABE_1234_5678UL), "in-bounds store succeeds");
	assert(!checkedStoreScalar(memory, first + 12, 8, 0), "straddling out-of-bounds store fails");
	assert(memory.lastFault == MemoryFault.outOfBounds, "straddling store records outOfBounds");

	ptrdiff_t diff = 0;
	assert(checkedDifference(memory, first + 16, first, diff), "one-past-the-end pointer difference succeeds");
	assert(diff == 16, "pointer difference equals allocation size");
	assert(!checkedDifference(memory, second, first, diff), "cross-allocation pointer difference fails");
	assert(memory.lastFault == MemoryFault.unmatchedPointerDifference, "cross-allocation difference records unmatchedPointerDifference");

	assert(!heapFree(memory, first + 4), "freeing interior pointer fails");
	assert(memory.lastFault == MemoryFault.invalidFree, "interior free records invalidFree");
	assert(heapFree(memory, first), "freeing base pointer succeeds");
	ulong value;
	value = 0;
	assert(!checkedLoadScalar(memory, first, 8, value), "reading freed pointer fails");
	assert(memory.lastFault == MemoryFault.useAfterFree, "reading freed pointer records useAfterFree");
	assert(!heapFree(memory, first), "double free fails");
	assert(memory.lastFault == MemoryFault.useAfterFree, "double free records useAfterFree");

	// Read-only strings and static storage reject writes; writable static storage allows them.
	ubyte* text = registerString(memory, "hello");
	assert(text !is null, "registerString succeeds");
	assert(checkedLoadScalar(memory, text, 1, value), "reading string byte succeeds");
	assert(value == 'h', "string literal byte matches");
	assert(!checkedStoreScalar(memory, text, 1, 'H'), "writing string literal fails");
	assert(memory.lastFault == MemoryFault.writeToReadOnly, "writing string records writeToReadOnly");

	ubyte* writableStatic = registerStatic(memory, 99, null, 8, 8, AccessMode.readWrite);
	assert(writableStatic !is null, "registerStatic writable succeeds");
	assert(checkedStoreScalar(memory, writableStatic, 8, 777), "writing mutable static succeeds");
	assert(checkedLoadScalar(memory, writableStatic, 8, value), "reading mutable static succeeds");
	assert(value == 777, "mutable static round-trips value");

	// Stack frames invalidate slots upon exit and stackRestore catches invalid restores.
	enterFrame(memory);
	ubyte* frameSlot = stackAllocate(memory, 8, 8);
	assert(frameSlot !is null, "stackAllocate succeeds inside frame");
	assert(checkedStoreScalar(memory, frameSlot, 8, 1234), "store into live stack slot succeeds");
	assert(!stackRestore(memory, frameSlot), "restoring a fixed stack.allocate slot fails");
	assert(memory.lastFault == MemoryFault.stackUnderflow, "invalid restore records stackUnderflow");
	resetFault(memory);
	ubyte* pushedA = stackPush(memory, 24, 64);
	assert(pushedA !is null, "stackPush succeeds");
	assert((cast(size_t) pushedA & 63) == 0, "stackPush honors 64-byte alignment");
	ubyte* pushedB = stackPush(memory, 16, 16);
	assert(pushedB !is null, "nested stackPush succeeds");
	assert(stackRestore(memory, pushedA), "restoring outer push reclaims nested push too");
	assert(!checkedLoadScalar(memory, pushedB, 8, value), "nested pushed block is invalidated");
	assert(!stackRestore(memory, pushedA), "double restore fails");
	assert(memory.lastFault == MemoryFault.stackUnderflow, "double restore records stackUnderflow");
	exitFrame(memory);
	assert(!checkedLoadScalar(memory, frameSlot, 8, value), "reading exited stack frame slot fails");
	assert(memory.lastFault == MemoryFault.danglingStack, "reading exited frame slot records danglingStack");
	assert(heapFree(memory, second), "freeing second allocation succeeds");
	assert(memory.liveBytes == 0, "all live comptime bytes returned to zero");
	assert(validateInvariants(memory), "final memory invariants hold");
}

@system unittest {
	// Static relocation tracking, invalidation, escape/TLS rejection, freezeStatic, and heapReallocate preservation.
	ComptimeMemory memory;
	scope(exit) free(memory);

	ubyte* slotA = registerStatic(memory, 10, null, 24, 8, AccessMode.readWrite, StaticLocality.global);
	ubyte* slotB = registerStatic(memory, 20, null, 16, 8, AccessMode.readWrite, StaticLocality.global);
	ubyte* tlsSlot = registerStatic(memory, 30, null, 8, 8, AccessMode.readWrite, StaticLocality.threadLocal);
	assert(slotA !is null, "registers global slotA");
	assert(slotB !is null, "registers global slotB");
	assert(tlsSlot !is null, "registers TLS slot");

	immutable symAnchor = registerSymbolicTarget(memory, 40, StaticLocality.global);
	assert(symAnchor != 0, "registers symbolic extern target");
	assert(registerFunctionAddress(memory, 50, 0x5000_0000_0001UL), "registers function handle");

	immutable ptrWidth = size_t.sizeof;
	assert(checkedStoreScalar(memory, slotA, ptrWidth, cast(ulong) cast(size_t) (slotB + 4)), "stores interior static ptr");
	assert(checkedStoreScalar(memory, slotA + ptrWidth, ptrWidth, symAnchor + 8), "stores extern+addend ptr");
	assert(checkedStoreScalar(memory, slotA + ptrWidth * 2, ptrWidth, 0x5000_0000_0001UL), "stores function ptr");
	const relocs = findStaticRelocations(memory, 10);
	assert(relocs.length == 3, "records all three relocations on slotA");
	assert(relocs[0].target == 20, "first reloc targets slotB");
	assert(relocs[0].addend == 4, "first reloc keeps +4 addend");
	assert(relocs[1].target == 40, "second reloc targets extern entity");
	assert(relocs[1].addend == 8, "second reloc keeps +8 addend");
	assert(relocs[2].target == 50, "third reloc targets function entity");

	// Overwriting part of a relocated span with a non-pointer invalidates that relocation.
	assert(checkedStoreScalar(memory, slotA + 1, 1, 0x42), "byte overwrite succeeds");
	assert(findStaticRelocations(memory, 10).length == 2, "overlapping byte write invalidates slot 0 reloc");

	// Escaping stack/heap pointers and TLS pointers into global static slots are rejected.
	enterFrame(memory);
	ubyte* stackPtr = stackAllocate(memory, 8, 8);
	assert(!checkedStoreScalar(memory, slotB, ptrWidth, cast(ulong) cast(size_t) stackPtr), "rejects stack ptr in static");
	assert(memory.lastFault == MemoryFault.escapingPointer, "records escapingPointer for stack");
	exitFrame(memory);
	resetFault(memory);
	assert(!checkedStoreScalar(memory, slotB, ptrWidth, cast(ulong) cast(size_t) tlsSlot), "rejects TLS ptr in global static");
	assert(memory.lastFault == MemoryFault.tlsStaticPointer, "records tlsStaticPointer");

	// Freezing a static slot rejects subsequent writes.
	freezeStatic(memory, 10);
	resetFault(memory);
	assert(!checkedStoreScalar(memory, slotA, 1, 0), "frozen static rejects write");
	assert(memory.lastFault == MemoryFault.writeToReadOnly, "frozen write records writeToReadOnly");

	// Heap blocks preserve tracked relocations across heapReallocate and transfer them via checkedStore.
	resetFault(memory);
	ubyte* heapBuf = heapAllocate(memory, 16, 8);
	assert(checkedStoreScalar(memory, heapBuf, ptrWidth, cast(ulong) cast(size_t) slotB), "stores static ptr in heap");
	ubyte* grown = heapReallocate(memory, heapBuf, 32, 8);
	assert(grown !is null, "heapReallocate grows buffer");
	ComptimeRelocation found;
	assert(findRelocationAt(memory, grown, ptrWidth, found), "relocation survives heapReallocate");
	assert(found.target == 20, "preserved relocation still targets slotB");
	assert(checkedStore(memory, slotB, grown, ptrWidth), "checkedStore transfers relocation into slotB");
	assert(findStaticRelocations(memory, 20).length == 1, "slotB received transferred relocation");
	assert(heapFree(memory, grown), "frees grown heap buffer");
}

@system unittest {
	// The address index answers as a scan of every live region does, through random allocation, release and refusal.
	static size_t scan(ref const ComptimeMemory memory, size_t address) {
		foreach (i, ref region; fp.dynarray.slice(memory.regions))
			if (region.live && address >= cast(size_t) region.base && address < cast(size_t) region.base + region.size) return i;
		return fp.pointer.notFound;
	}
	auto random = fp.algorithms.createRandom(20_261_222);
	ComptimeMemory memory;
	scope(exit) free(memory);
	assert(registerSymbolicTarget(memory, 7) != 0, "symbolic window registers");
	ubyte*[24] blocks;
	enterFrame(memory);
	foreach (step; 0 .. 600) {
		immutable slot = cast(size_t) fp.algorithms.nextRandom(random) % blocks.length;
		if (blocks[slot] is null) {
			immutable refuse = fp.algorithms.nextRandom(random) % 8 == 0;
			immutable before = fp.dynarray.size(memory.regions);
			const previous = fp.testing.limitAllocations(refuse ? 0 : size_t.max);
			blocks[slot] = heapAllocate(memory, 1 + cast(size_t) fp.algorithms.nextRandom(random) % 64, 8);
			fp.testing.restoreAllocator(previous);
			if (blocks[slot] is null) assert(fp.dynarray.size(memory.regions) == before, "a refused allocation adds no region");
		} else {
			assert(heapFree(memory, blocks[slot]), "live block is freed");
			blocks[slot] = null;
		}
		if (step % 50 == 0) assert(stackAllocate(memory, 16, 8) !is null, "stack block allocates");
		assert(validateInvariants(memory), "the index lists the live regions in address order");
		foreach (block; blocks) {
			if (block is null) continue;
			immutable address = cast(size_t) block;
			assert(liveRegionBelow(memory, address) == scan(memory, address), "the index finds the region a scan finds");
			assert(resolvePointerTarget(memory, address).kind == PointerTargetKind.escaping, "a live heap pointer resolves as escaping");
		}
	}
	exitFrame(memory);
	resetFault(memory);
	ubyte* retired = heapAllocate(memory, 8, 8);
	assert(heapFree(memory, retired), "block is freed");
	assert(resolvePointerTarget(memory, cast(size_t) retired).kind == PointerTargetKind.escaping, "a retired heap pointer still resolves as escaping");
	assert(resolvePointerTarget(memory, 12_345).kind == PointerTargetKind.unknown, "a plain integer is no pointer");
}
