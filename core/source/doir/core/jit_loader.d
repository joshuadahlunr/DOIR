/// In-memory W^X native image loader for `PlacedObject` (`jit_load_memory`, `roadmap.md` Phase 12).
/// Maps placed sections contiguously via `fp.pointer.allocatePages` preserving exact relative section addresses, resolves imported symbols through `fp.io.library` or an optional host callback into page-separated GOT slots and indirect jump trampolines, patches unresolved relocations, and seals code pages RX (`protectPagesExecutable`) and read-only pages R (`protectPagesReadOnly`) with zero RWX mappings.
///
/// Examples:
/// ---
/// LoadedImage image;
/// scope(exit) free(image);
/// assert(validateInvariants(image));
/// assert(findSymbol(image, "missing") is null);
/// ---
module doir.core.jit_loader;

static import doir.core.emission;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.io.library;
static import fp.pointer;
static import fp.string;

@nogc nothrow:


// --- public types and constants ----------------------------------------------

/// Maximum total virtual span mapped for one in-memory JIT image (256 MiB).
enum size_t maxImageBytes = 256 * 1024 * 1024;

/// Optional host symbol resolver invoked before `fp.io.library` when binding `PlacedSymbol.isImported` entries.
alias HostSymbolResolver = void* function(void* context, const(char)[] libraryPath, const(char)[] symbolName) @nogc nothrow;

/// Optional callback invoked during `loadImage` to patch target-defined relocations (`kind >= 64`) directly into mapped writable JIT section bytes via `compiler_impl.apply_relocation` (`O-Fixup`).
alias TargetRelocationHook = bool function(
	void* context,
	size_t sectionHandle,
	ulong offset,
	ulong kind,
	ulong targetAddress,
	ulong placeAddress,
	long addend,
	ubyte* sectionData,
	size_t sectionSize,
) @nogc nothrow;

/// One defined symbol mapped inside a `LoadedImage`.
struct LoadedSymbol {
	mixin ecrs.relation.Relates!"entity";
	fp.string.String name; /// ABI symbol name; owned.
	void* address = null; /// Runtime address inside `LoadedImage.base`.
}

/// One dynamic shared library opened while binding imports for a `LoadedImage`.
struct LoadedLibrary {
	fp.string.String path; /// Library loader path (empty for current executable); owned.
	fp.io.library.Library* handle = null; /// Borrowed OS handle closed by `free`.
}

/// Page-backed in-memory native executable image loaded from a `doir.core.emission.PlacedObject`; owned, freed by `free`.
struct LoadedImage {
	void* base = null; /// Contiguous page-aligned mapping allocated via `fp.pointer.allocatePages`; owned.
	size_t mappedBytes = 0; /// Total mapped byte length passed to `fp.pointer.freePages`.
	void* entryAddress = null; /// Runtime address of `PlacedObject.entry`, or null if absent.
	fp.dynarray.DynamicArray!LoadedSymbol symbols; /// Defined symbols mapped in this image; owned.
	fp.dynarray.DynamicArray!LoadedLibrary libraries; /// Dynamic libraries kept open for the lifetime of this image; owned.
	bool ok = false; /// True once loading, relocation, and W^X sealing succeeded.
}


// --- invariants and lifecycle ------------------------------------------------

/// Checks structural invariants of `image`.
///
/// Params:
///   image = Loaded image to verify.
///
/// Returns: True when `image` satisfies all ownership and alignment invariants.
/// Examples:
/// ---
/// LoadedImage image;
/// assert(validateInvariants(image));
/// ---
bool validateInvariants(ref const LoadedImage image) @trusted {
	if (image.base is null) return image.mappedBytes == 0 && !image.ok && image.entryAddress is null;
	if (image.mappedBytes == 0) return false;
	immutable page = fp.pointer.pageSize();
	if (page != 0 && ((cast(size_t) image.base % page) != 0 || (image.mappedBytes % page) != 0)) return false;
	if (image.entryAddress !is null && !addressWithin(image, image.entryAddress)) return false;
	foreach (ref symbol; fp.dynarray.slice(image.symbols))
		if (symbol.address !is null && !addressWithin(image, symbol.address)) return false;
	return true;
}

/// Releases mapped OS pages, symbol tables, and dynamic library handles owned by `image`.
///
/// Params:
///   image = Loaded image to release.
/// Examples:
/// ---
/// LoadedImage image;
/// free(image);
/// assert(image.base is null);
/// ---
void free(ref LoadedImage image) @trusted {
	assert(validateInvariants(image), "freeing an inconsistent LoadedImage");
	foreach (ref symbol; fp.dynarray.slice(image.symbols)) fp.string.free(symbol.name);
	fp.dynarray.free(image.symbols);
	foreach (ref library; fp.dynarray.slice(image.libraries)) {
		fp.string.free(library.path);
		if (library.handle !is null) fp.io.library.close(library.handle);
	}
	fp.dynarray.free(image.libraries);
	if (image.base !is null) cast(void) fp.pointer.freePages(image.base, image.mappedBytes);
	image = LoadedImage.init;
}

/// Looks up a defined symbol in `image` by exact ABI `name`, or returns null if absent.
///
/// Params:
///   image = Loaded image.
///   name = Exact ABI symbol name.
///
/// Returns: Runtime address of `name`, or null.
/// Examples:
/// ---
/// LoadedImage image;
/// assert(findSymbol(image, "main") is null);
/// ---
void* findSymbol(ref const LoadedImage image, const(char)[] name) @trusted {
	assert(validateInvariants(image), "searching an inconsistent LoadedImage");
	foreach (ref symbol; fp.dynarray.slice(image.symbols))
		if (fp.string.slice(symbol.name) == name) return cast(void*) symbol.address;
	return null;
}

/// Looks up a defined symbol in `image` by its DOIR entity id, or returns null if absent.
///
/// Params:
///   image = Loaded image.
///   entity = Symbol entity id from `PlacedSymbol.entity`.
///
/// Returns: Runtime address of `entity`, or null.
/// Examples:
/// ---
/// static import ecrs.registry;
/// LoadedImage image;
/// assert(findSymbolByEntity(image, ecrs.registry.invalidEntity) is null);
/// ---
void* findSymbolByEntity(ref const LoadedImage image, ecrs.registry.EntityId entity) @trusted {
	assert(validateInvariants(image), "searching an inconsistent LoadedImage");
	foreach (ref symbol; fp.dynarray.slice(image.symbols))
		if (symbol.entity == entity) return cast(void*) symbol.address;
	return null;
}


// --- image loading -----------------------------------------------------------

/// Maps `placed` into page-backed host memory with strict W^X permissions, resolves imported symbols, and patches remaining relocations.
/// Returns false on unsupported hosts (such as WASI), unresolved imports, W^X section overlap, or allocation refusal, leaving `image` clean.
///
/// Params:
///   placed = Finished placed object from `doir.core.emission.placeSections`.
///   image = Receives the loaded executable image (previous contents are freed).
///   resolver = Optional host symbol resolver called before `fp.io.library`.
///   resolverContext = Opaque context pointer passed to `resolver`.
///   targetRelocHook = Optional callback invoking `compiler_impl.apply_relocation` for unresolved target-defined relocations (`kind >= 64`).
///   targetRelocContext = Opaque context pointer passed to `targetRelocHook`.
///
/// Returns: True if `image` is ready to execute, false on failure.
/// Examples:
/// ---
/// static import doir.core.emission;
/// doir.core.emission.PlacedObject empty;
/// LoadedImage image;
/// scope(exit) free(image);
/// assert(!loadImage(empty, image));
/// ---
bool loadImage(ref const doir.core.emission.PlacedObject placed, ref LoadedImage image, HostSymbolResolver resolver = null, void* resolverContext = null, TargetRelocationHook targetRelocHook = null, void* targetRelocContext = null) @trusted {
	free(image);
	static if (!fp.pointer.executableMemorySupported) {
		return false;
	} else {
		ImageLayout layout;
		if (!computeLayout(placed, layout)) return false;

		image.base = fp.pointer.allocatePages(layout.totalBytes, image.mappedBytes);
		if (image.base is null) return false;

		fp.dynarray.DynamicArray!ImportBinding imports;
		scope(exit) fp.dynarray.free(imports);
		if (!copySections(placed, layout, image)
			|| !bindImports(placed, layout, image, resolver, resolverContext, imports)
			|| !patchRelocations(placed, layout, image, fp.dynarray.slice(imports), targetRelocHook, targetRelocContext)
			|| !recordDefinedSymbols(placed, layout, image)
			|| !sealPages(placed, layout, image)) {
			free(image);
			return false;
		}
		image.ok = true;
		assert(validateInvariants(image), "loaded image satisfies all invariants");
		return true;
	}
}


// --- internal layout, binding, relocation, and W^X helpers -------------------

private struct ImageLayout {
	size_t pageSize = 4096;
	ulong baseAddress = 0;
	size_t sectionsEnd = 0;
	size_t importCount = 0;
	size_t stubOffset = 0;
	size_t stubBytes = 0;
	size_t gotOffset = 0;
	size_t gotBytes = 0;
	size_t totalBytes = 0;
}

private struct ImportBinding {
	ecrs.registry.EntityId entity = ecrs.registry.invalidEntity;
	void* resolvedAddress = null;
	void* stubAddress = null;
	void* gotAddress = null;
}

private enum ubyte pageExec = 1;
private enum ubyte pageWrite = 2;
private enum ubyte pageRead = 4;

private bool addressWithin(ref const LoadedImage image, const(void)* pointer) @trusted {
	immutable start = cast(size_t) image.base;
	immutable target = cast(size_t) pointer;
	return target >= start && target < start + image.mappedBytes;
}

private ulong alignDown(ulong value, ulong alignment) {
	return value - (value % alignment);
}

private size_t alignUp(size_t value, size_t alignment) {
	if (value == 0) return 0;
	return ((value - 1) / alignment + 1) * alignment;
}

private ulong placedSectionSize(ref const doir.core.emission.PlacedSection section) {
	return (section.flags & doir.core.emission.SectionFlags.zeroFilled) != 0
		? section.reserved : fp.dynarray.size(section.bytes);
}

private bool computeLayout(ref const doir.core.emission.PlacedObject placed, ref ImageLayout layout) {
	const sections = fp.dynarray.slice(placed.sections);
	if (sections.length == 0) return false;
	immutable page = fp.pointer.pageSize();
	if (page == 0) return false;
	bool hasAny = false;
	ulong minAddress = ulong.max;
	ulong maxEnd = 0;
	foreach (ref section; sections) {
		immutable length = placedSectionSize(section);
		if (length == 0) continue;
		hasAny = true;
		if (section.address < minAddress) minAddress = section.address;
		if (section.address > ulong.max - length) return false;
		immutable endAddress = section.address + length;
		if (endAddress > maxEnd) maxEnd = endAddress;
	}
	if (!hasAny) return false;
	immutable baseAddress = alignDown(minAddress, page);
	immutable span = maxEnd - baseAddress;
	if (span > maxImageBytes) return false;

	size_t importCount = 0;
	foreach (ref symbol; fp.dynarray.slice(placed.symbols))
		if (symbol.isImported) ++importCount;

	immutable sectionsEnd = alignUp(cast(size_t) span, page);
	immutable stubBytes = importCount > 0 ? alignUp(importCount * 16, page) : 0;
	immutable gotBytes = importCount > 0 ? alignUp(importCount * 8, page) : 0;
	immutable totalBytes = sectionsEnd + stubBytes + gotBytes;
	if (totalBytes == 0 || totalBytes > maxImageBytes) return false;

	layout = ImageLayout(page, baseAddress, sectionsEnd, importCount, sectionsEnd, stubBytes, sectionsEnd + stubBytes, gotBytes, totalBytes);
	return true;
}

private bool copySections(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref LoadedImage image) @trusted {
	auto destinationBase = cast(ubyte*) image.base;
	foreach (ref section; fp.dynarray.slice(placed.sections)) {
		if ((section.flags & doir.core.emission.SectionFlags.zeroFilled) != 0) continue;
		const source = fp.dynarray.slice(section.bytes);
		if (source.length == 0) continue;
		immutable offset = cast(size_t) (section.address - layout.baseAddress);
		if (offset + source.length > image.mappedBytes) return false;
		foreach (index, byteValue; source)
			destinationBase[offset + index] = byteValue;
	}
	return true;
}

private bool bindImports(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref LoadedImage image, HostSymbolResolver resolver, void* resolverContext, ref fp.dynarray.DynamicArray!ImportBinding bindings) @trusted {
	auto base = cast(ubyte*) image.base;
	size_t slotIndex = 0;
	foreach (ref symbol; fp.dynarray.slice(placed.symbols)) {
		if (!symbol.isImported) continue;
		const libraryPath = fp.string.slice(symbol.libraryPath);
		const symbolName = fp.string.slice(symbol.name);
		void* resolved = resolver !is null ? resolver(resolverContext, libraryPath, symbolName) : null;
		if (resolved is null) resolved = resolveViaLibrary(image, libraryPath, symbolName);
		if (resolved is null) return false;

		immutable gotEntryOffset = layout.gotOffset + slotIndex * 8;
		immutable stubEntryOffset = layout.stubOffset + slotIndex * 16;
		writeLittleEndian64(base + gotEntryOffset, cast(ulong) cast(size_t) resolved);
		if (!emitImportStub(base + stubEntryOffset, stubEntryOffset, gotEntryOffset)) return false;
		if (!fp.dynarray.pushBack(bindings, ImportBinding(symbol.entity, resolved, base + stubEntryOffset, base + gotEntryOffset)))
			return false;
		++slotIndex;
	}
	return true;
}

private void* resolveViaLibrary(ref LoadedImage image, const(char)[] libraryPath, const(char)[] symbolName) @trusted {
	if (symbolName.length == 0) return null;
	fp.io.library.Library* handle = findOpenedLibrary(image, libraryPath);
	if (handle is null) {
		handle = libraryPath.length == 0 ? fp.io.library.loadCurrentExecutable() : fp.io.library.loadShared(libraryPath);
		if (handle is null) return null;
		auto ownedPath = fp.string.clone(libraryPath);
		if (ownedPath.isNull && libraryPath.length > 0) {
			fp.io.library.close(handle);
			return null;
		}
		if (!fp.dynarray.pushBack(image.libraries, LoadedLibrary(ownedPath.isNull ? fp.string.String.init : ownedPath.get, handle))) {
			if (!ownedPath.isNull) fp.string.free(ownedPath.get);
			fp.io.library.close(handle);
			return null;
		}
	}
	auto cName = fp.string.clone(symbolName);
	if (cName.isNull) return null;
	scope(exit) fp.string.free(cName.get);
	if (!fp.string.append(cName.get, '\0')) return null;
	return fp.io.library.lookup(fp.string.slice(cName.get).ptr, handle);
}

private fp.io.library.Library* findOpenedLibrary(ref const LoadedImage image, const(char)[] path) {
	foreach (ref library; fp.dynarray.slice(image.libraries))
		if (fp.string.slice(library.path) == path) return cast(fp.io.library.Library*) library.handle;
	return null;
}

private bool emitImportStub(ubyte* destination, size_t stubOffset, size_t gotOffset) @trusted {
	version(X86_64) {
		// `jmp qword ptr [rip + disp32]` (6 bytes: FF 25 <rel32>).
		immutable long displacement = cast(long) gotOffset - cast(long) (stubOffset + 6);
		if (displacement < int.min || displacement > int.max) return false;
		destination[0] = 0xFF;
		destination[1] = 0x25;
		writeLittleEndian32(destination + 2, cast(uint) cast(int) displacement);
		return true;
	} else {
		return false;
	}
}

private bool patchRelocations(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref LoadedImage image, const(ImportBinding)[] imports, TargetRelocationHook targetRelocHook, void* targetRelocContext) @trusted {
	auto base = cast(ubyte*) image.base;
	foreach (ref relocation; fp.dynarray.slice(placed.relocations)) {
		const section = findPlacedSection(placed, relocation.section);
		if (section is null) return false;
		immutable sectionOffset = cast(size_t) (section.address - layout.baseAddress);
		immutable sectionSize = cast(size_t) placedSectionSize(*section);
		immutable patchOffset = sectionOffset + cast(size_t) relocation.offset;
		immutable patchAddress = cast(ulong) cast(size_t) (base + patchOffset);

		immutable inCodeSection = (section.flags & doir.core.emission.SectionFlags.executable) != 0;
		ulong targetAddress = 0;
		if (!resolveRelocationTarget(placed, layout, image, imports, relocation, inCodeSection, targetAddress))
			return false;
		if (cast(ulong) relocation.kind >= doir.core.emission.firstTargetRelocationKind) {
			if (targetRelocHook is null || relocation.offset > sectionSize || sectionOffset + sectionSize > image.mappedBytes)
				return false;
			if (!targetRelocHook(targetRelocContext, relocation.section, relocation.offset, cast(ulong) relocation.kind, targetAddress, patchAddress, relocation.addend, base + sectionOffset, sectionSize))
				return false;
			continue;
		}
		immutable width = relocation.kind == doir.core.emission.RelocationKind.absolute64 ? 8 : 4;
		if (patchOffset + width > image.mappedBytes) return false;
		final switch (relocation.kind) {
			case doir.core.emission.RelocationKind.absolute64:
				writeLittleEndian64(base + patchOffset, cast(ulong) (cast(long) targetAddress + relocation.addend));
				break;
			case doir.core.emission.RelocationKind.absolute32:
				immutable long absoluteValue = cast(long) targetAddress + relocation.addend;
				if (absoluteValue < 0 || absoluteValue > uint.max) return false;
				writeLittleEndian32(base + patchOffset, cast(uint) absoluteValue);
				break;
			case doir.core.emission.RelocationKind.pcRelative32, doir.core.emission.RelocationKind.gotPcRelative32:
				immutable long delta = cast(long) targetAddress - cast(long) patchAddress + relocation.addend;
				if (delta < int.min || delta > int.max) return false;
				writeLittleEndian32(base + patchOffset, cast(uint) cast(int) delta);
				break;
			case doir.core.emission.RelocationKind.threadLocalOffset32, doir.core.emission.RelocationKind.threadLocalIndirectOffset32:
				return false;
		}
	}
	return true;
}

private bool resolveRelocationTarget(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref const LoadedImage image, const(ImportBinding)[] imports, ref const doir.core.emission.Relocation relocation, bool inCodeSection, ref ulong targetAddress) @trusted {
	foreach (ref item; imports) {
		if (item.entity != relocation.target) continue;
		immutable useStub = relocation.kind == doir.core.emission.RelocationKind.pcRelative32
			|| (cast(ulong) relocation.kind >= doir.core.emission.firstTargetRelocationKind && inCodeSection);
		const(void)* pointer = item.resolvedAddress;
		if (relocation.kind == doir.core.emission.RelocationKind.gotPcRelative32)
			pointer = item.gotAddress;
		else if (useStub)
			pointer = item.stubAddress;
		targetAddress = cast(ulong) cast(size_t) pointer;
		return true;
	}
	foreach (ref symbol; fp.dynarray.slice(placed.symbols)) {
		if (symbol.isImported || symbol.entity != relocation.target) continue;
		const section = findPlacedSection(placed, symbol.section);
		if (section is null) return false;
		immutable offset = cast(size_t) (section.address - layout.baseAddress + symbol.offset);
		targetAddress = cast(ulong) cast(size_t) (cast(const(ubyte)*) image.base + offset);
		return true;
	}
	return false;
}

private const(doir.core.emission.PlacedSection)* findPlacedSection(ref const doir.core.emission.PlacedObject placed, size_t handle) {
	foreach (ref section; fp.dynarray.slice(placed.sections))
		if (section.section == handle) return &section;
	return null;
}

private bool recordDefinedSymbols(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref LoadedImage image) @trusted {
	auto base = cast(ubyte*) image.base;
	foreach (ref symbol; fp.dynarray.slice(placed.symbols)) {
		if (symbol.isImported) continue;
		const section = findPlacedSection(placed, symbol.section);
		if (section is null) continue;
		immutable offset = cast(size_t) (section.address - layout.baseAddress + symbol.offset);
		if (offset >= image.mappedBytes) return false;
		void* address = base + offset;
		if (symbol.entity == placed.entry) image.entryAddress = address;
		const nameSlice = fp.string.slice(symbol.name);
		auto ownedName = fp.string.clone(nameSlice);
		if (ownedName.isNull && nameSlice.length > 0) return false;
		auto entry = LoadedSymbol([symbol.entity], ownedName.isNull ? fp.string.String.init : ownedName.get, address);
		if (!fp.dynarray.pushBack(image.symbols, entry)) {
			fp.string.free(entry.name);
			return false;
		}
	}
	return true;
}

private bool sealPages(ref const doir.core.emission.PlacedObject placed, ref const ImageLayout layout, ref LoadedImage image) @trusted {
	immutable pageCount = layout.sectionsEnd / layout.pageSize;
	fp.dynarray.DynamicArray!ubyte perms;
	scope(exit) fp.dynarray.free(perms);
	if (pageCount > 0 && fp.dynarray.resize(perms, pageCount) is null) return false;
	auto pagePerms = fp.dynarray.slice(perms);
	foreach (ref slot; pagePerms) slot = 0;

	foreach (ref section; fp.dynarray.slice(placed.sections)) {
		immutable length = placedSectionSize(section);
		if (length == 0) continue;
		immutable startOffset = cast(size_t) (section.address - layout.baseAddress);
		immutable firstPage = startOffset / layout.pageSize;
		immutable lastPage = (startOffset + length - 1) / layout.pageSize;
		ubyte bit = pageRead;
		if ((section.flags & doir.core.emission.SectionFlags.executable) != 0) bit |= pageExec;
		if ((section.flags & doir.core.emission.SectionFlags.writable) != 0) bit |= pageWrite;
		foreach (pageIndex; firstPage .. lastPage + 1)
			if (pageIndex < pagePerms.length) pagePerms[cast(size_t) pageIndex] |= bit;
	}

	auto base = cast(ubyte*) image.base;
	foreach (pageIndex, mask; pagePerms) {
		if ((mask & pageExec) != 0 && (mask & pageWrite) != 0) return false; // Strict W^X: reject RWX overlap.
		auto pageBase = base + pageIndex * layout.pageSize;
		if ((mask & pageExec) != 0) {
			if (!fp.pointer.protectPagesExecutable(pageBase, layout.pageSize)) return false;
		} else if (mask == pageRead) {
			if (!fp.pointer.protectPagesReadOnly(pageBase, layout.pageSize)) return false;
		}
	}
	if (layout.stubBytes > 0) {
		if (!fp.pointer.protectPagesExecutable(base + layout.stubOffset, layout.stubBytes))
			return false;
	}
	return true;
}

private void writeLittleEndian32(ubyte* destination, uint value) @trusted {
	destination[0] = cast(ubyte) (value & 0xFF);
	destination[1] = cast(ubyte) ((value >> 8) & 0xFF);
	destination[2] = cast(ubyte) ((value >> 16) & 0xFF);
	destination[3] = cast(ubyte) ((value >> 24) & 0xFF);
}

private void writeLittleEndian64(ubyte* destination, ulong value) @trusted {
	foreach (index; 0 .. 8)
		destination[index] = cast(ubyte) ((value >> (index * 8)) & 0xFF);
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	private extern(C) ulong testHostAddThree(ulong input) @nogc nothrow {
		return input + 3;
	}

	private void* testHostResolver(void*, const(char)[], const(char)[] symbolName) @nogc nothrow {
		if (symbolName == "host_add_three") return cast(void*) &testHostAddThree;
		return null;
	}
}

@system unittest { // W^X in-memory image loading: RX code, R-only rodata, RW data, and GOT+trampoline import call on x86-64
	version(Posix) version(X86_64) {
		static if (fp.pointer.executableMemorySupported) {
			doir.core.emission.PlacedObject placed;
			scope(exit) doir.core.emission.free(placed);
			placed.entry = ecrs.registry.EntityId(10);
			placed.ok = true;

			immutable page = fp.pointer.pageSize();
			doir.core.emission.PlacedSection codeSec;
			codeSec.section = 0;
			codeSec.address = 0;
			codeSec.flags = doir.core.emission.SectionFlags.executable;
			codeSec.alignment = page;
			// Loads rodata + data via RIP-relative addressing, calls `host_add_three` via GOT stub, and returns the sum.
			immutable int roDisp = cast(int) (page - 11);
			immutable int dataDisp = cast(int) (2 * page - 18);
			ubyte[28] codeBytes = [
				0x48, 0x83, 0xEC, 0x08,
				0x48, 0x8B, 0x3D, cast(ubyte) (roDisp & 0xFF), cast(ubyte) ((roDisp >> 8) & 0xFF), cast(ubyte) ((roDisp >> 16) & 0xFF), cast(ubyte) ((roDisp >> 24) & 0xFF),
				0x48, 0x03, 0x3D, cast(ubyte) (dataDisp & 0xFF), cast(ubyte) ((dataDisp >> 8) & 0xFF), cast(ubyte) ((dataDisp >> 16) & 0xFF), cast(ubyte) ((dataDisp >> 24) & 0xFF),
				0xE8, 0x00, 0x00, 0x00, 0x00,
				0x48, 0x83, 0xC4, 0x08,
				0xC3,
			];
			assert(fp.dynarray.concatenate(codeSec.bytes, codeBytes[]), "append code bytes");

			doir.core.emission.PlacedSection roSec;
			roSec.section = 1;
			roSec.address = page;
			roSec.flags = 0;
			roSec.alignment = page;
			ubyte[8] roBytes = [10, 0, 0, 0, 0, 0, 0, 0];
			assert(fp.dynarray.concatenate(roSec.bytes, roBytes[]), "append rodata bytes");

			doir.core.emission.PlacedSection dataSec;
			dataSec.section = 2;
			dataSec.address = 2 * page;
			dataSec.flags = doir.core.emission.SectionFlags.writable;
			dataSec.alignment = page;
			ubyte[8] dataBytes = [29, 0, 0, 0, 0, 0, 0, 0];
			assert(fp.dynarray.concatenate(dataSec.bytes, dataBytes[]), "append data bytes");

			assert(fp.dynarray.pushBack(placed.sections, codeSec), "push code section");
			assert(fp.dynarray.pushBack(placed.sections, roSec), "push rodata section");
			assert(fp.dynarray.pushBack(placed.sections, dataSec), "push data section");

			doir.core.emission.PlacedSymbol entrySym;
			entrySym.entity = ecrs.registry.EntityId(10);
			entrySym.name = fp.string.clone("entry").get;
			entrySym.section = 0;
			entrySym.offset = 0;
			assert(fp.dynarray.pushBack(placed.symbols, entrySym), "push entry symbol");

			doir.core.emission.PlacedSymbol importSym;
			importSym.entity = ecrs.registry.EntityId(20);
			importSym.name = fp.string.clone("host_add_three").get;
			importSym.isImported = true;
			assert(fp.dynarray.pushBack(placed.symbols, importSym), "push imported symbol");

			doir.core.emission.Relocation callReloc;
			callReloc.site = ecrs.registry.EntityId(10);
			callReloc.target = ecrs.registry.EntityId(20);
			callReloc.section = 0;
			callReloc.offset = 19;
			callReloc.kind = doir.core.emission.RelocationKind.pcRelative32;
			callReloc.addend = -4;
			assert(fp.dynarray.pushBack(placed.relocations, callReloc), "push import call relocation");

			LoadedImage image;
			scope(exit) free(image);
			assert(loadImage(placed, image, &testHostResolver), "loads placed image into W^X pages");
			assert(image.ok, "image marked ok");
			assert(validateInvariants(image), "image invariants hold");
			assert(findSymbol(image, "entry") is image.entryAddress, "findSymbol locates entry");
			assert(findSymbolByEntity(image, ecrs.registry.EntityId(10)) is image.entryAddress, "findSymbolByEntity locates entry");

			alias EntryFn = extern(C) ulong function() @nogc nothrow;
			auto entryFn = cast(EntryFn) image.entryAddress;
			assert(entryFn() == 42, "10 (rodata) + 29 (data) + 3 (imported host callback) == 42");

			// Wave B: target-defined relocation kind >= 64 resolved via targetRelocHook directly into writable JIT memory before W^X sealing.
			placed.relocations[0].kind = cast(doir.core.emission.RelocationKind) 64;
			static bool customJitReloc(void*, size_t, ulong offset, ulong kind, ulong targetAddress, ulong placeAddress, long addend, ubyte* sectionData, size_t sectionSize) @trusted {
				if (kind != 64 || offset + 4 > sectionSize) return false;
				immutable long delta = cast(long) targetAddress - cast(long) placeAddress + addend;
				if (delta < int.min || delta > int.max) return false;
				writeLittleEndian32(sectionData + cast(size_t) offset, cast(uint) cast(int) delta);
				return true;
			}
			LoadedImage customImage;
			scope(exit) free(customImage);
			assert(!loadImage(placed, customImage, &testHostResolver), "unresolved kind 64 fails without targetRelocHook");
			assert(loadImage(placed, customImage, &testHostResolver, null, &customJitReloc, null), "kind 64 loads via targetRelocHook");
			auto customEntry = cast(EntryFn) customImage.entryAddress;
			assert(customEntry() == 42, "JIT code patched by kind 64 hook executes cleanly under W^X");
		}
	}
}
