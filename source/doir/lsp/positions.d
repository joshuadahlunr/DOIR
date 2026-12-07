/// LSP positions (`roadmap.md` Phase 3): a line and a character offset in the encoding the client and server agreed on, converted to and from the byte offsets the store keeps.
/// Only the line in question is read, through the text's line index (`fp.rope`), so a conversion costs the length of one line, not the file.
///
/// VS Code counts characters in UTF-16 code units; Neovim offers UTF-8, which needs no conversion at all.
///
/// Examples:
/// ---
/// static import fp.rope;
/// auto ropeText = fp.rope.create("ab\ncé😀d\n").get;
/// scope(exit) fp.rope.free(ropeText);
/// assert(offsetOf(ropeText, Encoding.utf16, 1, 4) == 3 + 7); // c, é, the two units of 😀
/// immutable pos = positionOf(ropeText, Encoding.utf16, 10);
/// assert(pos.line == 1);
/// assert(pos.character == 4);
/// ---
module doir.lsp.positions;

static import fp.pointer;
static import fp.rope;
static import fp.string.utf;

@nogc nothrow:


/// How a position's character counts: the bytes of UTF-8, or the code units of UTF-16.
enum Encoding : ubyte { utf8, utf16 }

/// A zero-based line and character position in an LSP encoding.
struct LspPosition {
	size_t line; /// Zero-based line index.
	size_t character; /// Zero-based character offset in the negotiated encoding.
}

private struct LineBounds {
	size_t start;
	size_t end;
}

// Where line `line` of `text` starts and ends, its newline left out; the last line for one past the end.
private LineBounds lineBounds(const fp.rope.Rope text, size_t line) {
	immutable start = fp.rope.lineStart(text, line);
	if (start == fp.pointer.notFound) {
		immutable end = fp.rope.size(text);
		return LineBounds(end, end);
	}
	return LineBounds(start, fp.rope.lineEnd(text, start));
}

// Calls `f(byteOffset, utf16Width)` over `text[start .. end]` until `f` returns false; returns stop offset.
private size_t walk(alias f)(const fp.rope.Rope text, size_t start, size_t end) {
	char[256] chunk;
	size_t at = start;
	while (at < end) {
		immutable chunkSize = end - at < chunk.length ? end - at : chunk.length;
		fp.rope.copy(text, at, at + chunkSize, chunk[0 .. chunkSize]);
		size_t i = 0;
		while (i < chunkSize) {
			immutable size = fp.string.utf.sequenceSize(chunk[i]);
			// A code point split across chunks is read whole from the next one.
			if (i + size > chunkSize && at + chunkSize < end) break;
			if (!f(at + i, fp.string.utf.utf16Units(chunk[i]))) return at + i;
			i += size;
		}
		at += i;
	}
	return end;
}

/// The byte offset in `text` of line `line`, character `character` counted in `encoding`; a character past its line's end is the line's end, and a line past the text's end is the text's end, as LSP asks.
///
/// Params:
///   text = Input `text`.
///   encoding = Input `encoding`.
///   line = Input `line`.
///   character = Input `character`.
///
/// Returns: Result of the operation.
///
/// Examples:
/// ---
/// static import fp.rope;
/// auto ropeText = fp.rope.create("x\nyz\n").get;
/// scope(exit) fp.rope.free(ropeText);
/// assert(offsetOf(ropeText, Encoding.utf8, 1, 1) == 3);
/// assert(offsetOf(ropeText, Encoding.utf8, 1, 9) == 4);
/// assert(offsetOf(ropeText, Encoding.utf8, 7, 0) == 5);
/// ---
size_t offsetOf(const fp.rope.Rope text, Encoding encoding, size_t line, size_t character) {
	immutable bounds = lineBounds(text, line);
	assert(bounds.start <= bounds.end, "a line outside the text");
	assert(bounds.end <= fp.rope.size(text), "a line outside the text");
	if (encoding == Encoding.utf8) return character < bounds.end - bounds.start ? bounds.start + character : bounds.end;
	size_t units = 0;
	immutable at = walk!((at, width) {
		if (units + width > character) return false;
		units += width;
		return true;
	})(text, bounds.start, bounds.end);
	assert(at >= bounds.start, "at >= start");
	assert(at <= bounds.end, "at <= end");
	return at;
}

/// The line and character, counted in `encoding`, of byte `at` of `text`, which may be its length.
///
/// Params:
///   text = Source rope.
///   encoding = Character encoding for the column offset.
///   at = Byte offset within `text`.
///
/// Returns: Zero-based line and character position.
///
/// Examples:
/// ---
/// static import fp.rope;
/// auto ropeText = fp.rope.create("x\né!\n").get;
/// scope(exit) fp.rope.free(ropeText);
/// immutable pos = positionOf(ropeText, Encoding.utf16, 4);
/// assert(pos.line == 1);
/// assert(pos.character == 1);
/// ---
LspPosition positionOf(const fp.rope.Rope text, Encoding encoding, size_t at) {
	assert(at <= fp.rope.size(text), "an offset past the text");
	immutable line = fp.rope.lineOf(text, at);
	immutable start = fp.rope.lineStart(text, line);
	if (encoding == Encoding.utf8) return LspPosition(line, at - start);
	size_t units = 0;
	cast(void) walk!((offset, width) {
		units += width;
		return true;
	})(text, start, at);
	return LspPosition(line, units);
}


/// What `positionOf` remembers of the line it last converted an offset on, and how far into it it has counted, so offsets met in increasing order on one line cost one line lookup and one pass over its bytes, as a response's many ranges do.
/// It holds no memory; reset it to `LineCache.init` before the text it was used on changes.
struct LineCache {
	fp.rope.Rope text; /// The text it describes.
	size_t line = fp.pointer.notFound; /// The line, or `fp.pointer.notFound` for none.
	size_t start; /// The line's first byte.
	size_t next; /// The next line's first byte, or one past the text's end on the last line.
	size_t counted; /// The bytes from `start` whose UTF-16 code units are counted.
	size_t units; /// Those code units.
}

/// Checks structural invariants of `cache`.
///
/// Params:
///   cache = Line cache to inspect.
///
/// Returns: True when `cache` is empty or its line bounds and UTF-16 byte count are consistent.
///
/// Examples:
/// ---
/// LineCache cache;
/// assert(validateInvariants(cache));
/// ---
bool validateInvariants(ref const LineCache cache) {
	if (cache.line == fp.pointer.notFound) return true;
	return cache.start <= cache.next && cache.counted <= cache.next - cache.start;
}

/// The line and character, counted in `encoding`, of byte `at` of `text`, as the plain `positionOf` gives them, reusing and updating what `cache` remembers.
///
/// Params:
///   cache = Per-line cache updated in place.
///   text = Source rope.
///   encoding = Character encoding for the column offset.
///   at = Byte offset within `text`.
///
/// Returns: Zero-based line and character position.
///
/// Examples:
/// ---
/// static import fp.rope;
/// auto ropeText = fp.rope.create("x\né!😀y\n").get;
/// scope(exit) fp.rope.free(ropeText);
/// LineCache cache;
/// immutable first = positionOf(cache, ropeText, Encoding.utf16, 5);
/// assert(first.line == 1);
/// assert(first.character == 2);
/// immutable second = positionOf(cache, ropeText, Encoding.utf16, 9);
/// assert(second.line == 1);
/// assert(second.character == 4);
/// ---
LspPosition positionOf(ref LineCache cache, const fp.rope.Rope text, Encoding encoding, size_t at) {
	assert(at <= fp.rope.size(text), "an offset past the text");
	if (cache.text != text || cache.line == fp.pointer.notFound || at < cache.start || at >= cache.next) {
		// Kept only to compare with the next text, never read through.
		cache = LineCache(cast(fp.rope.Rope) text, fp.rope.lineOf(text, at));
		cache.start = fp.rope.lineStart(text, cache.line);
		immutable following = fp.rope.lineStart(text, cache.line + 1);
		cache.next = following == fp.pointer.notFound ? fp.rope.size(text) + 1 : following;
	}
	if (encoding == Encoding.utf8) return LspPosition(cache.line, at - cache.start);
	if (cache.start + cache.counted > at) cache.counted = cache.units = 0;
	size_t units = cache.units;
	cast(void) walk!((offset, width) {
		units += width;
		return true;
	})(text, cache.start + cache.counted, at);
	cache.counted = at - cache.start;
	cache.units = units;
	return LspPosition(cache.line, units);
}


@system unittest { // utf-8 and utf-16 positions round-trip on lines with multi-byte and astral characters, and clamp past a line's end
	auto ropeText = fp.rope.create("aé\r\n😀x\nlast").get;
	scope(exit) fp.rope.free(ropeText);
	foreach (encoding; [Encoding.utf8, Encoding.utf16])
		foreach (at; [0, 1, 3, 5, 9, 10, 11, 15]) {
			immutable pos = positionOf(ropeText, encoding, at);
			assert(offsetOf(ropeText, encoding, pos.line, pos.character) == at, "offset round-trips through positionOf");
		}
	immutable pos = positionOf(ropeText, Encoding.utf16, 10);
	assert(pos.line == 1, "pos.line == 1");
	assert(pos.character == 3, "pos.character == 3");
	assert(offsetOf(ropeText, Encoding.utf16, 1, 1) == 5, "offsetOf(t, Encoding.utf16, 1, 1) == 5"); // inside the surrogate pair: the character's start
	assert(offsetOf(ropeText, Encoding.utf16, 0, 99) == 3, "offsetOf(t, Encoding.utf16, 0, 99) == 3"); // the line's end, before its \r\n
	assert(offsetOf(ropeText, Encoding.utf8, 2, 4) == 15, "offsetOf(t, Encoding.utf8, 2, 4) == 15");
	assert(offsetOf(ropeText, Encoding.utf8, 9, 0) == 15, "offsetOf(t, Encoding.utf8, 9, 0) == 15");
	// The cache gives what a plain conversion does, met in either order.
	static immutable size_t[9] offsets = [0, 1, 3, 5, 9, 10, 11, 13, 15];
	foreach (encoding; [Encoding.utf8, Encoding.utf16])
		foreach (backwards; [false, true]) {
			LineCache cache;
			foreach (i; 0 .. offsets.length) {
				immutable at = offsets[backwards ? $ - 1 - i : i];
				immutable plain = positionOf(ropeText, encoding, at);
				immutable cached = positionOf(cache, ropeText, encoding, at);
				assert(plain.line == cached.line, "plain.line == cached.line");
				assert(plain.character == cached.character, "plain.character == cached.character");
			}
		}
}
