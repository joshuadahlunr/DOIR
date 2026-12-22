/// Where a parsed entity's text is: its `SourceSpan`, relative to its parent's start, added up the `Parent` chain to the root block it is in, whose span starts at its file's start.
/// Absolute locations are never stored; a diagnostic derives one when it is reported (`roadmap.md` Phase 2).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// static import doir.core.components.source;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable root = ecrs.context.addEntity(store), e = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, 12);
/// ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, e).parent = root;
/// *ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, e) = doir.core.components.source.SourceSpan(6, 5);
/// assert(rootRange(store, e).get.start == 6);
/// assert(rootRange(store, e).get.root == root);
/// ---
module doir.core.locations;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.limits;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import std.typecons;

@nogc nothrow:

/// The bytes of an entity's text, offsets from the start of the file its `root` block spans.
struct RootBytes {
	mixin ecrs.relation.Relates!"root";
	size_t start; /// The first byte.
	size_t end; /// The byte after the last.
}

/// How many parents a span chain may climb: every block and function type `IL-Nest` allows, a declaration's parts and the root.
enum size_t maxClimb = 2 * doir.core.limits.maxNesting + 2;

/// The bytes of `e`'s text, found by adding the spans up its `Parent` chain to the root block, the first entity with no `Parent`.
/// A declaration a paste moved climbs to the root of the file it was pasted from instead (`I-Paste`).
/// Returns null if `e` or an entity on the chain has no `SourceSpan`, as one a semantic rule made has not, or if the chain is longer than `maxClimb`, which no parse builds.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///
/// Returns: The computed value, or an empty `Nullable` if unavailable.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(rootRange(store, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!RootBytes rootRange(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	const own = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(store, entity);
	if (own is null) return typeof(return).init;
	size_t start = own.offset;
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. maxClimb) {
		const pasted = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(store, at);
		const parent = pasted is null ? ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, at) : null;
		if (pasted is null && parent is null) {
			RootBytes bytes;
			bytes.root = at;
			bytes.start = start;
			bytes.end = bytes.start + own.length;
			return typeof(return)(bytes);
		}
		at = pasted is null ? parent.parent : pasted.root;
		const span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(store, at);
		if (span is null) return typeof(return).init;
		start += span.offset;
	}
	return typeof(return).init;
}

/// Resolves `e`'s location as a `diagnose.Location` (`LineColumnRange`), honoring any `SourceAnnotation` (`AT-Source`) before deriving line and column from `rootRange` and `text`.
/// Returns an empty `Nullable` if `e` has neither a `SourceAnnotation` nor a `rootRange` within `text`.
///
/// Params:
///   store = store holding `entity`'s spans and annotations
///   entity = entity to locate
///   file = display path for the file `text` came from
///   text = source text of `file`
/// Returns: resolved `diagnose.Location`, or an empty `Nullable` when `e` has no location.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.source;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable root = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, 5);
/// const loc = locationOf(store, root, "a.doir", "x : T").get;
/// assert(loc.lineColumn.start.line == 1);
/// assert(loc.lineColumn.end.column == 6);
/// ---
std.typecons.Nullable!(diagnose.Location) locationOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, const(char)[] file, const(char)[] text) {
	if (auto annotated = ecrs.context.findComponent!(doir.core.components.source.SourceAnnotation)(store, entity))
		return typeof(return)(diagnose.Location(annotated.location));
	auto found = rootRange(store, entity);
	if (found.isNull || found.get.end > text.length) return typeof(return).init;
	return typeof(return)(diagnose.resolve(diagnose.Location(diagnose.ByteRange(file, found.get.start, found.get.end)), text));
}

/// Appends one monotonic `OriginSpan` to `map`, coalescing adjacent contiguous spans from the same source site.
///
/// Params:
///   map = Target origin map.
///   span = Half-open preprocessed-to-source span to append.
///
/// Returns: True on success, or false on allocation refusal.
///
/// Examples:
/// ---
/// static import doir.core.components.source;
/// static import ecrs.registry;
/// doir.core.components.source.OriginMap map;
/// scope(exit) map.finalize();
/// assert(appendOriginSpan(map, doir.core.components.source.OriginSpan(0, 5, 0, 5, ecrs.registry.EntityId(1))));
/// assert(appendOriginSpan(map, doir.core.components.source.OriginSpan(5, 10, 5, 10, ecrs.registry.EntityId(1))));
/// assert(validateOriginMap(map));
/// ---
bool appendOriginSpan(ref doir.core.components.source.OriginMap map, const doir.core.components.source.OriginSpan span) {
	assert(span.expandedStart <= span.expandedEnd, "expanded span start precedes end");
	assert(validateOriginMap(map), "origin map valid before append");

	if (span.expandedStart == span.expandedEnd) return true;
	immutable count = fp.dynarray.size(map.spans);
	if (count > 0) {
		auto previous = &fp.dynarray.slice(map.spans)[count - 1];
		assert(span.expandedStart >= previous.expandedEnd, "origin spans must be appended in monotonic order");
		if (previous.expandedEnd == span.expandedStart
			&& previous.fileEntity == span.fileEntity
			&& previous.macroCallSite == span.macroCallSite
			&& previous.sourceEnd == span.sourceStart) {
			previous.expandedEnd = span.expandedEnd;
			previous.sourceEnd = span.sourceEnd;
			return true;
		}
	}
	immutable pushed = fp.dynarray.pushBack(map.spans, span);
	assert(validateOriginMap(map), "origin map valid after append");
	return pushed;
}

/// Finds the `OriginSpan` covering `byteOffset` in `map` via binary search.
///
/// Params:
///   map = Origin map to query.
///   byteOffset = Byte offset in the preprocessed output buffer.
///
/// Returns: Matching `OriginSpan`, or empty `Nullable` if `byteOffset` is uncovered.
///
/// Examples:
/// ---
/// static import doir.core.components.source;
/// static import ecrs.registry;
/// doir.core.components.source.OriginMap map;
/// scope(exit) map.finalize();
/// assert(appendOriginSpan(map, doir.core.components.source.OriginSpan(0, 4, 10, 14, ecrs.registry.EntityId(2))));
/// assert(lookupOrigin(map, 2).get.sourceStart == 10);
/// assert(lookupOrigin(map, 9).isNull);
/// ---
std.typecons.Nullable!(doir.core.components.source.OriginSpan) lookupOrigin(ref const doir.core.components.source.OriginMap map, size_t byteOffset) {
	assert(validateOriginMap(map), "origin map valid before lookup");

	const spans = fp.dynarray.slice(map.spans);
	size_t low = 0;
	size_t high = spans.length;
	while (low < high) {
		immutable middle = low + (high - low) / 2;
		if (byteOffset < spans[middle].expandedStart)
			high = middle;
		else if (byteOffset >= spans[middle].expandedEnd)
			low = middle + 1;
		else
			return typeof(return)(spans[middle]);
	}
	return typeof(return).init;
}

/// Validates that every span in `map` is non-empty and sorted without overlap.
///
/// Params:
///   map = Origin map to validate.
///
/// Returns: True when `map` satisfies its ordering and non-overlap invariants.
///
/// Examples:
/// ---
/// static import doir.core.components.source;
/// doir.core.components.source.OriginMap map;
/// assert(validateOriginMap(map));
/// ---
bool validateOriginMap(ref const doir.core.components.source.OriginMap map) {
	const spans = fp.dynarray.slice(map.spans);
	size_t previousEnd = 0;
	foreach (ref span; spans) {
		if (span.expandedStart >= span.expandedEnd) return false;
		if (span.expandedStart < previousEnd) return false;
		previousEnd = span.expandedEnd;
	}
	return true;
}


@system unittest { // spans add up to the root; a missing span or an endless chain gives null
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable root = ecrs.context.addEntity(store), ns = ecrs.context.addEntity(store), declaration = ecrs.context.addEntity(store), loose = ecrs.context.addEntity(store);
	static immutable text = "ns : namespace = {\n\tx : T = 1\n}\n";
	void place(ecrs.registry.EntityId target, ecrs.registry.EntityId parent, uint offset, uint length) {
		ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, target).parent = parent;
		*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, target) = doir.core.components.source.SourceSpan(offset, length);
	}
	*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, cast(uint) text.length);
	place(ns, root, 0, cast(uint) text.length - 1);
	place(declaration, ns, 20, 9);
	immutable found = rootRange(store, declaration).get;
	assert(found.root == root, "rootRange points to file root");
	assert(text[found.start .. found.end] == "x : T = 1", "rootRange slices declaration text");
	assert(rootRange(store, root).get.start == 0, "root starts at 0");
	assert(rootRange(store, root).get.end == text.length, "root ends at text length");
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, loose).parent = declaration;
	assert(rootRange(store, loose).isNull, "an entity with no span of its own has no text");

	// A pasted declaration sits in its includer's block but is located in the file it was pasted from.
	immutable pastedRoot = ecrs.context.addEntity(store), pasted = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, pastedRoot) = doir.core.components.source.SourceSpan(0, 40);
	place(pasted, ns, 7, 3);
	ecrs.context.addComponent!(doir.core.components.semantics.PastedFrom)(store, pasted).root = pastedRoot;
	assert(rootRange(store, pasted).get.root == pastedRoot, "pasted entity resolves to pasted root");
	assert(rootRange(store, pasted).get.start == 7, "pasted entity preserves offset");

	// A loop of parents, which no parse builds, stops at maxClimb.
	immutable first = ecrs.context.addEntity(store), second = ecrs.context.addEntity(store);
	place(first, second, 1, 1);
	place(second, first, 1, 1);
	assert(rootRange(store, first).isNull, "parent cycle stops at maxClimb");
}
