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
/// assert(rootRange(store, e).get.start == 6 && rootRange(store, e).get.root == root);
/// ---
module doir.core.locations;

static import std.typecons;

static import ecrs.context;
static import ecrs.relation;

static import doir.core.limits;
static import doir.core.components.ast;
static import doir.core.components.source;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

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
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(rootRange(store, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!RootBytes rootRange(ref const ecrs.context.Context store, EntityId e) {
	auto own = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(store, e);
	if (own is null) return typeof(return).init;
	size_t start = own.offset;
	EntityId at = e;
	foreach (climb; 0 .. maxClimb) {
		auto pasted = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(store, at);
		auto parent = pasted is null ? ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, at) : null;
		if (pasted is null && parent is null) {
			RootBytes bytes;
			bytes.root = at;
			bytes.start = start;
			bytes.end = bytes.start + own.length;
			return typeof(return)(bytes);
		}
		at = pasted is null ? parent.parent : pasted.root;
		auto span = ecrs.context.findComponent!(doir.core.components.source.SourceSpan)(store, at);
		if (span is null) return typeof(return).init;
		start += span.offset;
	}
	return typeof(return).init;
}


unittest { // spans add up to the root; a missing span or an endless chain gives null
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	immutable root = ecrs.context.addEntity(store), ns = ecrs.context.addEntity(store), x = ecrs.context.addEntity(store), loose = ecrs.context.addEntity(store);
	static immutable text = "ns : namespace = {\n\tx : T = 1\n}\n";
	void place(EntityId e, EntityId parent, uint offset, uint length) {
		ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, e).parent = parent;
		*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, e) = doir.core.components.source.SourceSpan(offset, length);
	}
	*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, root) = doir.core.components.source.SourceSpan(0, cast(uint) text.length);
	place(ns, root, 0, cast(uint) text.length - 1);
	place(x, ns, 20, 9);
	immutable found = rootRange(store, x).get;
	assert(found.root == root && text[found.start .. found.end] == "x : T = 1");
	assert(rootRange(store, root).get.start == 0 && rootRange(store, root).get.end == text.length);
	ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, loose).parent = x;
	assert(rootRange(store, loose).isNull, "an entity with no span of its own has no text");

	// A pasted declaration sits in its includer's block but is located in the file it was pasted from.
	immutable pastedRoot = ecrs.context.addEntity(store), pasted = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.source.SourceSpan)(store, pastedRoot) = doir.core.components.source.SourceSpan(0, 40);
	place(pasted, ns, 7, 3);
	ecrs.context.addComponent!(doir.core.components.semantics.PastedFrom)(store, pasted).root = pastedRoot;
	assert(rootRange(store, pasted).get.root == pastedRoot && rootRange(store, pasted).get.start == 7);

	// A loop of parents, which no parse builds, stops at maxClimb.
	immutable a = ecrs.context.addEntity(store), b = ecrs.context.addEntity(store);
	place(a, b, 1, 1);
	place(b, a, 1, 1);
	assert(rootRange(store, a).isNull);
}
