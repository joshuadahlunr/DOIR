/// Diagnostics about entities: what a semantic rule reports, naming the entity it is about and the others involved, its locations resolved from their spans only when it is reported.
/// The core's evaluation collects them in a list; DOIR's queries store them on the query that reported them and replay them when its memo is reused.
/// Every one says how to fix it (`AGENTS.md`, Diagnostics).
///
/// Examples:
/// ---
/// static import diagnose;
/// static import ecrs.relation;
/// immutable Related[1] related = [Related([2], "bound here")];
/// auto d = create(1, diagnose.Kind.error, "x is read before it is bound", "move the read below the binding", related[]).get;
/// scope(exit) free(d);
/// assert(d.subject == 1 && d.annotations[0].target == 2);
/// ---
module doir.core.diagnostics;

static import std.typecons;

static import fp.dynarray;
static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.relation;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// Another entity a diagnostic involves, `target`, drawn as an annotation at it saying what part it plays.
struct Annotation {
	mixin ecrs.relation.Relates!"target";
	char* message = null; /// An owned fp string.
}

/// A diagnostic: the entity it is about, `subject`, or `invalidEntity`, how severe it is, its message, the hint saying how to fix it, and the other entities involved.
struct Diagnostic {
	mixin ecrs.relation.Relates!"subject" SubjectRel;
	diagnose.Kind kind; /// How severe it is.
	char* message = null; /// An owned fp string.
	char* hint = null; /// An owned fp string, drawn as an annotation at `subject`, or as the closing note if `subject` has no location.
	Annotation* annotations = null; /// An owned fp dynarray, an annotation at each other entity involved.

	/// Rewrites `subject` and every annotation target through `remap` (`E-Remap`).
	///
	/// Examples:
	/// ---
	/// static import diagnose;
	/// immutable Related[1] related = [Related([2], "bound here")];
	/// auto d = create(1, diagnose.Kind.error, "bad", "fix", related[]).get;
	/// scope(exit) free(d);
	/// immutable EntityId[3] remap = [0, 5, 6];
	/// Diagnostic.remapEntities(d, remap[]);
	/// assert(d.subject == 5 && d.annotations[0].target == 6);
	/// ---
	static void remapEntities(ref Diagnostic self, const(EntityId)[] remap) @nogc nothrow {
		SubjectRel.remapEntities(self, remap);
		foreach (ref a; fp.dynarray.slice(self.annotations)) Annotation.remapEntities(a, remap);
	}
}

/// An entity a diagnostic being made involves, and what part it plays, borrowed until `create` copies it.
struct Related {
	mixin ecrs.relation.Relates!"target";
	const(char)[] message; /// What part it plays.
}


// --- creation and freeing ----------------------------------------------------

/// Frees what `d` owns, nulling its pointers.
///
/// Examples:
/// ---
/// static import fp.string;
/// static import diagnose;
/// auto d = Diagnostic([1], diagnose.Kind.error, fp.string.clone("bad").get(null));
/// free(d);
/// assert(d.message is null);
/// ---
void free(ref Diagnostic d) {
	fp.string.free(d.message);
	fp.string.free(d.hint);
	foreach (ref a; fp.dynarray.slice(d.annotations)) fp.string.free(a.message);
	fp.dynarray.free(d.annotations);
	d.message = d.hint = null;
	d.annotations = null;
}

/// Makes a diagnostic about `subject` (`invalidEntity` for none), copying `message`, `hint` and each of `related`'s messages.
/// Every diagnostic says how to fix it, so `hint` and `message` must not be empty, nor any related message or target.
/// Returns null on a refused allocation, having freed what it copied.
///
/// Examples:
/// ---
/// static import diagnose;
/// static import fp.string;
/// auto d = create(invalidEntity, diagnose.Kind.warning, "careful", "be less careless").get;
/// scope(exit) free(d);
/// assert(fp.string.slice(d.hint) == "be less careless" && d.annotations is null);
/// ---
std.typecons.Nullable!Diagnostic create(EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(Related)[] related = null) {
	assert(hint.length, "every diagnostic says how to fix it");
	assert(message.length, "doir.core.diagnostics.create: a diagnostic with no message");
	foreach (r; related) assert(r.message.length && r.target != invalidEntity, "doir.core.diagnostics.create: a related item with no message or no target");
	auto d = Diagnostic([subject], kind);
	auto copiedMessage = fp.string.clone(message), copiedHint = fp.string.clone(hint);
	if (!copiedMessage.isNull) d.message = copiedMessage.get;
	if (!copiedHint.isNull) d.hint = copiedHint.get;
	bool made = d.message !is null && d.hint !is null && (related.length == 0 || fp.dynarray.reserve(d.annotations, related.length) !is null);
	foreach (r; related) {
		if (!made) break;
		auto copied = fp.string.clone(r.message);
		made = !copied.isNull && fp.dynarray.pushBack(d.annotations, Annotation([r.target], copied.get)); // reserved above
		if (!made && !copied.isNull) fp.string.free(copied.get);
	}
	if (made) return typeof(return)(d);
	free(d);
	return typeof(return).init;
}


unittest { // a refused copy frees what it made and returns null; some budget always suffices
	immutable Related[2] related = [Related([2], "first"), Related([3], "second")];
	for (size_t budget = 0;; ++budget) {
		auto allocator = fp.testing.limitAllocations(budget);
		auto d = create(1, diagnose.Kind.error, "message", "hint", related[]);
		fp.testing.restoreAllocator(allocator);
		if (d.isNull) continue;
		scope(exit) free(d.get);
		assert(fp.string.slice(d.get.message) == "message" && fp.string.slice(d.get.hint) == "hint");
		assert(fp.dynarray.length(d.get.annotations) == 2 && fp.string.slice(d.get.annotations[1].message) == "second" && d.get.annotations[1].target == 3);
		break;
	}
}
