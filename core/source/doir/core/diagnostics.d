/// Diagnostics about entities: what a semantic rule reports, naming the entity it is about and the others involved, its locations resolved from their spans only when it is reported.
/// The core's evaluation collects them in a list; DOIR's queries store them on the query that reported them and replay them when its memo is reused.
/// Every one says how to fix it (`AGENTS.md`, Diagnostics).
///
/// Examples:
/// ---
/// static import diagnose;
/// static import ecrs.relation;
/// immutable Related[1] related = [Related([2], "bound here")];
/// auto diagnostic = create(1, diagnose.Kind.error, "x is read before it is bound", "move the read below the binding", related[]).get;
/// scope(exit) free(diagnostic);
/// assert(diagnostic.subject == 1);
/// assert(diagnostic.annotations[0].target == 2);
/// ---
module doir.core.diagnostics;

static import diagnose;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.string;
static import std.typecons;

version(unittest) static import fp.testing;

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// Another entity a diagnostic involves, `target`, drawn as an annotation at it saying what part it plays.
struct Annotation {
	mixin ecrs.relation.Relates!"target";
	fp.string.String message; /// An owned fp string.
}

/// A diagnostic: the entity it is about, `subject`, or `invalidEntity`, how severe it is, its message, the hint saying how to fix it, and the other entities involved.
struct Diagnostic {
	mixin ecrs.relation.Relates!"subject" SubjectRel;
	diagnose.Kind kind; /// How severe it is.
	fp.string.String message; /// An owned fp string.
	fp.string.String hint; /// An owned fp string, drawn as an annotation at `subject`, or as the closing note if `subject` has no location.
	fp.dynarray.DynamicArray!Annotation annotations; /// An owned fp dynarray, an annotation at each other entity involved.

	/// Rewrites `subject` and every annotation target through `remap` (`E-Remap`).
	///
	/// Params:
	///   self = The value whose entity ids are remapped.
	///   remap = The entity id remapping table.
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import diagnose;
	/// immutable Related[1] related = [Related([2], "bound here")];
	/// auto diagnostic = create(1, diagnose.Kind.error, "bad", "fix", related[]).get;
	/// scope(exit) free(diagnostic);
	/// immutable ecrs.registry.EntityId[3] remap = [0, 5, 6];
	/// Diagnostic.remapEntities(diagnostic, remap[]);
	/// assert(diagnostic.subject == 5);
	/// assert(diagnostic.annotations[0].target == 6);
	/// ---
	static void remapEntities(ref Diagnostic self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		SubjectRel.remapEntities(self, remap);
		foreach (ref annotation; fp.dynarray.slice(self.annotations)) Annotation.remapEntities(annotation, remap);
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
/// Params:
///   diagnostic = The diagnostic to inspect or release.
/// Examples:
/// ---
/// static import fp.string;
/// static import diagnose;
/// auto diagnostic = Diagnostic([1], diagnose.Kind.error, fp.string.clone("bad").get(fp.string.String.init));
/// free(diagnostic);
/// assert(diagnostic.message.isNull);
/// ---
void free(ref Diagnostic diagnostic) {
	fp.string.free(diagnostic.message);
	fp.string.free(diagnostic.hint);
	fp.dynarray.free(diagnostic.annotations);
}

/// Makes a diagnostic about `subject` (`invalidEntity` for none), copying `message`, `hint` and each of `related`'s messages.
/// Every diagnostic says how to fix it, so `hint` and `message` must not be empty, nor any related message or target.
/// Returns null on a refused allocation, having freed what it copied.
///
/// Params:
///   subject = The primary subject entity id.
///   kind = The diagnostic or token kind.
///   message = The diagnostic message text.
///   hint = The actionable fix hint text.
///   related = Optional related annotations.
///
/// Returns: The computed value, or an empty `Nullable` if unavailable.
/// Examples:
/// ---
/// static import ecrs.registry;
/// static import diagnose;
/// static import fp.string;
/// auto diagnostic = create(ecrs.registry.invalidEntity, diagnose.Kind.warning, "careful", "be less careless").get;
/// scope(exit) free(diagnostic);
/// assert(fp.string.slice(diagnostic.hint) == "be less careless");
/// assert(diagnostic.annotations.isNull);
/// ---
std.typecons.Nullable!Diagnostic create(ecrs.registry.EntityId subject, diagnose.Kind kind, const(char)[] message, const(char)[] hint, const(Related)[] related = null) {
	assert(hint.length, "every diagnostic says how to fix it");
	assert(message.length, "a diagnostic with no message");
	foreach (item; related) {
		assert(item.message.length, "related item must have a message");
		assert(item.target != ecrs.registry.invalidEntity, "related item must have a valid target");
	}
	auto diagnostic = Diagnostic([subject], kind);
	diagnostic.message = fp.string.clone(message).get(fp.string.String.init);
	diagnostic.hint = fp.string.clone(hint).get(fp.string.String.init);
	bool made = !diagnostic.message.isNull && !diagnostic.hint.isNull && (related.length == 0 || fp.dynarray.reserve(diagnostic.annotations, related.length));
	foreach (relatedItem; related) {
		if (!made) break;
		auto copied = fp.string.clone(relatedItem.message);
		made = !copied.isNull && fp.dynarray.pushBack(diagnostic.annotations, Annotation([relatedItem.target], copied.get)); // reserved above
	}
	if (made) return typeof(return)(diagnostic);
	free(diagnostic);
	return typeof(return).init;
}

/// Extracts the leading rule tag (such as `"WF-Unique"` or `"Q-Cycle"`) from a diagnostic message like `"WF-Unique: ..."`, or returns null if `message` has no tag prefix.
///
/// Params:
///   message = diagnostic message text
/// Returns: slice of the leading rule code, or null when absent.
///
/// Examples:
/// ---
/// assert(ruleCode("WF-Unique: duplicate name") == "WF-Unique");
/// assert(ruleCode("plain message") is null);
/// ---
const(char)[] ruleCode(const(char)[] message) {
	foreach (i, character; message) {
		if (character == ':') return i > 0 ? message[0 .. i] : null;
		if (!((character >= 'A' && character <= 'Z') || (character >= 'a' && character <= 'z') || (character >= '0' && character <= '9') || character == '-')) return null;
	}
	return null;
}


@system unittest { // a refused copy frees what it made and returns null; some budget always suffices
	immutable Related[2] related = [Related([2], "first"), Related([3], "second")];
	for (size_t budget = 0;; ++budget) {
		auto allocator = fp.testing.limitAllocations(budget);
		auto diagnostic = create(1, diagnose.Kind.error, "message", "hint", related[]);
		fp.testing.restoreAllocator(allocator);
		if (diagnostic.isNull) continue;
		scope(exit) free(diagnostic.get);
		assert(fp.string.slice(diagnostic.get.message) == "message", "fp.string.slice(d.get.message) == \"message\"");
		assert(fp.string.slice(diagnostic.get.hint) == "hint", "fp.string.slice(d.get.hint) == \"hint\"");

		assert(fp.dynarray.size(diagnostic.get.annotations) == 2, "fp.dynarray.size(d.get.annotations) == 2");
		assert(fp.string.slice(diagnostic.get.annotations[1].message) == "second", "fp.string.slice(d.get.annotations[1].message) == \"second\"");
		assert(diagnostic.get.annotations[1].target == 3, "d.get.annotations[1].target == 3");

		break;
	}
}
