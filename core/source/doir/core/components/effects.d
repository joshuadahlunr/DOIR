/// The positioned effect logs of comptime-mutable state (`C-Order`, `M-Lexical`), and the plain components a level freeze folds each into (`L-Freeze`).
/// Logs hold entity ids only through `E-Remap` hooks, so renumbering covers them.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!FrozenFlags(store, entity).flags = 1;
/// assert(ecrs.context.getComponent!FrozenFlags(store, entity).flags == 1);
/// ---
module doir.core.components.effects;

static import doir.core.logs;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;

@nogc nothrow:


// --- logs --------------------------------------------------------------------

/// The flag modifiers applied to a declaration, each a set of flags added at a position (`M-Lexical`, `M-Idempotent`).
struct FlagsLog {
	mixin doir.core.logs.Log!ulong;
}

/// The flags of a frozen declaration: the parser's `Flags` with every modifier of its log (`L-Freeze`).
/// Cross-level queries read it by entity alone, through `flags`.
struct FrozenFlags {
	ulong flags; /// The set, one bit per flag.
}

/// The members `std.functions.add_overload` added to an overload set, each at a position (`TF-Overload`).
struct OverloadsLog {
	mixin doir.core.logs.Log!(ecrs.relation.Relation!1);
}

/// The targets `std.targets.compile_for` gave a declaration, each at a position (`T-Live`).
struct OnLog {
	mixin doir.core.logs.Log!(ecrs.relation.Relation!1);
}

/// The attributes attached to a declaration via `std.attributes.mark` or `std.attributes.set`, each `(attributeType, valueEntity)` at a lexical position (`AT-Type`, `AT-Set`, `C-Order`).
struct AttributesLog {
	mixin doir.core.logs.Log!(ecrs.relation.Relation!2);
}

/// The explicit minimum alignments in bits `std.types.set_alignment_bits` applied to a type, each at a position (`S-Field`, `M-Lexical`).
struct AlignmentLog {
	mixin doir.core.logs.Log!ulong;
}

/// The explicit minimum alignment in bits of a frozen type, folded from `AlignmentLog` at freeze (`L-Freeze`, `S-Field`).
struct FrozenAlignment {
	ulong alignmentBits; /// Explicit minimum alignment in bits, or zero if none was applied.
}


// --- frozen ------------------------------------------------------------------

/// The targets `std.targets.compile_for` gave a declaration, folded from its positioned log at freeze (`T-Live`); absent means live wherever its parent is.
struct On {
	mixin ecrs.relation.Relates;
}

/// The member functions of an overload set, folded from its positioned log at freeze (`TF-Overload`).
struct Overloads {
	mixin ecrs.relation.Relates;
}

/// Marks a level or imported module root whose evaluation has finished and frozen (`L-Freeze`, `I-Import`, `M-Freeze`).
struct FrozenRoot {
	ecrs.storage.Tag tag; /// A tag carries nothing.
	alias tag this;
}

@system unittest { // libECRS silently skips a holder whose hook is not `@nogc nothrow`; every holder of an entity id must pass (E-Remap)
	static assert(ecrs.registry.hasRemapEntities!FlagsLog, "FlagsLog must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!OverloadsLog, "OverloadsLog must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!OnLog, "OnLog must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AttributesLog, "AttributesLog must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!AlignmentLog, "AlignmentLog must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!On, "On must have remapEntities");
	static assert(ecrs.registry.hasRemapEntities!Overloads, "Overloads must have remapEntities");
}
