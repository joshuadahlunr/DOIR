/// Types (Part II §5): their layout in bits (`S-Field`), structural identity (`S-Struct`), the memo that makes a former called twice with the same arguments give one entity (`TF-Memo`), and fresh discriminators (`M-Distinct`).
///
/// A type's shape is what its components say: a function type has `FunctionInputs` (`TF-FnType`), a pointer or array a `Pointer`, an aggregate a `Block` of fields, and a base type only its `TypeDefinition`, which the bootstrap writes (`H-Boot`).
/// Layout is computed from the flags whenever it is read; a type whose layout needs its own is a `Q-Cycle`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable u8 = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, u8) = doir.core.components.ast.TypeDefinition(8, 8);
/// assert(layoutOf(evaluation, u8).get.size == 8 && equivalent(evaluation, u8, u8));
/// ---
module doir.core.types;

static import std.typecons;

static import fp.algorithms;
static import fp.dynarray;
static import fp.pointer;
version(unittest) static import fp.string;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;
static import ecrs.relation;

static import doir.core.limits;
static import doir.core.logs;
static import doir.core.positions;
static import doir.core.evaluation;
static import doir.core.semantics;
static import doir.core.components.ast;
static import doir.core.components.types;
static import doir.core.components.effects;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:


// --- shapes and flags --------------------------------------------------------

/// Evaluates `e` if nothing has asked what it is yet, so what a reader needs of it, such as a base type's folded layout or a field's resolved type, is there (`R-Order`).
/// One already being evaluated is read as it stands, so a reader inside its own evaluation asks nothing twice.
/// A failure is reported by the evaluation; it returns nothing.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// demand(evaluation, e);
/// assert(doir.core.evaluation.stateOf(evaluation, e, doir.core.evaluation.Question.value) != doir.core.evaluation.State.unasked);
/// ---
void demand(ref doir.core.evaluation.Evaluation evaluation, EntityId e) {
	if (doir.core.evaluation.stateOf(evaluation, e, doir.core.evaluation.Question.value) == doir.core.evaluation.State.unasked) cast(void) doir.core.semantics.evaluate(evaluation, e, null); // a failure is reported there
}

/// What `t` stands for once every `Alias` on the chain is followed, bounded by `IL-Chain`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable e = ecrs.context.addEntity(store);
/// assert(through(store, e) == e);
/// ---
EntityId through(ref const ecrs.context.Context store, EntityId t) {
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(store, t);
		if (alias_ is null) return t;
		t = alias_.target;
	}
	return t;
}

/// Evaluates `t` on demand and follows every `Alias` on the chain, bounded by `IL-Chain`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable e = ecrs.context.addEntity(store);
/// assert(demandThrough(evaluation, e) == e);
/// ---
EntityId demandThrough(ref doir.core.evaluation.Evaluation evaluation, EntityId t) {
	auto store = evaluation.store;
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		demand(evaluation, t);
		auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, t);
		if (alias_ is null) return t;
		t = alias_.target;
	}
	return t;
}

/// The shapes `S-Struct` compares.
enum Shape : ubyte {
	none, /// Not a type: no `TypeDefinition`.
	base, /// A base type, its layout written by the bootstrap.
	pointer, /// A pointer or an array (`M-Ctor`).
	aggregate, /// A struct or union of fields (`S-Field`).
	function_, /// A function type (`TF-FnType`).
}

/// The shape of `t`, which must already stand for itself rather than an alias.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(shapeOf(store, ecrs.context.addEntity(store)) == Shape.none);
/// ---
Shape shapeOf(ref const ecrs.context.Context store, EntityId t) {
	if (!ecrs.context.hasComponent!(doir.core.components.ast.TypeDefinition)(store, t)) return Shape.none;
	// A call's arguments are `FunctionInputs` too, and a folded bootstrap call is a type with arguments.
	if (ecrs.context.hasComponent!(doir.core.components.ast.FunctionInputs)(store, t) && !ecrs.context.hasComponent!(doir.core.components.ast.Call)(store, t)) return Shape.function_;
	if (ecrs.context.hasComponent!(doir.core.components.types.Pointer)(store, t)) return Shape.pointer;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(store, t)) return Shape.aggregate;
	return Shape.base;
}

/// The flags of `e` a read at `at` sees: those the parser wrote and every modifier applied before `at` (`M-Flag`, `C-Order`); `doir.core.positions.end` sees every one.
/// It cannot fail.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.positions;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(flagsAt(evaluation, ecrs.context.addEntity(store), doir.core.positions.end) == 0);
/// ---
uint flagsAt(ref const doir.core.evaluation.Evaluation evaluation, EntityId e, doir.core.positions.Position at) {
	auto parsed = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*evaluation.store, e);
	uint flags = parsed is null ? 0 : parsed.flags;
	if (evaluation.positions !is null) {
		doir.core.logs.fold!(doir.core.components.effects.FlagsLog, uint)(*evaluation.store, *evaluation.positions, e, at, (ref const uint added) { flags |= added; });
		return flags;
	}
	// With no order keys only a read at `end`, which sees every effect, can be answered.
	if (at == doir.core.positions.end)
		if (auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(*evaluation.store, e))
			foreach (ref entry; fp.dynarray.slice(log.entries)) flags |= entry.effect;
	return flags;
}

/// The fields of aggregate `t`: its valueless entries, in order, other than prototypes, whose type is a function type (`TF-FnType`).
/// Appends them to `fields`; false on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// EntityId* fields = null;
/// scope(exit) fp.dynarray.free(fields);
/// assert(fieldsOf(evaluation, ecrs.context.addEntity(store), fields) && fields is null);
/// ---
bool fieldsOf(ref doir.core.evaluation.Evaluation evaluation, EntityId t, ref EntityId* fields) {
	auto store = evaluation.store;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, t);
	if (block is null) return true;
	foreach (e; fp.dynarray.slice(block.related)) {
		if ((flagsAt(evaluation, e, doir.core.positions.end) & doir.core.components.ast.Flags.Valueless) == 0) continue;
		demand(evaluation, e);
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, e);
		if (type !is null && shapeOf(*store, through(*store, type.type)) == Shape.function_) continue;
		if (!fp.dynarray.pushBack(fields, e)) {
			evaluation.refused = true;
			return false;
		}
	}
	return true;
}


// --- layout ------------------------------------------------------------------

/// A type's size and alignment in bits (`S-Field`).
struct Layout {
	ulong size; /// Its size, before rounding to bytes.
	ulong alignment; /// Its alignment.
}

/// The bits `storage` rounds a size up to, and the least alignment of a stored value: memory is addressed in bytes (`S-Field`).
enum ulong byteBits = 8;

// wrapper: names S-Field's storage(T), which the spec defines
/// The bits a value of a type of `layout` occupies stored on its own: its size rounded up to whole bytes (`S-Field`).
///
/// Examples:
/// ---
/// assert(storage(Layout(1, 1)) == 8 && storage(Layout(64, 64)) == 64);
/// ---
ulong storage(Layout layout) { return fp.algorithms.alignUp(layout.size, byteBits); }

/// The alignment of a stored value of a type of `layout`: at least a byte (`S-Field`).
///
/// Examples:
/// ---
/// assert(storedAlignment(Layout(1, 1)) == 8 && storedAlignment(Layout(64, 64)) == 64);
/// ---
ulong storedAlignment(Layout layout) { return layout.alignment > byteBits ? layout.alignment : byteBits; }

/// The distance between consecutive elements of an array of a type of `layout` (`S-Field`, `M-Ctor`).
///
/// Examples:
/// ---
/// assert(stride(Layout(1, 1)) == 8 && stride(Layout(24, 8)) == 24);
/// ---
ulong stride(Layout layout) { return fp.algorithms.alignUp(storage(layout), storedAlignment(layout)); }

/// The layout of a type at `at`, and each field's offset, as `layoutOf` and `offsetsOf` find them.
private struct Laid {
	Layout layout;
	bool known;
}

// The field types' layouts are what makes an aggregate's; each is asked under `Question.layout`, so one that needs itself is a Q-Cycle.
// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
private Laid aggregateLayout(ref doir.core.evaluation.Evaluation evaluation, EntityId t, doir.core.positions.Position at, ulong[] offsets) {
	EntityId* fields = null;
	scope(exit) fp.dynarray.free(fields);
	if (!fieldsOf(evaluation, t, fields)) return Laid.init;
	auto fieldSlice = fp.dynarray.slice(fields);
	assert(offsets.ptr is null || offsets.length >= fieldSlice.length, "doir.core.types: offsets buffer smaller than field count");
	immutable flags = flagsAt(evaluation, t, at);
	immutable packed = (flags & doir.core.components.ast.Flags.Packed) != 0, union_ = (flags & doir.core.components.ast.Flags.Union) != 0;
	ulong offset = 0, end = 0, alignment = byteBits;
	foreach (i, f; fieldSlice) {
		auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, f);
		auto field = type is null ? std.typecons.Nullable!Layout.init : layoutOf(evaluation, type.type, at);
		if (field.isNull) return Laid.init;
		immutable width = packed ? field.get.size : storage(field.get), fieldAlignment = packed ? 1 : storedAlignment(field.get);
		if (!union_) offset = fp.algorithms.alignUp(offset, fieldAlignment);
		if (offsets.ptr !is null) offsets[i] = union_ ? 0 : offset;
		if (union_) end = width > end ? width : end;
		else {
			offset += width;
			end = offset;
		}
		alignment = fieldAlignment > alignment ? fieldAlignment : alignment;
	}
	return Laid(Layout(packed ? end : fp.algorithms.alignUp(end, alignment), alignment), true);
}

// bounded: `IL-Chain`, through `doir.core.evaluation.begin`
/// The size and alignment in bits of `t`, read at `at` (`S-Field`): a base type's or a pointer's as written, a function type's ⟨0, 0⟩ (`TF-FnType`), an aggregate's from its fields' and its `Packed` and `Union` flags at `at`.
/// An aggregate that contains itself by value is reported as a `Q-Cycle`.
/// Returns null for that, for what is no type, and on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(layoutOf(evaluation, ecrs.context.addEntity(store)).isNull);
/// ---
std.typecons.Nullable!Layout layoutOf(ref doir.core.evaluation.Evaluation evaluation, EntityId t, doir.core.positions.Position at = doir.core.positions.end) {
	auto store = evaluation.store;
	demand(evaluation, t);
	if (auto alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, t)) return layoutOf(evaluation, alias_.target, at);
	final switch (shapeOf(*store, t)) {
		case Shape.none: return typeof(return).init;
		case Shape.function_: return typeof(return)(Layout(0, 0));
		case Shape.base, Shape.pointer:
			auto definition = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, t);
			return typeof(return)(Layout(definition.size, definition.alignment));
		case Shape.aggregate: break;
	}
	immutable begun = doir.core.evaluation.begin(evaluation, t, doir.core.evaluation.Question.layout);
	if (begun == doir.core.evaluation.Begun.failed) return typeof(return).init;
	// An answered layout was found acyclic, so reading it again at another position cannot loop.
	immutable laid = aggregateLayout(evaluation, t, at, null);
	if (begun == doir.core.evaluation.Begun.started) doir.core.evaluation.end(evaluation, t, doir.core.evaluation.Question.layout, laid.known);
	return laid.known ? typeof(return)(laid.layout) : typeof(return).init;
}

/// The bit offset of each field of aggregate `t` read at `at`, in `fieldsOf`'s order, written to `offsets`, which must have room for them (`S-Field`).
/// Returns false if its layout cannot be found, as `layoutOf` reports.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(!offsetsOf(evaluation, ecrs.context.addEntity(store), null));
/// ---
bool offsetsOf(ref doir.core.evaluation.Evaluation evaluation, EntityId t, ulong[] offsets, doir.core.positions.Position at = doir.core.positions.end) {
	t = demandThrough(evaluation, t);
	if (shapeOf(*evaluation.store, t) != Shape.aggregate) return false;
	immutable begun = doir.core.evaluation.begin(evaluation, t, doir.core.evaluation.Question.layout);
	if (begun == doir.core.evaluation.Begun.failed) return false;
	immutable laid = aggregateLayout(evaluation, t, at, offsets);
	if (begun == doir.core.evaluation.Begun.started) doir.core.evaluation.end(evaluation, t, doir.core.evaluation.Question.layout, laid.known);
	return laid.known;
}


// --- identity ----------------------------------------------------------------

private struct Assumed {
	EntityId a, b;
}

// The types of the entries `a` and `b` list, compared in order.
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool sameTypes(ref doir.core.evaluation.Evaluation evaluation, const(EntityId)[] a, const(EntityId)[] b, ref Assumed* assumed) {
	if (a.length != b.length) return false;
	auto store = evaluation.store;
	foreach (i; 0 .. a.length) {
		auto x = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, a[i]), y = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, b[i]);
		if (x is null || y is null || !compare(evaluation, x.type, y.type, assumed)) return false;
	}
	return true;
}

// The return types of function types `a` and `b`: the parameter of the same index in each (alpha-equivalence), or else equivalent types.
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool sameReturns(ref doir.core.evaluation.Evaluation evaluation, EntityId a, EntityId b, ref Assumed* assumed) {
	auto store = evaluation.store;
	auto x = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, a), y = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, b);
	if (x is null || y is null) return (x is null) == (y is null);
	immutable i = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, a).related), x.type);
	immutable j = fp.algorithms.find(fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, b).related), y.type);
	if (i != fp.pointer.notFound || j != fp.pointer.notFound) return i == j;
	return compare(evaluation, x.type, y.type, assumed);
}

// S-Struct, read coinductively: a pair already under comparison is assumed equal (TF-Self).
// bounded: `IL-Chain`, the pairs `assumed` holds
private bool compare(ref doir.core.evaluation.Evaluation evaluation, EntityId a, EntityId b, ref Assumed* assumed) {
	auto store = evaluation.store;
	// Each is evaluated before it is read: an unfolded base type has no shape yet, and a fold may make it an alias (A-Bind).
	demand(evaluation, a);
	demand(evaluation, b);
	a = through(*store, a);
	b = through(*store, b);
	if (a == b) return true;
	foreach (pair; fp.dynarray.slice(assumed))
		if ((pair.a == a && pair.b == b) || (pair.a == b && pair.b == a)) return true;
	immutable shape = shapeOf(*store, a);
	if (shape == Shape.none || shape != shapeOf(*store, b)) return false;
	immutable unique = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, a).unique == ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*store, b).unique;
	if (!unique) return false;
	auto x = layoutOf(evaluation, a), y = layoutOf(evaluation, b);
	if (x.isNull || y.isNull || x.get != y.get) return false;
	if (shape == Shape.base) return true;
	if (fp.dynarray.length(assumed) >= doir.core.limits.maxChain) return false;
	if (!fp.dynarray.pushBack(assumed, Assumed(a, b))) {
		evaluation.refused = true;
		return false;
	}
	scope(exit) fp.dynarray.removeLast(assumed);
	final switch (shape) {
		case Shape.none, Shape.base: assert(false, "doir.core.types: compared a shape already decided");
		case Shape.pointer:
			auto p = ecrs.context.getComponent!(doir.core.components.types.Pointer)(*store, a), q = ecrs.context.getComponent!(doir.core.components.types.Pointer)(*store, b);
			return p.length == q.length && compare(evaluation, p.pointee, q.pointee, assumed);
		case Shape.aggregate:
			enum layoutFlags = doir.core.components.ast.Flags.Packed | doir.core.components.ast.Flags.Union;
			if ((flagsAt(evaluation, a, doir.core.positions.end) & layoutFlags) != (flagsAt(evaluation, b, doir.core.positions.end) & layoutFlags)) return false;
			EntityId* f = null, g = null;
			scope(exit) {
				fp.dynarray.free(f);
				fp.dynarray.free(g);
			}
			return fieldsOf(evaluation, a, f) && fieldsOf(evaluation, b, g) && sameTypes(evaluation, fp.dynarray.slice(f), fp.dynarray.slice(g), assumed);
		case Shape.function_:
			return sameTypes(evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, a).related), fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.FunctionInputs)(*store, b).related), assumed)
				&& sameReturns(evaluation, a, b, assumed);
	}
}

/// Whether `a` and `b` are interchangeable types (`S-Struct`): the same layout and discriminator, and the same shape all the way down, through aliases; a recursive type compares equal to itself (`TF-Self`).
/// False, too, if either is no type, or on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable a = ecrs.context.addEntity(store), b = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, a) = doir.core.components.ast.TypeDefinition(8, 8);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, b) = doir.core.components.ast.TypeDefinition(8, 8, doir.core.components.ast.ReservedUnique.signed);
/// assert(!equivalent(evaluation, a, b), "the signed discriminator keeps them apart (S-Numeric)");
/// ---
bool equivalent(ref doir.core.evaluation.Evaluation evaluation, EntityId a, EntityId b) {
	Assumed* assumed = null;
	scope(exit) fp.dynarray.free(assumed);
	return compare(evaluation, a, b, assumed);
}


// --- formers -----------------------------------------------------------------

/// What one call of a former gave: its result, then its arguments, in order (`TF-Memo`).
struct FormerResult {
	mixin ecrs.relation.Relates;
}

/// The results a former has given, on the former's entity (`TF-Memo`).
struct FormerResults {
	mixin ecrs.relation.RelatesEach!(FormerResult, "entries");
}

/// The result former `g` gave for `arguments` before, or invalid if it has not been called with them (`TF-Memo`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable g = ecrs.context.addEntity(store);
/// immutable EntityId[1] arguments = [7];
/// assert(formerResult(store, g, arguments[]) == invalidEntity);
/// ---
EntityId formerResult(ref const ecrs.context.Context store, EntityId g, const(EntityId)[] arguments) {
	auto results = ecrs.context.findComponent!FormerResults(store, g);
	if (results is null) return invalidEntity;
	foreach (ref entry; fp.dynarray.slice(results.entries)) {
		auto held = fp.dynarray.slice(entry.related);
		if (held.length == arguments.length + 1 && held[1 .. $] == arguments) return held[0];
	}
	return invalidEntity;
}

/// Remembers that former `g` gave `result` for `arguments`, so a later call with the same ones gives it again (`TF-Memo`).
/// Returns false on a refused allocation, remembering nothing.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable g = ecrs.context.addEntity(store), result = ecrs.context.addEntity(store);
/// immutable EntityId[1] arguments = [7];
/// assert(rememberFormerResult(store, g, arguments[], result) && formerResult(store, g, arguments[]) == result);
/// ---
bool rememberFormerResult(ref ecrs.context.Context store, EntityId g, const(EntityId)[] arguments, EntityId result) {
	assert(formerResult(store, g, arguments) == invalidEntity, "doir.core.types: a former remembered twice for one set of arguments (TF-Memo)");
	FormerResult entry;
	if (!fp.dynarray.pushBack(entry.related, result)) return false;
	foreach (a; arguments)
		if (!fp.dynarray.pushBack(entry.related, a)) {
			entry.finalize();
			return false;
		}
	auto results = ecrs.context.ensureComponent!FormerResults(store, g);
	if (results !is null && fp.dynarray.pushBack(results.entries, entry)) return true;
	entry.finalize();
	return false;
}

/// The type `former` builds from `pointee` (`M-Ctor`): a pointer for `length` 0, an array of `length` elements otherwise, with discriminator `unique` and the layout `layout`, made once per pointee and length (`TF-Memo`) and belonging to `site`'s level (`MadeFor`).
/// Returns invalid on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable former = ecrs.context.addEntity(store), u8 = ecrs.context.addEntity(store), site = ecrs.context.addEntity(store);
/// immutable p = constructed(evaluation, former, site, u8, 0, doir.core.components.ast.ReservedUnique.structural, Layout(64, 64));
/// assert(p != invalidEntity && constructed(evaluation, former, site, u8, 0, doir.core.components.ast.ReservedUnique.structural, Layout(64, 64)) == p);
/// ---
EntityId constructed(ref doir.core.evaluation.Evaluation evaluation, EntityId former, EntityId site, EntityId pointee, ulong length, size_t unique, Layout layout) {
	auto store = evaluation.store;
	// Keyed by the pointee alone, since a length is no entity a renumbering may rewrite; an array matches by its own length.
	if (auto results = ecrs.context.findComponent!FormerResults(*store, former))
		foreach (ref entry; fp.dynarray.slice(results.entries)) {
			auto held = fp.dynarray.slice(entry.related);
			if (held.length == 2 && held[1] == pointee && ecrs.context.getComponent!(doir.core.components.types.Pointer)(*store, held[0]).length == length) return held[0];
		}
	assert(layout.size <= size_t.max && layout.alignment <= size_t.max, "doir.core.types: a constructed type beyond the host's words");
	immutable made = ecrs.context.addEntity(*store);
	FormerResult entry;
	immutable built = made != invalidEntity
		&& ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, made, doir.core.components.ast.TypeDefinition(cast(size_t) layout.size, cast(size_t) layout.alignment, unique))
		&& ecrs.context.setComponent!(doir.core.components.types.Pointer)(*store, made, doir.core.components.types.Pointer([pointee], length))
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, made, doir.core.components.semantics.MadeFor([site]))
		&& fp.dynarray.pushBack(entry.related, made) && fp.dynarray.pushBack(entry.related, pointee);
	auto results = built ? ecrs.context.ensureComponent!FormerResults(*store, former) : null;
	if (results !is null && fp.dynarray.pushBack(results.entries, entry)) return made;
	entry.finalize();
	if (made != invalidEntity) ecrs.context.removeEntity(*store, made);
	evaluation.refused = true;
	return invalidEntity;
}

/// A discriminator no type has had, from `ReservedUnique.firstFresh` up (`M-Distinct`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(freshUnique(evaluation) == doir.core.components.ast.ReservedUnique.firstFresh && freshUnique(evaluation) != doir.core.components.ast.ReservedUnique.firstFresh);
/// ---
size_t freshUnique(ref doir.core.evaluation.Evaluation evaluation) {
	immutable unique = doir.core.components.ast.ReservedUnique.firstFresh + evaluation.freshUniques++;
	assert(unique >= doir.core.components.ast.ReservedUnique.firstFresh, "doir.core.types: fresh discriminators ran out");
	return unique;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.builders;
	static import doir.core.parse;
	static import doir.core.strings;

	// The builtin block's part the tests need: `type`, and the bootstrap builtins in `compiler`.
	private enum builtinText = "type : type = {}\nnamespace : type = {}\ncompiler : namespace = {\n\tbase_type : type\n\tcomptime_base_type : type\n\tsigned_base_type : type\n\tfloat_base_type : type\n\tpointer : type\n}\n";

	// A program over a builtin block, each in a store of its own, evaluated declaration by declaration on demand.
	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		EntityId root;
	}

	private void setUp(ref Fixture f, const(char)[] text) {
		f.store = ecrs.context.create();
		f.evaluation = doir.core.evaluation.Evaluation(&f.store, &f.strings, &f.positions);
		f.root = doir.core.parse.parse(f.store, f.strings, f.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(f.evaluation, f.root));
		assert(doir.core.evaluation.addLevel(f.evaluation, doir.core.parse.parse(f.store, f.strings, f.positions, builtinText).get.root));
	}

	private void tearDown(ref Fixture f) {
		doir.core.evaluation.free(f.evaluation);
		doir.core.positions.free(f.positions);
		doir.core.strings.free(f.strings);
		ecrs.context.free(f.store);
	}

	// The pointer type the second field of aggregate `t` is declared as.
	private EntityId secondEntry(ref Fixture f, EntityId t) {
		return through(f.store, ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, t).related[1]);
	}

	// The program's root entry `i`, evaluated, and what it stands for.
	private EntityId entry(ref Fixture f, size_t i) {
		immutable e = ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related[i];
		demand(f.evaluation, e);
		return through(f.store, e);
	}
}

unittest { // the bootstrap: base types of each kind, one pointer per pointee, fresh discriminators
	Fixture f;
	setUp(f, "%8 : type = 8\nu8 : type = compiler.base_type(%8, %8)\ni8 : type = compiler.signed_base_type(%8, %8)\nf8 : type = compiler.float_base_type(%8, %8)\np : type = compiler.pointer(u8)\nq : type = compiler.pointer(u8)\nc : type = compiler.comptime_base_type(%8, %8)\nd : type = compiler.comptime_base_type(%8, %8)\n");
	scope(exit) tearDown(f);
	immutable u8 = entry(f, 1), i8 = entry(f, 2), f8 = entry(f, 3), p = entry(f, 4), q = entry(f, 5), c = entry(f, 6), d = entry(f, 7);
	assert(layoutOf(f.evaluation, u8).get == Layout(8, 8) && shapeOf(f.store, u8) == Shape.base);
	assert((flagsAt(f.evaluation, i8, doir.core.positions.end) & doir.core.components.ast.Flags.Signed) != 0 && (flagsAt(f.evaluation, f8, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0);
	assert(!equivalent(f.evaluation, u8, i8) && !equivalent(f.evaluation, i8, f8), "signedness and floats are part of a type's identity (S-Numeric)");
	assert(p == q && shapeOf(f.store, p) == Shape.pointer, "one pointer per pointee (TF-Memo)");
	assert(layoutOf(f.evaluation, p).get.size == size_t.sizeof * 8);
	assert(!equivalent(f.evaluation, c, d) && (flagsAt(f.evaluation, c, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0, "each comptime base type is fresh (M-Distinct)");
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);
}

unittest { // identity: aggregates field by field, recursive types coinductively, function types up to their parameters' names
	Fixture f;
	setUp(f, "%8 : type = 8\nu8 : type = compiler.base_type(%8, %8)\na : type = {\n\tx : u8\n\ty : u8\n}\nb : type = {\n\tp : u8\n\tq : u8\n}\nc : type = {\n\tx : u8\n}\n"
		~ "list : type = {\n\tnext : list_pointer\n\tlist_pointer : type = compiler.pointer(std_self)\n}\nchain : type = {\n\tnext : chain_pointer\n\tchain_pointer : type = compiler.pointer(std_self)\n}\nstd_self : type = {}\n"
		~ "f : type = (T: type) -> T\ng : type = (U: type) -> U\nh : type = (U: type, V: type) -> V\n");
	scope(exit) tearDown(f);
	immutable a = entry(f, 2), b = entry(f, 3), c = entry(f, 4), identity = entry(f, 8), g = entry(f, 9), h = entry(f, 10);
	assert(equivalent(f.evaluation, a, b), "field names do not count (S-Struct)");
	assert(!equivalent(f.evaluation, a, c));
	assert(equivalent(f.evaluation, identity, g) && !equivalent(f.evaluation, identity, h), "a return naming a parameter compares by its index");
	// Two lists whose fields point at themselves compare equal without looping (TF-Self).
	immutable list = entry(f, 5), chain = entry(f, 6);
	demand(f.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, list).related[1]);
	demand(f.evaluation, ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, chain).related[1]);
	assert(shapeOf(f.store, secondEntry(f, list)) == Shape.pointer);
	ecrs.context.getForWriting!(doir.core.components.types.Pointer)(f.store, secondEntry(f, list)).pointee = list;
	ecrs.context.getForWriting!(doir.core.components.types.Pointer)(f.store, secondEntry(f, chain)).pointee = chain;
	assert(equivalent(f.evaluation, list, chain));
}

unittest { // a type containing itself by value is a Q-Cycle of layouts, reported once with its chain
	static import doir.core.semantics;
	Fixture f;
	setUp(f, "node : type = {\n\tnext : node\n}\n");
	scope(exit) tearDown(f);
	immutable node = ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related[0];
	assert(!doir.core.semantics.evaluate(f.evaluation, node, null));
	assert(fp.dynarray.length(f.evaluation.diagnostics) == 1);
	auto d = f.evaluation.diagnostics[0];
	assert(fp.string.slice(d.message) == "Q-Cycle: the layout of `node` needs the layout of `node`" && fp.string.slice(d.hint) == doir.core.evaluation.cycleHint && d.subject == node);
	assert(layoutOf(f.evaluation, node).isNull && fp.dynarray.length(f.evaluation.diagnostics) == 1, "a failed layout is not asked again");
}

unittest { // seeded: aggregate layouts, struct, packed and union, agree with a model of S-Field
	static import fp.algorithms;
	enum fieldLimit = 6;
	auto random = fp.algorithms.createRandom(0x5F1E);
	foreach (round; 0 .. 120) {
		Fixture f;
		// Four base types of random layouts, then an aggregate of random fields of them.
		ulong[4] sizes, alignments;
		char* text = null;
		scope(exit) fp.string.free(text);
		foreach (size_t i; 0 .. 4) {
			sizes[i] = 1 + fp.algorithms.randomBelow(random, 64);
			alignments[i] = 1UL << fp.algorithms.randomBelow(random, 7);
			auto line = fp.string.format("%%s%zu : type = %llu\n%%a%zu : type = %llu\nb%zu : type = compiler.base_type(%%s%zu, %%a%zu)\n", i, sizes[i], i, alignments[i], i, i, i);
			assert(fp.string.concatenate(text, fp.string.slice(line.get)));
			fp.string.free(line.get);
		}
		immutable count = fp.algorithms.randomBelow(random, fieldLimit + 1);
		size_t[fieldLimit] kinds;
		assert(fp.string.concatenate(text, "aggregate : type = {\n"));
		foreach (size_t i; 0 .. count) {
			kinds[i] = fp.algorithms.randomBelow(random, 4);
			auto line = fp.string.format("\tf%zu : b%zu\n", i, kinds[i]);
			assert(fp.string.concatenate(text, fp.string.slice(line.get)));
			fp.string.free(line.get);
		}
		assert(fp.string.concatenate(text, "}\n"));
		setUp(f, fp.string.slice(text));
		scope(exit) tearDown(f);
		immutable aggregate = ecrs.context.getComponent!(doir.core.components.ast.Block)(f.store, f.root).related[12];
		immutable packed = fp.algorithms.randomBelow(random, 3) == 0, union_ = !packed && fp.algorithms.randomBelow(random, 3) == 0;
		if (packed || union_) assert(doir.core.builders.addFlags(f.store, aggregate, packed ? doir.core.components.ast.Flags.Packed : doir.core.components.ast.Flags.Union));
		// The model, written from S-Field's formulas.
		ulong offset = 0, end = 0, alignment = byteBits;
		ulong[fieldLimit] expected;
		foreach (i; 0 .. count) {
			immutable s = sizes[kinds[i]], a = alignments[kinds[i]];
			immutable width = packed ? s : (s + 7) / 8 * 8, fieldAlignment = packed ? 1 : (a > 8 ? a : 8);
			if (!union_) offset = (offset + fieldAlignment - 1) / fieldAlignment * fieldAlignment;
			expected[i] = union_ ? 0 : offset;
			if (union_) end = width > end ? width : end;
			else end = offset = offset + width;
			if (fieldAlignment > alignment) alignment = fieldAlignment;
		}
		immutable size = packed ? end : (end + alignment - 1) / alignment * alignment;
		auto got = layoutOf(f.evaluation, aggregate);
		assert(!got.isNull && got.get == Layout(size, alignment));
		ulong[fieldLimit] offsets;
		assert(offsetsOf(f.evaluation, aggregate, offsets[0 .. count]));
		assert(offsets[0 .. count] == expected[0 .. count]);
		assert(fp.dynarray.length(f.evaluation.diagnostics) == 0);
	}
}
