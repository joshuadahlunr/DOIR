/// Flag modifiers (`M-Flag`): `c : type = μ(a)` adds μ's flag to what `a` stands for (`M-Alias`), as an entry of its positioned log owned by `c`, and makes `c` an alias of it (`A-Bind`).
/// A read at a position sees the flags applied before it (`M-Lexical`, `C-Order`), whatever order demand evaluated them in; applying one twice is applying it once, and order does not matter (`M-Idempotent`, `M-Commute`).
/// A type both `AlwaysComptime` and `NeverComptime`, or `Inline` and `NeverInline`, is ill-formed (`M-Flag`), and a type of a lower level is frozen before this one runs (`M-Freeze`).
/// `freeze` folds every log of a level once into the `FrozenFlags` that cross-level readers read by entity alone (`L-Freeze`).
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
/// immutable targetType = ecrs.context.addEntity(store), caseItem = ecrs.context.addEntity(store);
/// assert(apply(evaluation, caseItem, targetType, doir.core.components.ast.Flags.Packed));
/// assert(ecrs.context.getComponent!(doir.core.components.ast.Alias)(store, caseItem).target == targetType);
/// ---
module doir.core.modifiers;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.effects;
static import doir.core.components.semantics;
static import doir.core.components.source;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.limits;
static import doir.core.logs;
static import doir.core.positions;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.testing;

@nogc nothrow:

/// The pairs of flags no entity may carry both of (`M-Flag`).
static immutable ulong[2][7] contradictions = [
	[doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.NeverComptime],
	[doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.NeverInline],
	[doir.core.components.ast.Flags.RuntimeVariadic, doir.core.components.ast.Flags.AlwaysComptime],
	[doir.core.components.ast.Flags.RuntimeVariadic, doir.core.components.ast.Flags.Inline],
	[doir.core.components.ast.Flags.RuntimeVariadic, doir.core.components.ast.Flags.Flatten],
	[doir.core.components.ast.Flags.Complex, doir.core.components.ast.Flags.Union],
	[doir.core.components.ast.Flags.Complex, doir.core.components.ast.Flags.Packed],
];

/// How to fix contradictory flags (`M-Flag`).
enum contradictionHint = "remove one of the two modifiers; no type is both AlwaysComptime and NeverComptime, or Inline and NeverInline";

/// How to fix a modifier of a lower level's type (`M-Freeze`).
enum frozenHint = "make a variant of the type with std.types.distinct_copy, and modify that; a lower level's types are frozen before this level runs";

/// The flags of the flag modifiers, as `apply` takes them (`M-Flag`, `WF-Term`, `F-Pack`).
enum ulong modifierFlags = doir.core.components.ast.Flags.AlwaysComptime | doir.core.components.ast.Flags.NeverComptime
	| doir.core.components.ast.Flags.Union | doir.core.components.ast.Flags.Packed | doir.core.components.ast.Flags.ReadOnly
	| doir.core.components.ast.Flags.Inline | doir.core.components.ast.Flags.NeverInline | doir.core.components.ast.Flags.Flatten
	| doir.core.components.ast.Flags.Terminator | doir.core.components.ast.Flags.RuntimeVariadic | doir.core.components.ast.Flags.Complex;


// --- levels ------------------------------------------------------------------

/// The root of the level `e` belongs to: the root its `Parent` chain reaches, or, for an entity evaluation made, that of the declaration it was made for (`L-Tower`); invalid if it reaches none.
///
/// Params:
///   store = The ECRS entity store.
///   entity = The target entity id.
///
/// Returns: The computed result.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// assert(rootOf(store, entity) == entity);
/// ---
ecrs.registry.EntityId rootOf(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	foreach (climb; 0 .. 2 * doir.core.limits.maxChain) {
		if (auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, entity)) entity = parent.parent;
		else if (auto made = ecrs.context.findComponent!(doir.core.components.semantics.MadeFor)(store, entity)) entity = made.declaration;
		else return entity;
	}
	return ecrs.registry.invalidEntity;
}

// Where `e`'s level is among the levels, the program's 0, or `fp.pointer.notFound`.
private size_t levelIndex(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	immutable root = rootOf(*evaluation.store, entity);
	return root == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, root);
}


// --- applying ----------------------------------------------------------------

// Appends `name`'s spelling, or a description of it, to `into`; false on refusal.
private bool describe(ref const doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref fp.string.String into) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entity);
	if (name is null || evaluation.strings is null) return fp.string.concatenate(into, "this type");
	return fp.string.concatenate(into, "`") && fp.string.concatenate(into, doir.core.strings.text(*evaluation.strings, name.value)) && fp.string.concatenate(into, "`");
}

// Reports at `c` that its modifier of `target` would give it both flags of `pair`, annotating where the other was applied.
private void reportContradiction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId caseItem, ecrs.registry.EntityId target, ulong flag, ulong existing) {
	ulong other = 0;
	foreach (pair; contradictions) {
		immutable candidate = pair[0] == flag ? pair[1] : pair[1] == flag ? pair[0] : 0;
		if (candidate != 0 && (existing & candidate) != 0) {
			other = candidate;
			break;
		}
	}
	ecrs.registry.EntityId applied = ecrs.registry.invalidEntity;
	if (auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(*evaluation.store, target))
		foreach (ref entry; fp.dynarray.slice(log.entries))
			if ((entry.effect & other) != 0) applied = entry.owner;
	fp.string.String message;
	scope(exit) fp.string.free(message);
	if (!fp.string.concatenate(message, "M-Flag: this would make ") || !describe(evaluation, target, message) || !fp.string.concatenate(message, " carry two flags that contradict each other")) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[2] related = [doir.core.diagnostics.Related([target], "the type both flags would be on"), doir.core.diagnostics.Related([applied == ecrs.registry.invalidEntity ? target : applied], "the other flag is applied here")];
	cast(void) doir.core.evaluation.report(evaluation, caseItem, diagnose.Kind.error, fp.string.slice(message), contradictionHint, related[0 .. applied == ecrs.registry.invalidEntity ? 1 : 2]); // a refusal sets `refused`
}

// Reports at `c` that it modifies `target`, a type of a lower level or frozen imported file (M-Freeze, I-Import).
private void reportFrozen(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId caseItem, ecrs.registry.EntityId target, bool imported = false) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	const reason = imported ? ", a type of an imported file, which arrives frozen (I-Import)" : ", a type of a lower level, which is frozen before this level runs";
	if (!fp.string.concatenate(message, "M-Freeze: this modifies ") || !describe(evaluation, target, message) || !fp.string.concatenate(message, reason)) {
		evaluation.refused = true;
		return;
	}
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([target], imported ? "the type is declared here, in an imported file" : "the type is declared here, in a lower level")];
	cast(void) doir.core.evaluation.report(evaluation, caseItem, diagnose.Kind.error, fp.string.slice(message), frozenHint, related[]); // a refusal sets `refused`
}

private bool isValidComplexAggregate(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId target) {
	auto store = evaluation.store;
	if (doir.core.types.shapeOf(*store, target) != doir.core.types.Shape.aggregate) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) fields;
	scope(exit) fp.dynarray.free(fields);
	if (!doir.core.types.fieldsOf(evaluation, target, fields) || fp.dynarray.size(fields) != 2) return false;
	const firstDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, fields[0]);
	const secondDecl = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, fields[1]);
	if (firstDecl is null || secondDecl is null) return false;
	immutable firstType = doir.core.types.demandThrough(evaluation, firstDecl.type);
	immutable secondType = doir.core.types.demandThrough(evaluation, secondDecl.type);
	if (doir.core.types.shapeOf(*store, firstType) != doir.core.types.Shape.base) return false;
	if (!doir.core.types.equivalent(evaluation, firstType, secondType)) return false;
	return (doir.core.types.flagsAt(evaluation, firstType, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
}

/// Applies the flag modifier of `flag` from declaration `c` to what `target` stands for (`M-Flag`, `M-Alias`): an entry of its positioned log at `c`'s position, owned by `c`, and `c` made an alias of it (`A-Bind`).
/// A target of a lower level than `c`'s is `M-Freeze`, and one that would carry two contradictory flags is `M-Flag`, both reported at `c` with nothing applied.
/// Returns false for those and on a refused allocation, which sets `evaluation.refused` and applies nothing.
///
/// Params:
///   evaluation = The evaluation state.
///   caseItem = The `caseItem` argument.
///   target = The target entity or name.
///   flag = The flag bit to apply or test.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// static import doir.core.components.ast;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable targetType = ecrs.context.addEntity(store), caseItem = ecrs.context.addEntity(store), d = ecrs.context.addEntity(store);
/// assert(apply(evaluation, caseItem, targetType, doir.core.components.ast.Flags.AlwaysComptime));
/// assert(!apply(evaluation, d, targetType, doir.core.components.ast.Flags.NeverComptime));
/// ---
bool apply(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId caseItem, ecrs.registry.EntityId target, ulong flag) {
	assert(flag != 0, "applying a flag no modifier has (M-Flag)");
	assert((flag & ~modifierFlags) == 0, "applying a flag no modifier has (M-Flag)");
	assert((flag & (flag - 1)) == 0, "applying a flag no modifier has (M-Flag)");

	auto store = evaluation.store;
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, target);
		if (alias_ is null) break;
		target = alias_.target;
	}
	immutable ownRoot = rootOf(*store, caseItem), targetRoot = rootOf(*store, target);
	immutable own = ownRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, ownRoot);
	immutable targets = targetRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, targetRoot);
	if (own != fp.pointer.notFound && targets != fp.pointer.notFound && targets > own) {
		reportFrozen(evaluation, caseItem, target, false);
		return false;
	}
	if (targetRoot != ecrs.registry.invalidEntity && targetRoot != ownRoot && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, targetRoot)) {
		reportFrozen(evaluation, caseItem, target, true);
		return false;
	}
	if (flag == doir.core.components.ast.Flags.RuntimeVariadic && !doir.core.types.hasTrailingPack(evaluation, target)) {
		cast(void) doir.core.evaluation.report(evaluation, caseItem, diagnose.Kind.error, "F-Pack: `runtime_variadic` requires a function type whose final parameter is `pack`", "declare a function type ending in `rest: pack` before applying `std.functions.runtime_variadic`");
		return false;
	}
	if (flag == doir.core.components.ast.Flags.Complex && !isValidComplexAggregate(evaluation, target)) {
		cast(void) doir.core.evaluation.report(evaluation, caseItem, diagnose.Kind.error, "M-Flag: `complex` requires an aggregate with exactly two fields of the same floating-point type", "declare a struct with two floating-point fields (`real` and `imag`) before applying `std.types.complex`");
		return false;
	}
	immutable existing = doir.core.types.flagsAt(evaluation, target, doir.core.positions.end);
	immutable flags = existing | flag;
	foreach (pair; contradictions)
		if ((flags & pair[0]) != 0 && (flags & pair[1]) != 0) {
			reportContradiction(evaluation, caseItem, target, flag, existing);
			return false;
		}
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, caseItem);
	immutable at = key is null ? doir.core.positions.end : key.at;
	// A caller that owns what the core writes owns each entry too, so a re-run strips only its own (M-Flag).
	immutable owner = evaluation.logOwner == ecrs.registry.invalidEntity ? caseItem : evaluation.logOwner;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.FlagsLog)(*store, target);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, doir.core.logs.Entry!ulong([owner], at, flag))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, doir.core.logs.Entry!ulong([owner], at, flag)))
		&& doir.core.evaluation.wroteWith(evaluation, target, ecrs.registry.componentId!(doir.core.components.effects.FlagsLog)(), &doir.core.logs.removeOwnerEntries!(doir.core.components.effects.FlagsLog), &doir.core.logs.ownerHash!(doir.core.components.effects.FlagsLog))) {
		if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, caseItem, doir.core.components.ast.Alias([target])) && doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, caseItem)) {
			if (target < fp.dynarray.size(evaluation.layouts)) evaluation.layouts[target].valid = false;
			return true;
		}
		doir.core.logs.removeOwnerEntries!(doir.core.components.effects.FlagsLog)(*store, target, 0, owner);
	}
	evaluation.refused = true;
	return false;
}

/// Applies an explicit minimum alignment in bits (`alignmentBits`) from `site` to type `target` (`S-Field`, `M-Alias`, `M-Freeze`).
/// Requires a non-function type and a power-of-two `alignmentBits >= 8` at least as large as `target`'s natural alignment.
///
/// Params:
///   evaluation = Core evaluation owning the store and positions.
///   site = Call declaration invoking `set_alignment_bits`.
///   target = Type entity (or alias) to align.
///   alignmentBits = Requested minimum alignment in bits.
///
/// Returns: True on success, false on diagnostic error or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import doir.core.types;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable targetType = ecrs.context.addEntity(store), site = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, targetType) = doir.core.components.ast.TypeDefinition(32, 32);
/// assert(applyAlignment(evaluation, site, targetType, 512));
/// assert(doir.core.types.layoutOf(evaluation, targetType).get.alignment == 512);
/// ---
bool applyAlignment(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target, ulong alignmentBits) {
	auto store = evaluation.store;
	target = doir.core.types.demandThrough(evaluation, target);
	immutable shape = doir.core.types.shapeOf(*store, target);
	if (shape == doir.core.types.Shape.none || shape == doir.core.types.Shape.function_) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "S-Field: `std.types.set_alignment_bits` requires a concrete data type", "pass a struct, union, scalar, pointer, array, or vector type");
		return false;
	}
	if (alignmentBits < 8 || (alignmentBits & (alignmentBits - 1)) != 0) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "S-Field: explicit type alignment must be a power of two of at least 8 bits", "pass a power-of-two bit alignment such as 64, 128, 256, or 512");
		return false;
	}
	immutable ownRoot = rootOf(*store, site), targetRoot = rootOf(*store, target);
	immutable own = ownRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, ownRoot);
	immutable targets = targetRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, targetRoot);
	if (own != fp.pointer.notFound && targets != fp.pointer.notFound && targets > own) {
		reportFrozen(evaluation, site, target, false);
		return false;
	}
	if (targetRoot != ecrs.registry.invalidEntity && targetRoot != ownRoot && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, targetRoot)) {
		reportFrozen(evaluation, site, target, true);
		return false;
	}
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, site);
	immutable at = key is null ? doir.core.positions.end : key.at;
	immutable natural = doir.core.types.layoutOf(evaluation, target, at, doir.core.types.AlignmentMode.natural);
	if (natural.isNull) return false;
	if (alignmentBits < natural.get.alignment) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "S-Field: explicit alignment cannot be smaller than the type's natural alignment", "pass an alignment at least as large as `std.types.align_bits(T)`, or use `std.types.packed`");
		return false;
	}
	immutable owner = evaluation.logOwner == ecrs.registry.invalidEntity ? site : evaluation.logOwner;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.AlignmentLog)(*store, target);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, doir.core.logs.Entry!ulong([owner], at, alignmentBits))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, doir.core.logs.Entry!ulong([owner], at, alignmentBits)))
		&& doir.core.evaluation.wroteWith(evaluation, target, ecrs.registry.componentId!(doir.core.components.effects.AlignmentLog)(), &doir.core.logs.removeOwnerEntries!(doir.core.components.effects.AlignmentLog), &doir.core.logs.ownerHash!(doir.core.components.effects.AlignmentLog))) {
		foreach (ref cached; fp.dynarray.slice(evaluation.layouts)) cached.valid = false;
		return true;
	}
	evaluation.refused = true;
	return false;
}

/// Marks a valueless external global data declaration as thread-local (`Flags.ThreadLocal`, `MEM-TLS`, `I-Extern`), checking `M-Freeze`.
///
/// Params:
///   evaluation = Core evaluation owning the store and positions.
///   site = Call declaration invoking `std.static.thread_local`.
///   target = External global data declaration entity (or alias).
///
/// Returns: True on success, false on diagnostic failure or allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable site = ecrs.context.addEntity(store);
/// assert(!applyThreadLocal(evaluation, site, site));
/// ---
bool applyThreadLocal(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId target) {
	auto store = evaluation.store;
	target = doir.core.types.demandThrough(evaluation, target);
	if (!doir.core.types.isExternDataDeclaration(*store, target)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "MEM-TLS: `std.static.thread_local` requires a valueless external global data declaration", "declare an external pointer such as `tls_var : u64_ptr`, or use `std.static.allocate_thread_local` for defined TLS slots");
		return false;
	}
	immutable ownRoot = rootOf(*store, site), targetRoot = rootOf(*store, target);
	immutable own = ownRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, ownRoot);
	immutable targets = targetRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, targetRoot);
	if (own != fp.pointer.notFound && targets != fp.pointer.notFound && targets > own) {
		reportFrozen(evaluation, site, target, false);
		return false;
	}
	if (targetRoot != ecrs.registry.invalidEntity && targetRoot != ownRoot && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, targetRoot)) {
		reportFrozen(evaluation, site, target, true);
		return false;
	}
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, site);
	immutable at = key is null ? doir.core.positions.end : key.at;
	immutable owner = evaluation.logOwner == ecrs.registry.invalidEntity ? site : evaluation.logOwner;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.FlagsLog)(*store, target);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, doir.core.logs.Entry!ulong([owner], at, doir.core.components.ast.Flags.ThreadLocal))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, doir.core.logs.Entry!ulong([owner], at, doir.core.components.ast.Flags.ThreadLocal)))
		&& doir.core.evaluation.wroteWith(evaluation, target, ecrs.registry.componentId!(doir.core.components.effects.FlagsLog)(), &doir.core.logs.removeOwnerEntries!(doir.core.components.effects.FlagsLog), &doir.core.logs.ownerHash!(doir.core.components.effects.FlagsLog)))
		return true;
	evaluation.refused = true;
	return false;
}

/// Applies `std.targets.compile_for` from declaration `site` to what `subject` stands for (`T-Live`, `M-Alias`): appends `target` to `subject`'s positioned `OnLog`, checking `M-Freeze`.
/// Rejects namespaces and declarations in frozen lower levels or imported files; returns false on error or allocation refusal.
///
/// Params:
///   evaluation = Core evaluation owning the store and positions.
///   site = Call declaration applying `compile_for`.
///   subject = Declaration being restricted to `target`.
///   target = Target backend level root entity.
///
/// Returns: True on success, false on diagnostic failure or refusal.
/// Examples:
/// ---
/// static import doir.core.components.effects;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable site = ecrs.context.addEntity(store), decl = ecrs.context.addEntity(store), target = ecrs.context.addEntity(store);
/// assert(applyTarget(evaluation, site, decl, target));
/// assert(ecrs.context.hasComponent!(doir.core.components.effects.OnLog)(store, decl));
/// ---
bool applyTarget(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId subject, ecrs.registry.EntityId target) {
	auto store = evaluation.store;
	foreach (hop; 0 .. doir.core.limits.maxChain) {
		const alias_ = ecrs.context.findComponent!(doir.core.components.ast.Alias)(*store, subject);
		if (alias_ is null) break;
		subject = alias_.target;
	}
	if (const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, subject)) {
		if ((flags.flags & doir.core.components.ast.Flags.Namespace) != 0) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([subject], "this is a namespace")];
			cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "T-Live: a namespace cannot be passed to std.targets.compile_for", "restrict the namespace's member declarations individually instead", related[]);
			return false;
		}
	}
	immutable ownRoot = rootOf(*store, site), subjectRoot = rootOf(*store, subject);
	immutable own = ownRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, ownRoot);
	immutable subjectLevel = subjectRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, subjectRoot);
	if (own != fp.pointer.notFound && subjectLevel != fp.pointer.notFound && subjectLevel > own) {
		reportFrozen(evaluation, site, subject, false);
		return false;
	}
	if (subjectRoot != ecrs.registry.invalidEntity && subjectRoot != ownRoot && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, subjectRoot)) {
		reportFrozen(evaluation, site, subject, true);
		return false;
	}
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, site);
	immutable at = key is null ? doir.core.positions.end : key.at;
	immutable owner = evaluation.logOwner == ecrs.registry.invalidEntity ? site : evaluation.logOwner;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.OnLog)(*store, subject);
	alias Entry = doir.core.logs.Entry!(ecrs.relation.Relation!1);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, Entry([owner], at, ecrs.relation.Relation!1([target])))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, Entry([owner], at, ecrs.relation.Relation!1([target]))))
		&& doir.core.evaluation.wroteWith(evaluation, subject, ecrs.registry.componentId!(doir.core.components.effects.OnLog)(), &doir.core.logs.removeOwnerEntries!(doir.core.components.effects.OnLog), &doir.core.logs.ownerHash!(doir.core.components.effects.OnLog))) {
		return true;
	}
	evaluation.refused = true;
	return false;
}


// --- overload sets -----------------------------------------------------------

/// Whether `entity` (followed through aliases) is an overload set created by `std.functions.create_overload_set` (`TF-Overload`).
///
/// Params:
///   store = The ECRS store.
///   entity = Entity id to test.
///
/// Returns: True when `entity` names an overload set.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// assert(!isOverloadSet(store, ecrs.context.addEntity(store)));
/// ---
bool isOverloadSet(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	immutable resolved = doir.core.types.through(store, entity);
	return ecrs.context.hasComponent!(doir.core.components.effects.OverloadsLog)(store, resolved)
		|| ecrs.context.hasComponent!(doir.core.components.effects.Overloads)(store, resolved);
}

/// Creates a fresh empty overload set owned by `site`'s level (`TF-Overload`).
/// Returns `invalidEntity` on allocation refusal, setting `evaluation.refused`.
///
/// Params:
///   evaluation = Core evaluation owning the store.
///   site = Call declaration creating the overload set.
///
/// Returns: The newly created overload set entity id, or `invalidEntity`.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable set = createOverloadSet(evaluation, ecrs.context.addEntity(store));
/// assert(set != ecrs.registry.invalidEntity);
/// assert(isOverloadSet(store, set));
/// ---
ecrs.registry.EntityId createOverloadSet(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site) {
	auto store = evaluation.store;
	immutable fresh = doir.core.evaluation.createEntity(evaluation, site);
	if (fresh == ecrs.registry.invalidEntity) {
		evaluation.refused = true;
		return ecrs.registry.invalidEntity;
	}
	bool made = ecrs.context.ensureComponent!(doir.core.components.effects.OverloadsLog)(*store, fresh) !is null
		&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, fresh, doir.core.components.semantics.MadeFor([site]))
		&& doir.core.evaluation.wrote!(doir.core.components.effects.OverloadsLog)(evaluation, fresh)
		&& doir.core.evaluation.wrote!(doir.core.components.semantics.MadeFor)(evaluation, fresh);
	if (made) {
		if (const siteType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, site)) {
			immutable setType = doir.core.types.through(*store, siteType.type);
			if (setType != ecrs.registry.invalidEntity) {
				made = ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(*store, fresh, doir.core.components.ast.TypeOf([setType]))
					&& doir.core.evaluation.wrote!(doir.core.components.ast.TypeOf)(evaluation, fresh);
			}
		}
	}
	if (made) return fresh;
	if (evaluation.demand.createEntity is null) ecrs.context.removeEntity(*store, fresh);
	evaluation.refused = true;
	return ecrs.registry.invalidEntity;
}

/// Appends function `member` to overload set `setEntity` at `site`'s lexical position (`TF-Overload`, `M-Lexical`, `M-Freeze`).
/// Returns false on diagnostic failure or allocation refusal.
///
/// Params:
///   evaluation = Core evaluation owning the store and positions.
///   site = Call declaration invoking `add_overload`.
///   setEntity = Target overload set entity.
///   member = Function entity to add to the set.
///
/// Returns: True on success, false on diagnostic failure or refusal.
/// Examples:
/// ---
/// static import doir.core.components.ast;
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable site = ecrs.context.addEntity(store), fnType = ecrs.context.addEntity(store), fn = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!(doir.core.components.ast.TypeDefinition)(store, fnType);
/// ecrs.context.addComponent!(doir.core.components.ast.FunctionInputs)(store, fnType);
/// ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(store, fn, doir.core.components.ast.TypeOf([fnType]));
/// immutable set = createOverloadSet(evaluation, site);
/// assert(addOverload(evaluation, site, set, fn));
/// ---
bool addOverload(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId site, ecrs.registry.EntityId setEntity, ecrs.registry.EntityId member) {
	auto store = evaluation.store;
	immutable targetSet = doir.core.types.through(*store, setEntity);
	immutable targetMember = doir.core.types.through(*store, member);
	if (!isOverloadSet(*store, targetSet)) {
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Overload: first argument to std.functions.add_overload is not an overload set", "create an overload set with std.functions.create_overload_set first");
		return false;
	}
	doir.core.types.demand(evaluation, targetMember);
	const memberType = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, targetMember);
	immutable resolvedType = memberType is null ? ecrs.registry.invalidEntity : doir.core.types.demandThrough(evaluation, memberType.type);
	if (isOverloadSet(*store, targetMember) || resolvedType == ecrs.registry.invalidEntity
		|| doir.core.types.shapeOf(*store, resolvedType) != doir.core.types.Shape.function_) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([targetMember], "this is not a function declaration")];
		cast(void) doir.core.evaluation.report(evaluation, site, diagnose.Kind.error, "TF-Overload: std.functions.add_overload expects a function member", "pass a function declaration, not a value or another overload set", related[]);
		return false;
	}
	immutable ownRoot = rootOf(*store, site), setRoot = rootOf(*store, targetSet);
	immutable own = ownRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, ownRoot);
	immutable setLevel = setRoot == ecrs.registry.invalidEntity ? fp.pointer.notFound : doir.core.evaluation.levelOf(evaluation, setRoot);
	if (own != fp.pointer.notFound && setLevel != fp.pointer.notFound && setLevel > own) {
		reportFrozen(evaluation, site, targetSet, false);
		return false;
	}
	if (setRoot != ecrs.registry.invalidEntity && setRoot != ownRoot && ecrs.context.hasComponent!(doir.core.components.effects.FrozenRoot)(*store, setRoot)) {
		reportFrozen(evaluation, site, targetSet, true);
		return false;
	}
	const key = ecrs.context.findComponent!(doir.core.components.source.LexicalPosition)(*store, site);
	immutable at = key is null ? doir.core.positions.end : key.at;
	immutable owner = evaluation.logOwner == ecrs.registry.invalidEntity ? site : evaluation.logOwner;
	auto log = ecrs.context.ensureComponent!(doir.core.components.effects.OverloadsLog)(*store, targetSet);
	alias Entry = doir.core.logs.Entry!(ecrs.relation.Relation!1);
	if (log !is null && (evaluation.positions is null ? fp.dynarray.pushBack(log.entries, Entry([owner], at, ecrs.relation.Relation!1([targetMember])))
		: doir.core.logs.insertInOrder(*evaluation.positions, log.entries, Entry([owner], at, ecrs.relation.Relation!1([targetMember]))))
		&& doir.core.evaluation.wroteWith(evaluation, targetSet, ecrs.registry.componentId!(doir.core.components.effects.OverloadsLog)(), &doir.core.logs.removeOwnerEntries!(doir.core.components.effects.OverloadsLog), &doir.core.logs.ownerHash!(doir.core.components.effects.OverloadsLog))) {
		return true;
	}
	evaluation.refused = true;
	return false;
}

private bool appendUnique(ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) items, ecrs.registry.EntityId entity) {
	foreach (existing; fp.dynarray.slice(items))
		if (existing == entity) return true;
	return fp.dynarray.pushBack(items, entity);
}

/// Collects the member functions of overload set `setEntity` visible at `at`, in lexical order, deduplicated (`TF-Overload`, `M-Lexical`).
///
/// Params:
///   evaluation = Core evaluation owning the store and optional query hook.
///   setEntity = Overload set entity.
///   at = Lexical position of the call site.
///   outMembers = Appends visible member function entities here.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.positions;
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// fp.dynarray.DynamicArray!(ecrs.registry.EntityId) members;
/// scope(exit) fp.dynarray.free(members);
/// assert(overloadsAt(evaluation, ecrs.context.addEntity(store), doir.core.positions.end, members));
/// assert(fp.dynarray.size(members) == 0);
/// ---
bool overloadsAt(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId setEntity, doir.core.positions.Position at, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) outMembers) {
	immutable targetSet = doir.core.types.through(*evaluation.store, setEntity);
	if (evaluation.demand.readOverloads !is null)
		return evaluation.demand.readOverloads(evaluation.demand.context, targetSet, at, outMembers);
	if (const frozen = ecrs.context.findComponent!(doir.core.components.effects.Overloads)(*evaluation.store, targetSet)) {
		foreach (member; fp.dynarray.slice(frozen.related))
			if (!appendUnique(outMembers, member)) {
				evaluation.refused = true;
				return false;
			}
		return true;
	}
	bool ok = true;
	if (evaluation.positions !is null) {
		doir.core.logs.fold!(doir.core.components.effects.OverloadsLog, ecrs.relation.Relation!1)(*evaluation.store, *evaluation.positions, targetSet, at, (ref const ecrs.relation.Relation!1 added) {
			if (ok && !appendUnique(outMembers, added.related[0])) ok = false;
		});
	} else if (at == doir.core.positions.end) {
		if (const log = ecrs.context.findComponent!(doir.core.components.effects.OverloadsLog)(*evaluation.store, targetSet))
			foreach (ref entry; fp.dynarray.slice(log.entries))
				if (ok && !appendUnique(outMembers, entry.effect.related[0])) ok = false;
	}
	if (!ok) evaluation.refused = true;
	return ok;
}


// --- freezing ----------------------------------------------------------------

/// Folds the flags log of every entity of the level rooted at `root` into its `FrozenFlags`, the flags with every modifier applied, which readers across levels read by entity alone (`L-Freeze`, `M-Freeze`).
/// Returns false on a refused allocation, which sets `evaluation.refused`; the entities frozen before it keep their `FrozenFlags`.
///
/// Params:
///   evaluation = The evaluation state.
///   root = The file or block root entity id.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(freeze(evaluation, ecrs.context.addEntity(store)));
/// ---
bool freeze(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root) {
	auto store = evaluation.store;
	if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenRoot)(*store, root, doir.core.components.effects.FrozenRoot.init)
		|| !doir.core.evaluation.wrote!(doir.core.components.effects.FrozenRoot)(evaluation, root)) {
		evaluation.refused = true;
		return false;
	}
	immutable flagsId = ecrs.registry.componentId!(doir.core.components.effects.FlagsLog)();
	if (auto storage = flagsId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, flagsId)) {
		// Every entity with a log, former results included, which have no place in the tree but a level all the same.
		foreach (entity; ecrs.storage.slotOwnersOf(*storage)) {
			if (entity == ecrs.registry.invalidEntity || rootOf(*store, entity) != root) continue;
			immutable flags = doir.core.types.flagsAt(evaluation, entity, doir.core.positions.end);
			if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenFlags)(*store, entity, doir.core.components.effects.FrozenFlags(flags)) || !doir.core.evaluation.wrote!(doir.core.components.effects.FrozenFlags)(evaluation, entity)) {
				evaluation.refused = true;
				return false;
			}
		}
	}
	immutable overloadsId = ecrs.registry.componentId!(doir.core.components.effects.OverloadsLog)();
	if (auto storage = overloadsId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, overloadsId)) {
		foreach (entity; ecrs.storage.slotOwnersOf(*storage)) {
			if (entity == ecrs.registry.invalidEntity || rootOf(*store, entity) != root) continue;
			doir.core.components.effects.Overloads frozen;
			bool owned = true;
			scope(exit) if (owned) frozen.finalize();
			if (!overloadsAt(evaluation, entity, doir.core.positions.end, frozen.related)) return false;
			if (!ecrs.context.setComponent!(doir.core.components.effects.Overloads)(*store, entity, frozen)
				|| !doir.core.evaluation.wrote!(doir.core.components.effects.Overloads)(evaluation, entity)) {
				evaluation.refused = true;
				return false;
			}
			owned = false;
		}
	}
	immutable alignId = ecrs.registry.componentId!(doir.core.components.effects.AlignmentLog)();
	if (auto storage = alignId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *store, alignId)) {
		foreach (entity; ecrs.storage.slotOwnersOf(*storage)) {
			if (entity == ecrs.registry.invalidEntity || rootOf(*store, entity) != root) continue;
			immutable alignBits = doir.core.types.explicitAlignmentAt(evaluation, entity, doir.core.positions.end);
			if (!ecrs.context.setComponent!(doir.core.components.effects.FrozenAlignment)(*store, entity, doir.core.components.effects.FrozenAlignment(alignBits))
				|| !doir.core.evaluation.wrote!(doir.core.components.effects.FrozenAlignment)(evaluation, entity)) {
				evaluation.refused = true;
				return false;
			}
		}
	}
	return true;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	static import doir.core.parse;

	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		ecrs.registry.EntityId root;
	}

	private void setUp(ref Fixture fixture, const(char)[] text, const(char)[] lower = null) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.root = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, text).get.root;
		assert(doir.core.evaluation.addLevel(fixture.evaluation, fixture.root), "doir.core.evaluation.addLevel(f.evaluation, f.root)");

		if (lower !is null) assert(doir.core.evaluation.addLevel(fixture.evaluation, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, lower).get.root), "add lower level");
	}

	private void tearDown(ref Fixture fixture) {
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	private ecrs.registry.EntityId entry(ref Fixture fixture, ecrs.registry.EntityId block, size_t i) {
		return ecrs.context.getComponent!(doir.core.components.ast.Block)(fixture.store, block).related[i];
	}

	private doir.core.positions.Position keyOf(ref Fixture fixture, ecrs.registry.EntityId entity) {
		return ecrs.context.getComponent!(doir.core.components.source.LexicalPosition)(fixture.store, entity).at;
	}
}

@system unittest { // seeded: applications in any demand order are read in lexical order, idempotent and commuting, and a refused one applies nothing
	static import fp.algorithms;
	enum targets = 3, appliers = 10;
	static immutable uint[6] flags = [doir.core.components.ast.Flags.Packed, doir.core.components.ast.Flags.Union, doir.core.components.ast.Flags.ReadOnly,
		doir.core.components.ast.Flags.AlwaysComptime, doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.Flatten];
	auto random = fp.algorithms.createRandom(0x30D1);
	foreach (round; 0 .. 60) {
		Fixture fixture;
		setUp(fixture, "t0 : type = {}\nt1 : type = {}\nt2 : type = {}\nc0 : T\nc1 : T\nc2 : T\nc3 : T\nc4 : T\nc5 : T\nc6 : T\nc7 : T\nc8 : T\nc9 : T\n");
		scope(exit) tearDown(fixture);
		size_t[appliers] target;
		uint[appliers] flag;
		bool[appliers] applied;
		size_t[appliers] order;
		foreach (i; 0 .. appliers) {
			target[i] = fp.algorithms.randomBelow(random, targets);
			flag[i] = flags[fp.algorithms.randomBelow(random, flags.length)];
			order[i] = i;
		}
		foreach (i; 0 .. appliers) {
			immutable j = i + fp.algorithms.randomBelow(random, appliers - i);
			immutable swapped = order[i];
			order[i] = order[j];
			order[j] = swapped;
		}
		// Demand evaluates the applications in a random order, some refused, each retried until it applies.
		foreach (i; order) {
			immutable caseItem = entry(fixture, fixture.root, targets + i), targetType = entry(fixture, fixture.root, target[i]);
			for (;;) {
				auto log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(fixture.store, targetType);
				immutable before = log is null ? 0 : fp.dynarray.size(log.entries);
				auto allocator = fp.testing.limitAllocations(fp.algorithms.randomBelow(random, 3) == 0 ? fp.algorithms.randomBelow(random, 2) : size_t.max);
				immutable ok = apply(fixture.evaluation, caseItem, targetType, flag[i]);
				fp.testing.restoreAllocator(allocator);
				log = ecrs.context.findComponent!(doir.core.components.effects.FlagsLog)(fixture.store, targetType);
				immutable after = log is null ? 0 : fp.dynarray.size(log.entries);
				if (ok) {
					assert(after == before + 1, "after == before + 1");
					assert(ecrs.context.getComponent!(doir.core.components.ast.Alias)(fixture.store, caseItem).target == targetType, "ecrs.context.getComponent!(doir.core.components.ast.Alias)(f....");

					break;
				}
				assert(fixture.evaluation.refused, "a refused application applies nothing");
				assert(after == before, "a refused application applies nothing");
				assert(!ecrs.context.hasComponent!(doir.core.components.ast.Alias)(fixture.store, caseItem), "a refused application applies nothing");

				fixture.evaluation.refused = false;
			}
			applied[i] = true;
		}
		assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

		// A read at each applier's position sees exactly the applications above it (M-Lexical).
		foreach (k; 0 .. appliers + 1) {
			immutable at = k == appliers ? doir.core.positions.end : keyOf(fixture, entry(fixture, fixture.root, targets + k));
			foreach (targetType; 0 .. targets) {
				uint expected = 0;
				foreach (i; 0 .. (k == appliers ? appliers : k)) {
					if (target[i] == targetType) expected |= flag[i];
				}
				assert(doir.core.types.flagsAt(fixture.evaluation, entry(fixture, fixture.root, targetType), at) == expected, "doir.core.types.flagsAt(f.evaluation, entry(f, f.root, t), at...");

			}
		}
		// Freezing folds each log once (L-Freeze).
		assert(freeze(fixture.evaluation, fixture.root), "freeze(f.evaluation, f.root)");

		foreach (targetType; 0 .. targets) {
			const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenFlags)(fixture.store, entry(fixture, fixture.root, targetType));
			assert((frozen is null) == (doir.core.types.flagsAt(fixture.evaluation, entry(fixture, fixture.root, targetType), doir.core.positions.end) == 0 && !ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(fixture.store, entry(fixture, fixture.root, targetType))), "(frozen is null) == (doir.core.types.flagsAt(f.evaluation, en...");

			if (frozen !is null) assert(frozen.flags == doir.core.types.flagsAt(fixture.evaluation, entry(fixture, fixture.root, targetType), doir.core.positions.end), "frozen flags match end-of-level flags");
		}
	}
}

@system unittest { // reports: contradictory flags annotate the other application, a lower level's type is frozen, and a modifier through an alias modifies its target
	Fixture fixture;
	setUp(fixture, "t : type = {}\nview : alias = t\nfirst : T\nsecond : T\nthird : T\nfourth : T\n", "lower : type = {}\n");
	scope(exit) tearDown(fixture);
	immutable targetType = entry(fixture, fixture.root, 0), view = entry(fixture, fixture.root, 1), first = entry(fixture, fixture.root, 2), second = entry(fixture, fixture.root, 3), third = entry(fixture, fixture.root, 4), fourth = entry(fixture, fixture.root, 5);
	ecrs.context.addComponent!(doir.core.components.ast.Alias)(fixture.store, view).target = targetType;
	assert(apply(fixture.evaluation, first, view, doir.core.components.ast.Flags.AlwaysComptime), "apply(f.evaluation, first, view, doir.core.components.ast.Fla...");

	assert(doir.core.types.flagsAt(fixture.evaluation, targetType, doir.core.positions.end) == doir.core.components.ast.Flags.AlwaysComptime, "a modifier through an alias modifies its target (M-Alias)");
	assert(!apply(fixture.evaluation, second, targetType, doir.core.components.ast.Flags.NeverComptime), "!apply(f.evaluation, second, t, doir.core.components.ast.Flag...");

	auto contradiction = fixture.evaluation.diagnostics[0];
	assert(fp.string.slice(contradiction.message) == "M-Flag: this would make `t` carry two flags that contradict each other", "fp.string.slice(contradiction.message) == \"M-Flag: this woul...");
	assert(fp.string.slice(contradiction.hint) == contradictionHint, "fp.string.slice(contradiction.hint) == contradictionHint");

	assert(contradiction.subject == second, "contradiction.subject == second");
	assert(contradiction.annotations[0].target == targetType, "contradiction.annotations[0].target == t");
	assert(contradiction.annotations[1].target == first, "contradiction.annotations[1].target == first");

	assert(apply(fixture.evaluation, third, targetType, doir.core.components.ast.Flags.Inline), "apply(f.evaluation, third, t, doir.core.components.ast.Flags....");
	assert(!apply(fixture.evaluation, fourth, targetType, doir.core.components.ast.Flags.NeverInline), "!apply(f.evaluation, fourth, t, doir.core.components.ast.Flag...");

	immutable lower = entry(fixture, fixture.evaluation.levels[1], 0);
	assert(!apply(fixture.evaluation, fourth, lower, doir.core.components.ast.Flags.Packed), "!apply(f.evaluation, fourth, lower, doir.core.components.ast....");

	auto frozen = fixture.evaluation.diagnostics[fp.dynarray.size(fixture.evaluation.diagnostics) - 1];
	assert(fp.string.slice(frozen.message) == "M-Freeze: this modifies `lower`, a type of a lower level, which is frozen before this level runs", "fp.string.slice(frozen.message) == \"M-Freeze: this modifies ...");
	assert(fp.string.slice(frozen.hint) == frozenHint, "fp.string.slice(frozen.hint) == frozenHint");

	assert(frozen.subject == fourth, "frozen.subject == fourth");
	assert(frozen.annotations[0].target == lower, "frozen.annotations[0].target == lower");

	assert(!ecrs.context.hasComponent!(doir.core.components.effects.FlagsLog)(fixture.store, lower), "!ecrs.context.hasComponent!(doir.core.components.effects.Flag...");

}

@system unittest { // the floor's modifiers fold through the bootstrap, and the declaration aliases what it modified (A-Bind)
	static import doir.core.semantics;
	Fixture fixture;
	setUp(fixture, "t : type = {}\n_ : type = compiler.never_comptime(t)\n_ : type = compiler.always_inline(t)\n", "type : type = {}\ncompiler : namespace = {\n\tnever_comptime : type\n\talways_inline : type\n}\n");
	scope(exit) tearDown(fixture);
	immutable targetType = entry(fixture, fixture.root, 0);
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, fixture.root, 1), null), "doir.core.semantics.evaluate(f.evaluation, entry(f, f.root, 1...");
	assert(doir.core.semantics.evaluate(fixture.evaluation, entry(fixture, fixture.root, 2), null), "doir.core.semantics.evaluate(f.evaluation, entry(f, f.root, 2...");

	assert(doir.core.types.flagsAt(fixture.evaluation, targetType, doir.core.positions.end) == (doir.core.components.ast.Flags.NeverComptime | doir.core.components.ast.Flags.Inline), "doir.core.types.flagsAt(f.evaluation, t, doir.core.positions....");

	assert(doir.core.types.flagsAt(fixture.evaluation, targetType, keyOf(fixture, entry(fixture, fixture.root, 2))) == doir.core.components.ast.Flags.NeverComptime, "doir.core.types.flagsAt(f.evaluation, t, keyOf(f, entry(f, f....");

	assert(ecrs.context.getComponent!(doir.core.components.ast.Alias)(fixture.store, entry(fixture, fixture.root, 1)).target == targetType, "ecrs.context.getComponent!(doir.core.components.ast.Alias)(f....");

	assert(fp.dynarray.size(fixture.evaluation.diagnostics) == 0, "fp.dynarray.size(f.evaluation.diagnostics) == 0");

}

@system unittest { // applyAlignment enforces M-Lexical, M-Freeze, S-Struct distinction, power-of-two >= natural, and L-Freeze
	Fixture fixture;
	setUp(fixture, "u8 : type = {}\nu32 : type = {}\ns1 : type = {\n\ta : u8\n\tb : u32\n}\ns2 : type = {\n\ta : u8\n\tb : u32\n}\nf : type = (x: u8) -> u8\nm1 : type = {}\nm2 : type = {}\n", "lower : type = {}\n");
	scope(exit) tearDown(fixture);
	immutable u8 = entry(fixture, fixture.root, 0);
	immutable u32 = entry(fixture, fixture.root, 1);
	immutable firstStruct = entry(fixture, fixture.root, 2);
	immutable secondStruct = entry(fixture, fixture.root, 3);
	immutable fnType = entry(fixture, fixture.root, 4);
	immutable firstSite = entry(fixture, fixture.root, 5);
	immutable secondSite = entry(fixture, fixture.root, 6);
	ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(fixture.store, u8) = doir.core.components.ast.TypeDefinition(8, 8);
	ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(fixture.store, u32) = doir.core.components.ast.TypeDefinition(32, 32);
	ecrs.context.removeComponent!(doir.core.components.ast.Block)(fixture.store, u8);
	ecrs.context.removeComponent!(doir.core.components.ast.Block)(fixture.store, u32);

	assert(doir.core.types.equivalent(fixture.evaluation, firstStruct, secondStruct), "unaligned structs start structurally equivalent");
	assert(applyAlignment(fixture.evaluation, secondSite, firstStruct, 512), "raises struct alignment to 512 bits");
	assert(applyAlignment(fixture.evaluation, firstSite, firstStruct, 256), "earlier position sets 256 bits out of order");
	// M-Lexical: reading at secondSite sees only 256 bits; reading at end sees max(256, 512) = 512 bits.
	assert(doir.core.types.layoutOf(fixture.evaluation, firstStruct, keyOf(fixture, firstSite)).get == doir.core.types.Layout(64, 32), "before firstSite sees natural layout");
	assert(doir.core.types.layoutOf(fixture.evaluation, firstStruct, keyOf(fixture, secondSite)).get == doir.core.types.Layout(256, 256), "at secondSite sees 256-bit alignment");
	assert(doir.core.types.layoutOf(fixture.evaluation, firstStruct, doir.core.positions.end).get == doir.core.types.Layout(512, 512), "at end sees 512-bit alignment");
	assert(!doir.core.types.equivalent(fixture.evaluation, firstStruct, secondStruct), "S-Struct distinguishes differently aligned structs");

	// Validation errors: non-power-of-two, < 8, < natural alignment, function type, and frozen lower level.
	assert(!applyAlignment(fixture.evaluation, secondSite, secondStruct, 24), "rejects non-power-of-two alignment");
	assert(!applyAlignment(fixture.evaluation, secondSite, secondStruct, 4), "rejects sub-byte alignment");
	assert(!applyAlignment(fixture.evaluation, secondSite, u32, 16), "rejects alignment below natural alignment");
	assert(!applyAlignment(fixture.evaluation, secondSite, fnType, 64), "rejects function type");
	immutable lower = entry(fixture, fixture.evaluation.levels[1], 0);
	assert(!applyAlignment(fixture.evaluation, secondSite, lower, 64), "rejects frozen lower-level type");

	assert(freeze(fixture.evaluation, fixture.root), "freezes level including AlignmentLog");
	const frozen = ecrs.context.findComponent!(doir.core.components.effects.FrozenAlignment)(fixture.store, firstStruct);
	assert(frozen !is null, "FrozenAlignment component exists after freeze");
	assert(frozen.alignmentBits == 512, "FrozenAlignment records folded alignment");
}

@system unittest { // applyThreadLocal marks extern data pointers and rejects non-externs and frozen lower levels
	static import doir.core.components.types;
	Fixture fixture;
	setUp(fixture, "u32 : type = {}\np32 : type = compiler.pointer(u32)\next_tls : p32\nnot_ptr : u32\nval_decl : u32 = {}\nsite : type = {}\n", "lu : type = {}\nlp : type = compiler.pointer(lu)\nlower_ext : lp\n");
	scope(exit) tearDown(fixture);
	immutable p32 = entry(fixture, fixture.root, 1);
	immutable extTls = entry(fixture, fixture.root, 2);
	immutable notPtr = entry(fixture, fixture.root, 3);
	immutable valDecl = entry(fixture, fixture.root, 4);
	immutable site = entry(fixture, fixture.root, 5);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(fixture.store, p32, doir.core.components.ast.TypeDefinition(64, 64));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(fixture.store, p32, doir.core.components.types.PointerInformation([entry(fixture, fixture.root, 0)], 0, doir.core.components.types.PointerKind.pointer));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(fixture.store, extTls, doir.core.components.ast.TypeOf([p32]));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(fixture.store, notPtr, doir.core.components.ast.TypeOf([entry(fixture, fixture.root, 0)]));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(fixture.store, valDecl, doir.core.components.ast.TypeOf([entry(fixture, fixture.root, 0)]));

	assert(applyThreadLocal(fixture.evaluation, site, extTls), "marks extern pointer declaration as thread-local");
	assert((doir.core.types.flagsAt(fixture.evaluation, extTls, doir.core.positions.end) & doir.core.components.ast.Flags.ThreadLocal) != 0, "Flags.ThreadLocal is visible after applyThreadLocal");
	assert(!applyThreadLocal(fixture.evaluation, site, notPtr), "rejects non-pointer valueless declaration");
	assert(!applyThreadLocal(fixture.evaluation, site, valDecl), "rejects non-valueless declaration");

	immutable lowerPtr = entry(fixture, fixture.evaluation.levels[1], 1);
	immutable lowerExt = entry(fixture, fixture.evaluation.levels[1], 2);
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(fixture.store, lowerPtr, doir.core.components.ast.TypeDefinition(64, 64));
	cast(void) ecrs.context.setComponent!(doir.core.components.types.PointerInformation)(fixture.store, lowerPtr, doir.core.components.types.PointerInformation([entry(fixture, fixture.evaluation.levels[1], 0)], 0, doir.core.components.types.PointerKind.pointer));
	cast(void) ecrs.context.setComponent!(doir.core.components.ast.TypeOf)(fixture.store, lowerExt, doir.core.components.ast.TypeOf([lowerPtr]));
	assert(!applyThreadLocal(fixture.evaluation, site, lowerExt), "M-Freeze rejects modifying lower-level extern declaration");
}

@system unittest { // runtime_variadic requires trailing pack, distinguishes function types, and contradicts always_comptime/always_inline/flatten
	static import doir.core.semantics;
	Fixture fixture;
	setUp(fixture,
		"v_t : type = (n: u64, rest: pack) -> u64\n"
		~ "v_plain : type = (n: u64, rest: pack) -> u64\n"
		~ "bad_t : type = (n: u64) -> u64\n"
		~ "_ : type = compiler.runtime_variadic(v_t)\n"
		~ "s_bad : type = {}\ns_ct : type = {}\ns_in : type = {}\ns_fl : type = {}\n",
		"type : type = {}\npack : type = {}\nu64 : type = {}\ncompiler : namespace = {\n\truntime_variadic : type\n\talways_comptime : type\n\talways_inline : type\n\talways_inline_recursively : type\n}\n");
	scope(exit) tearDown(fixture);
	immutable varType = entry(fixture, fixture.root, 0);
	immutable plainType = entry(fixture, fixture.root, 1);
	immutable badType = entry(fixture, fixture.root, 2);
	immutable applyDecl = entry(fixture, fixture.root, 3);
	immutable badSite = entry(fixture, fixture.root, 4);
	immutable ctSite = entry(fixture, fixture.root, 5);
	immutable inSite = entry(fixture, fixture.root, 6);
	immutable flSite = entry(fixture, fixture.root, 7);

	assert(doir.core.semantics.evaluate(fixture.evaluation, applyDecl, null), "runtime_variadic applies cleanly to trailing-pack function type");
	assert(doir.core.types.isRuntimeVariadicFunctionType(fixture.evaluation, varType), "isRuntimeVariadicFunctionType returns true");
	assert(doir.core.types.runtimeVariadicFixedCount(fixture.evaluation, varType) == 1, "runtimeVariadicFixedCount excludes trailing pack");
	assert(!doir.core.types.equivalent(fixture.evaluation, varType, plainType), "runtime_variadic distinguishes function types structurally");

	assert(!apply(fixture.evaluation, badSite, badType, doir.core.components.ast.Flags.RuntimeVariadic), "rejects non-pack function type");
	assert(!apply(fixture.evaluation, ctSite, varType, doir.core.components.ast.Flags.AlwaysComptime), "rejects runtime_variadic + always_comptime");
	assert(!apply(fixture.evaluation, inSite, varType, doir.core.components.ast.Flags.Inline), "rejects runtime_variadic + always_inline");
	assert(!apply(fixture.evaluation, flSite, varType, doir.core.components.ast.Flags.Flatten), "rejects runtime_variadic + always_inline_recursively");
}
