/// The bootstrap (`H-Boot`): the level-0 builtins the core folds itself, as a declaration that calls one is evaluated, in lexical order (`C-Order`).
/// The floor's modifiers, `compiler.always_inline`, `share_body_across_values` and `never_comptime`, apply their flags (`M-Flag`).
/// `compiler.base_type`, `comptime_base_type`, `signed_base_type` and `float_base_type` make the declaration a base type of the layout their constant arguments give (`S-Numeric`, `M-Distinct`), and `compiler.pointer` hands back the pointer type to its argument, one per pointee (`M-Ctor`, `TF-Memo`), which the declaration becomes an alias of (`A-Bind`).
/// The builtin block's `type`, `block`, `deduced_type` and `pack` get their reserved discriminators when they are evaluated.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store), null) == Folded.notBootstrap);
/// ---
module doir.core.bootstrap;

static import fp.dynarray;
static import fp.pointer;
version(unittest) static import fp.testing;

static import diagnose;

static import ecrs.context;

static import doir.core.builders;
static import doir.core.strings;
static import doir.core.evaluation;
static import doir.core.modifiers;
static import doir.core.resolution;
static import doir.core.types;
static import doir.core.components.ast;
static import doir.core.components.types;
static import doir.core.components.semantics;

public import ecrs.registry : EntityId, invalidEntity;

@nogc nothrow:

/// The builtins the bootstrap folds.
enum Builtin : ubyte {
	none, /// Not a bootstrap builtin.
	baseType, /// `compiler.base_type(size_bits, align_bits)`.
	comptimeBaseType, /// `compiler.comptime_base_type`: as `base_type`, AlwaysComptime with a fresh discriminator.
	signedBaseType, /// `compiler.signed_base_type`: `Signed`, and the signed discriminator (`S-Numeric`).
	floatBaseType, /// `compiler.float_base_type`: `Float`, and the float discriminator (`S-Numeric`).
	pointer, /// `compiler.pointer(T)`, the pointer to `T` (`M-Ctor`).
	alwaysInline, /// `compiler.always_inline(t)`, the floor's `Inline` modifier (`M-Flag`).
	shareBodyAcrossValues, /// `compiler.share_body_across_values(t)`, the floor's `SharedBody` modifier (`M-Flag`, `C-SharedBody`).
	neverComptime, /// `compiler.never_comptime(t)`, the floor's `NeverComptime` modifier (`M-Flag`).
}

private static immutable string[Builtin.max + 1] builtinNames = ["", "base_type", "comptime_base_type", "signed_base_type", "float_base_type", "pointer", "always_inline", "share_body_across_values", "never_comptime"];

// The flag each floor modifier applies, 0 for a builtin that is no modifier.
private static immutable uint[Builtin.max + 1] modifierFlag = [0, 0, 0, 0, 0, 0, doir.core.components.ast.Flags.Inline, doir.core.components.ast.Flags.SharedBody, doir.core.components.ast.Flags.NeverComptime];

/// How `fold` went.
enum Folded : ubyte {
	notBootstrap, /// The declaration calls no bootstrap builtin.
	folded, /// It is now what the builtin made.
	failed, /// The call cannot fold, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// An argument is not a constant the core folds yet.
}

/// Which bootstrap builtin `callee` is: a declaration of the builtin block's `compiler` namespace with one of their names.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(builtinOf(evaluation, ecrs.context.addEntity(store)) == Builtin.none);
/// ---
Builtin builtinOf(ref doir.core.evaluation.Evaluation evaluation, EntityId callee) {
	auto store = evaluation.store;
	auto levels = fp.dynarray.slice(evaluation.levels);
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, callee);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, callee);
	if (name is null || parent is null || levels.length == 0 || evaluation.strings is null) return Builtin.none;
	auto namespace = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	auto above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	if (namespace is null || above is null || above.parent != levels[$ - 1] || doir.core.strings.text(*evaluation.strings, namespace.value) != "compiler") return Builtin.none;
	const spelled = doir.core.strings.text(*evaluation.strings, name.value);
	foreach (i, builtin; builtinNames)
		if (i != 0 && spelled == builtin) return cast(Builtin) i;
	return Builtin.none;
}

// The constant `argument` stands for: a declaration bound to an integer literal; null if it is not one.
private const(doir.core.components.ast.ConstantVal)* constantOf(ref doir.core.evaluation.Evaluation evaluation, EntityId argument) {
	auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*evaluation.store, argument);
	return value !is null && value.kind == doir.core.components.ast.ConstantVal.Kind.integer ? value : null;
}

// Makes `declaration` the base type `builtin` gives for its two constant arguments.
private Folded foldBaseType(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, Builtin builtin, const(EntityId)[] arguments) {
	auto store = evaluation.store;
	if (arguments.length != 2) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "H-Boot: a base type is made from two arguments, its size and its alignment in bits", "pass the size and the alignment, each a name bound to an integer literal"); // a refusal sets `refused`
		return Folded.failed;
	}
	auto size = constantOf(evaluation, arguments[0]), alignment = constantOf(evaluation, arguments[1]);
	if (size is null || alignment is null) return Folded.pending;
	// A layout is held in the host's words (`TypeDefinition`), so one wider than they reach is refused rather than truncated.
	if (size.integerValue > size_t.max || alignment.integerValue > size_t.max || alignment.integerValue == 0) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "H-Boot: this base type's size or alignment is zero or wider than the compiler's host word", "give a nonzero alignment, and a size and alignment the host's words can count, in bits"); // a refusal sets `refused`
		return Folded.failed;
	}
	size_t unique = doir.core.components.ast.ReservedUnique.structural;
	uint flags = 0;
	final switch (builtin) {
		case Builtin.none, Builtin.pointer, Builtin.alwaysInline, Builtin.shareBodyAcrossValues, Builtin.neverComptime: assert(false, "doir.core.bootstrap: folding a base type from no base type builtin");
		case Builtin.baseType: break;
		case Builtin.comptimeBaseType:
			unique = doir.core.types.freshUnique(evaluation);
			flags = doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime;
			break;
		case Builtin.signedBaseType:
			unique = doir.core.components.ast.ReservedUnique.signed;
			flags = doir.core.components.ast.Flags.Signed;
			break;
		case Builtin.floatBaseType:
			unique = doir.core.components.ast.ReservedUnique.float_;
			flags = doir.core.components.ast.Flags.Float;
			break;
	}
	if (ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, declaration, doir.core.components.ast.TypeDefinition(cast(size_t) size.integerValue, cast(size_t) alignment.integerValue, unique))
		&& (flags == 0 || doir.core.builders.addFlags(*store, declaration, flags))) return Folded.folded;
	evaluation.refused = true;
	return Folded.failed;
}

/// The bits of a pointer on the machine the core runs on (`T-Intrinsic`, `H-Target`).
enum ulong pointerBits = size_t.sizeof * 8;

// Makes `declaration` an alias of the pointer to its argument, made once per pointee (M-Ctor, TF-Memo, A-Bind).
private Folded foldPointer(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, EntityId callee, const(EntityId)[] arguments) {
	auto store = evaluation.store;
	if (arguments.length == 1) doir.core.types.demand(evaluation, arguments[0]);
	if (arguments.length != 1 || doir.core.types.shapeOf(*store, arguments[0]) == doir.core.types.Shape.none) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "M-Ctor: a pointer is made from one type", "pass the type the pointer points to"); // a refusal sets `refused`
		return Folded.failed;
	}
	EntityId pointer = doir.core.types.formerResult(*store, callee, arguments);
	if (pointer == invalidEntity) {
		pointer = ecrs.context.addEntity(*store);
		immutable made = pointer != invalidEntity
			&& ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, pointer, doir.core.components.ast.TypeDefinition(cast(size_t) pointerBits, cast(size_t) pointerBits))
			&& ecrs.context.setComponent!(doir.core.components.types.Pointer)(*store, pointer, doir.core.components.types.Pointer([arguments[0]], 0))
			&& ecrs.context.setComponent!(doir.core.components.semantics.MadeFor)(*store, pointer, doir.core.components.semantics.MadeFor([declaration]))
			&& doir.core.types.rememberFormerResult(*store, callee, arguments, pointer);
		if (!made) {
			evaluation.refused = true;
			return Folded.failed;
		}
	}
	if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, declaration, doir.core.components.ast.Alias([pointer]))) return Folded.folded;
	evaluation.refused = true;
	return Folded.failed;
}

/// Folds `declaration` if it calls a bootstrap builtin, its callee and arguments already resolved (`H-Boot`).
/// The arguments must be names bound to integer literals, or a type for `pointer`; one that is a constant the core cannot fold yet leaves it `Folded.pending`.
/// Returns `Folded.failed` for a call that cannot fold, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(fold(evaluation, ecrs.context.addEntity(store), null) == Folded.notBootstrap);
/// ---
Folded fold(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration, doir.core.evaluation.ReadLog* log) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null) return Folded.notBootstrap;
	immutable builtin = builtinOf(evaluation, call.callee);
	if (builtin == Builtin.none) return Folded.notBootstrap;
	if (!doir.core.evaluation.read(evaluation, log, call.callee)) return Folded.failed;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	auto arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (modifierFlag[builtin] != 0) {
		if (arguments.length != 1) {
			cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "M-Flag: a modifier is applied to one type", "pass the one type to modify"); // a refusal sets `refused`
			return Folded.failed;
		}
		return doir.core.modifiers.apply(evaluation, declaration, arguments[0], modifierFlag[builtin]) ? Folded.folded : Folded.failed;
	}
	return builtin == Builtin.pointer ? foldPointer(evaluation, declaration, call.callee, arguments) : foldBaseType(evaluation, declaration, builtin, arguments);
}

/// Gives a declaration of the builtin block's root named `type`, `block`, `deduced_type` or `pack` its reserved discriminator, and `Comptime` and `AlwaysComptime` (Part I §7, `M-Distinct`); other declarations are left alone.
/// Returns false on a refused allocation, which sets `evaluation.refused`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(reserveBuiltinType(evaluation, ecrs.context.addEntity(store)));
/// ---
bool reserveBuiltinType(ref doir.core.evaluation.Evaluation evaluation, EntityId declaration) {
	auto store = evaluation.store;
	auto levels = fp.dynarray.slice(evaluation.levels);
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, declaration);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	auto definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, declaration);
	if (name is null || parent is null || definition is null || levels.length == 0 || parent.parent != levels[$ - 1] || evaluation.strings is null) return true;
	static immutable string[4] names = ["type", "deduced_type", "block", "pack"];
	static immutable doir.core.components.ast.ReservedUnique[4] uniques = [doir.core.components.ast.ReservedUnique.type, doir.core.components.ast.ReservedUnique.deducedType, doir.core.components.ast.ReservedUnique.block, doir.core.components.ast.ReservedUnique.pack];
	const spelled = doir.core.strings.text(*evaluation.strings, name.value);
	foreach (i, n; names)
		if (spelled == n) {
			ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(*store, declaration).unique = uniques[i];
			if (doir.core.builders.addFlags(*store, declaration, doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) return true;
			evaluation.refused = true;
			return false;
		}
	return true;
}
