/// The bootstrap (`H-Boot`): the level-0 builtins the core folds itself, as a declaration that calls one is evaluated, in lexical order (`C-Order`).
/// The floor's modifiers, `compiler.always_inline` and `never_comptime`, apply their flags (`M-Flag`).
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

static import diagnose;
static import doir.core.builders;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.components.types;
static import doir.core.evaluation;
static import doir.core.modifiers;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;

version(unittest) static import fp.testing;

@nogc nothrow:

/// The builtins the bootstrap folds.
enum Builtin : ubyte {
	none, /// Not a bootstrap builtin.
	baseType, /// `compiler.base_type(size_bits, align_bits)`: `Integer`.
	comptimeBaseType, /// `compiler.comptime_base_type`: as `base_type`, without `Integer`, `AlwaysComptime` with a fresh discriminator.
	signedBaseType, /// `compiler.signed_base_type`: `Integer | Signed`, and the signed discriminator (`S-Numeric`).
	floatBaseType, /// `compiler.float_base_type`: `Float`, and the float discriminator (`S-Numeric`).
	bfloatBaseType, /// `compiler.bfloat_base_type`: `Float | BFloat`, and the bfloat discriminator (`S-Numeric`, `N-Float`).
	extendedFloatBaseType, /// `compiler.extended_float_base_type`: `Float | ExtendedFloat`, and the extended-float discriminator (`S-Numeric`, `N-Float`, `T-Optional`).
	pointer, /// `compiler.pointer(T)`, the pointer to `T` (`M-Ctor`).
	alwaysComptime, /// `compiler.always_comptime(t)`, the floor's `AlwaysComptime` modifier (`M-Flag`).
	alwaysInline, /// `compiler.always_inline(t)`, the floor's `Inline` modifier (`M-Flag`).
	neverComptime, /// `compiler.never_comptime(t)`, the floor's `NeverComptime` modifier (`M-Flag`).
	markTerminator, /// `compiler.mark_terminator(t)`, marks a function type as a block terminator (`WF-Term`).
	runtimeVariadic, /// `compiler.runtime_variadic(t)`, marks a trailing-`pack` function type as runtime C-ABI variadic (`F-Pack`).
	disableLoweringProvenance, /// `compiler.disable_lowering_provenance()`, disables `LoweredFrom` provenance and detached IR retention.
}

private static immutable string[Builtin.max + 1] builtinNames = [
	"", "base_type", "comptime_base_type", "signed_base_type", "float_base_type", "bfloat_base_type", "extended_float_base_type",
	"pointer", "always_comptime", "always_inline", "never_comptime", "mark_terminator", "runtime_variadic", "disable_lowering_provenance",
];

// The flag each floor modifier applies, 0 for a builtin that is no modifier.
private static immutable ulong[Builtin.max + 1] modifierFlag = [
	0, 0, 0, 0, 0, 0, 0, 0,
	doir.core.components.ast.Flags.AlwaysComptime,
	doir.core.components.ast.Flags.Inline,
	doir.core.components.ast.Flags.NeverComptime,
	doir.core.components.ast.Flags.Terminator,
	doir.core.components.ast.Flags.RuntimeVariadic,
	0,
];

/// How `fold` went.
enum Folded : ubyte {
	notBootstrap, /// The declaration calls no bootstrap builtin.
	folded, /// It is now what the builtin made.
	failed, /// The call cannot fold, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// An argument is not a constant the core folds yet.
}

/// Which bootstrap builtin `callee` is: a declaration of the builtin block's `compiler` namespace with one of their names.
///
/// Params:
///   evaluation = The evaluation state.
///   callee = The callee entity or name.
///
/// Returns: The computed result.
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
Builtin builtinOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee) {
	auto store = evaluation.store;
	auto levels = fp.dynarray.slice(evaluation.levels);
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, callee);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, callee);
	if (name is null || parent is null || levels.length == 0 || evaluation.strings is null) return Builtin.none;
	auto namespace = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
	const above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
	if (namespace is null || above is null || above.parent != levels[$ - 1] || doir.core.strings.text(*evaluation.strings, namespace.value) != "compiler") return Builtin.none;
	const spelled = doir.core.strings.text(*evaluation.strings, name.value);
	foreach (i, builtin; builtinNames)
		if (i != 0 && spelled == builtin) return cast(Builtin) i;
	return Builtin.none;
}

// The constant `argument` stands for: a declaration bound to an integer literal; null if it is not one.
private const(doir.core.components.ast.ConstantVal)* constantOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId argument) {
	auto value = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*evaluation.store, argument);
	immutable isInteger = value !is null && value.kind == doir.core.components.ast.ConstantVal.Kind.integer;
	return isInteger ? value : null;
}

// Makes `declaration` the base type `builtin` gives for its two constant arguments.
private Folded foldBaseType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, Builtin builtin, const(ecrs.registry.EntityId)[] arguments) {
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
	ulong flags = 0;
	final switch (builtin) {
		case Builtin.none, Builtin.pointer, Builtin.alwaysComptime, Builtin.alwaysInline, Builtin.neverComptime, Builtin.markTerminator, Builtin.runtimeVariadic, Builtin.disableLoweringProvenance:
			assert(false, "folding a base type from no base type builtin");
		case Builtin.baseType:
			flags = doir.core.components.ast.Flags.Integer;
			break;
		case Builtin.comptimeBaseType:
			unique = doir.core.types.freshUnique(evaluation);
			flags = doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime;
			break;
		case Builtin.signedBaseType:
			unique = doir.core.components.ast.ReservedUnique.signed;
			flags = doir.core.components.ast.Flags.Integer | doir.core.components.ast.Flags.Signed;
			break;
		case Builtin.floatBaseType:
			unique = doir.core.components.ast.ReservedUnique.float_;
			flags = doir.core.components.ast.Flags.Float;
			break;
		case Builtin.bfloatBaseType:
			unique = doir.core.components.ast.ReservedUnique.bfloat;
			flags = doir.core.components.ast.Flags.Float | doir.core.components.ast.Flags.BFloat;
			break;
		case Builtin.extendedFloatBaseType:
			unique = doir.core.components.ast.ReservedUnique.extendedFloat;
			flags = doir.core.components.ast.Flags.Float | doir.core.components.ast.Flags.ExtendedFloat;
			break;
	}
	if (!ecrs.context.setComponent!(doir.core.components.ast.TypeDefinition)(*store, declaration, doir.core.components.ast.TypeDefinition(cast(size_t) size.integerValue, cast(size_t) alignment.integerValue, unique))
		|| !doir.core.evaluation.wroteWhen!(doir.core.components.ast.TypeDefinition, doir.core.components.ast.LookupCall)(evaluation, declaration)) {
		evaluation.refused = true;
		return Folded.failed;
	}
	if (flags != 0 && !doir.core.builders.addFlags(*store, declaration, flags)) {
		cast(void) ecrs.context.removeComponent!(doir.core.components.ast.TypeDefinition)(*store, declaration);
		evaluation.refused = true;
		return Folded.failed;
	}
	return Folded.folded;
}

/// The bits of a pointer on the machine the core runs on (`T-Intrinsic`, `H-Target`).
enum ulong pointerBits = size_t.sizeof * 8;

// Makes `declaration` an alias of the pointer to its argument, made once per pointee (M-Ctor, TF-Memo, A-Bind).
private Folded foldPointer(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, ecrs.registry.EntityId callee, const(ecrs.registry.EntityId)[] arguments) {
	auto store = evaluation.store;
	if (arguments.length == 1) doir.core.types.demand(evaluation, arguments[0]);
	if (arguments.length != 1 || doir.core.types.shapeOf(*store, arguments[0]) == doir.core.types.Shape.none) {
		cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "M-Ctor: a pointer is made from one type", "pass the type the pointer points to"); // a refusal sets `refused`
		return Folded.failed;
	}
	immutable bits = evaluation.targetPointerBits != 0 ? evaluation.targetPointerBits : pointerBits;
	immutable pointer = doir.core.types.constructed(evaluation, callee, declaration, arguments[0], 0, doir.core.components.ast.ReservedUnique.structural, doir.core.types.Layout(bits, bits));
	if (pointer == ecrs.registry.invalidEntity) return Folded.failed;
	if (ecrs.context.setComponent!(doir.core.components.ast.Alias)(*store, declaration, doir.core.components.ast.Alias([pointer])) && doir.core.evaluation.wrote!(doir.core.components.ast.Alias)(evaluation, declaration)) return Folded.folded;
	evaluation.refused = true;
	return Folded.failed;
}

/// Folds `declaration` if it calls a bootstrap builtin, its callee and arguments already resolved (`H-Boot`).
/// The arguments must be names bound to integer literals, or a type for `pointer`; one that is a constant the core cannot fold yet leaves it `Folded.pending`.
/// Returns `Folded.failed` for a call that cannot fold, reported, and on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
///   log = Optional read log for dependency tracking, or null.
///
/// Returns: The computed result.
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
Folded fold(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration, doir.core.evaluation.ReadLog* log) {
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
	if (builtin == Builtin.disableLoweringProvenance) {
		if (arguments.length != 0) {
			cast(void) doir.core.evaluation.report(evaluation, declaration, diagnose.Kind.error, "H-Boot: `compiler.disable_lowering_provenance` takes no arguments", "call `compiler.disable_lowering_provenance()` with no arguments"); // a refusal sets `refused`
			return Folded.failed;
		}
		evaluation.disableLoweringProvenance = true;
		if (ecrs.context.setComponent!(doir.core.components.semantics.Comptime)(*store, declaration, doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none))
			&& doir.core.evaluation.wrote!(doir.core.components.semantics.Comptime)(evaluation, declaration)) return Folded.folded;
		evaluation.refused = true;
		return Folded.failed;
	}
	return builtin == Builtin.pointer ? foldPointer(evaluation, declaration, call.callee, arguments) : foldBaseType(evaluation, declaration, builtin, arguments);
}

/// Gives a declaration of the builtin block's root named `type`, `block`, `deduced_type` or `pack` its reserved discriminator, and `Comptime` and `AlwaysComptime` (Part I §7, `M-Distinct`); other declarations are left alone.
/// Returns false on a refused allocation, which sets `evaluation.refused`.
///
/// Params:
///   evaluation = The evaluation state.
///   declaration = The declaration entity id.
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
/// assert(reserveBuiltinType(evaluation, ecrs.context.addEntity(store)));
/// ---
bool reserveBuiltinType(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	auto levels = fp.dynarray.slice(evaluation.levels);
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, declaration);
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, declaration);
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, declaration);
	if (name is null || parent is null || definition is null || levels.length == 0 || evaluation.strings is null) return true;
	const spelled = doir.core.strings.text(*evaluation.strings, name.value);
	if (parent.parent != levels[$ - 1]) {
		const nsName = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, parent.parent);
		const nsParent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, parent.parent);
		if (nsName !is null && nsParent !is null && nsParent.parent == levels[$ - 1]
			&& doir.core.strings.text(*evaluation.strings, nsName.value) == "compiler"
			&& spelled == "error_type") {
			ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(*store, declaration).unique = doir.core.components.ast.ReservedUnique.error;
		}
		return true;
	}
	static immutable string[4] names = ["type", "deduced_type", "block", "pack"];
	static immutable doir.core.components.ast.ReservedUnique[4] uniques = [doir.core.components.ast.ReservedUnique.type, doir.core.components.ast.ReservedUnique.deducedType, doir.core.components.ast.ReservedUnique.block, doir.core.components.ast.ReservedUnique.pack];
	foreach (i, candidate; names)
		if (spelled == candidate) {
			ecrs.context.getForWriting!(doir.core.components.ast.TypeDefinition)(*store, declaration).unique = uniques[i];
			if (doir.core.builders.addFlags(*store, declaration, doir.core.components.ast.Flags.Comptime | doir.core.components.ast.Flags.AlwaysComptime)) return true;
			evaluation.refused = true;
			return false;
		}
	return true;
}

@system unittest {
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.resolution;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	immutable root = doir.core.parse.parse(store, strings, positions, "w : u = 16\nu16 : type = compiler.base_type(w, w)\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\ncompiler : namespace = {\n\tbase_type : (s: u, a: u) -> type\n}\n").get.root;
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	assert(doir.core.evaluation.addLevel(evaluation, root), "program level adds");
	assert(doir.core.evaluation.addLevel(evaluation, builtin), "builtin level adds");
	immutable u16 = ecrs.context.getComponent!(doir.core.components.ast.Block)(store, root).related[1];
	assert(doir.core.resolution.resolveDeclaration(evaluation, u16, null), "base_type call resolves");
	assert(fold(evaluation, u16, null) == Folded.folded, "bootstrap base_type folds");
	const def = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(store, u16);
	assert(def !is null, "folded base type has TypeDefinition");
	assert(def.size == 16, "folded base type records width");
	assert(def.alignment == 16, "folded base type records alignment");
}
