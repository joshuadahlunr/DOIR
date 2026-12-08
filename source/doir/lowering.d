/// Lowering the program's runtime lines to the host target's code (`roadmap.md` Phase 7c, `L-Entry`, `L-Lower`).
/// Each line the core marked `Runtime` is lowered in lexical order by inlining its callee's body: a `std` prototype's body is the host backend's declaration at the same path in its own `std` (`I-Extern`, `R-Mangle`), and any other function's is its own.
/// An inlined body's lines are walked in order: a comptime line folds through the core with its arguments' values (`doir.core.folding.foldCallWith`), a runtime one is inlined in turn, and the machine's encoders, folding, emit its instructions.
/// `std.run_block` splices a block, a comptime `std.if` splices the block it picks (`C-Splice`), and `std.return` or `std.block_result` ends a body or block with the value it hands back, which the calling line takes.
/// Each runtime value lives in a register: naive until `roadmap.md` Phase 9, the next of the machine's classes in the order it declared them, given out when a body asks for `return_register`; running out is an error.
/// Labels are numbered per placement, so a body inlined twice places distinct labels, and every label of a block is numbered before its first line, so a jump may name one placed later (`B-Label`, `WF-Order`).
/// Once every line is lowered, the target's `compiler_impl.write_object` writes the file (`O-Format`).
///
/// Examples:
/// ---
/// static import ecrs.registry;
/// Lowering lowering;
/// scope(exit) free(lowering);
/// assert(registerOf(lowering, ecrs.registry.EntityId(1)) == noRegister);
/// ---
module doir.lowering;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import std.typecons;

version(unittest) static import fp.string;

@nogc nothrow:

/// What `registerOf` returns for a value with no register.
enum ulong noRegister = ulong.max;

/// How deep lowering inlines bodies and blocks inside one another before it stops, pending calls that survive inlining (`roadmap.md` Phase 7c).
enum size_t maxDepth = 64;

/// A range of registers a machine declared as one of its classes (`compiler.assembler.caller_saved_registers` and the others), at the call that declared it.
struct Class {
	mixin ecrs.relation.Relates!"site";
	ulong first; /// Its first register.
	ulong last; /// Its last register, inclusive.
}

/// What an entity is bound to while lowering: a comptime value, or a runtime value in a register.
struct Binding {
	mixin ecrs.relation.Relates!("entity", "type");
	doir.core.components.semantics.Comptime value; /// A comptime value; unused for a runtime one.
	ulong register = noRegister; /// The register holding a runtime value, or `noRegister` for a comptime one.
}

/// A label placement's number, which the machine marks it with in its code.
struct Label {
	mixin ecrs.relation.Relates!"label";
	ulong number; /// Unique to this placement within the build, from 1.
}

/// A build's lowering: the machines' register classes, what lowering has bound, the labels it numbered, and the line a body is running for.
struct Lowering {
	fp.dynarray.DynamicArray!Class classes; /// Every class declared, in order; owned.
	fp.dynarray.DynamicArray!Binding bindings; /// Every binding made, the latest of an entity last; owned.
	fp.dynarray.DynamicArray!Label labels; /// Every label numbered, the latest of a placement last; owned.
	ecrs.registry.EntityId current = ecrs.registry.invalidEntity; /// The line whose callee's body is running, whose value `return_register` names.
	ulong currentRegister = noRegister; /// The register `current` was given, or `noRegister` until the body asks for it.
	ecrs.registry.EntityId host = ecrs.registry.invalidEntity; /// The host target backend's root.
	ulong registers; /// How many registers were given out.
	size_t lines; /// How many of the program's lines were lowered.
}

/// How lowering went.
enum Lowered : ubyte {
	done, /// Every runtime line was lowered, and the file written if there was one.
	failed, /// A line could not be lowered, reported, or an allocation was refused (`Evaluation.refused`).
	pending, /// A line needs what this phase does not lower yet, said by the evaluation's `pendingAt`.
}

/// Frees what `lowering` owns.
///
/// Params:
///   lowering = The lowering.
/// Examples:
/// ---
/// Lowering lowering;
/// free(lowering);
/// assert(lowering.classes.isNull);
/// ---
void free(ref Lowering lowering) {
	fp.dynarray.free(lowering.classes);
	fp.dynarray.free(lowering.bindings);
	fp.dynarray.free(lowering.labels);
}

/// The register holding `value`'s latest runtime binding, or `noRegister`.
///
/// Params:
///   lowering = The lowering.
///   value = A bound entity.
///
/// Returns: Its register, or `noRegister`.
/// Examples:
/// ---
/// static import ecrs.registry;
/// Lowering lowering;
/// scope(exit) free(lowering);
/// assert(registerOf(lowering, ecrs.registry.EntityId(3)) == noRegister);
/// ---
ulong registerOf(ref const Lowering lowering, ecrs.registry.EntityId value) {
	const found = bindingOf(lowering, value);
	return found is null ? noRegister : found.register;
}

/// Folds the builtins a body runs while it is lowered (`REG-Phys`, `B-Label`): `compiler.assembler.register_for`, `return_register`, `placed_label`, `label_number`, and `indicate_return`.
/// Pinning and sharing need the allocator, so they are pending until `roadmap.md` Phase 9.
///
/// Params:
///   lowering = The lowering.
///   evaluation = The build's evaluation.
///   call = The builtin's call.
///   path = The builtin's path below `compiler`.
///   given = Its arguments' values.
///   result = Where its value goes.
///
/// Returns: How the fold went.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Lowering lowering;
/// doir.core.components.semantics.Comptime result;
/// assert(fold(lowering, evaluation, ecrs.context.addEntity(store), "indicate_return", null, result) == doir.core.host.HookResult.done);
/// ---
doir.core.host.HookResult fold(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, const(doir.core.components.semantics.Comptime)[] given, ref doir.core.components.semantics.Comptime result) {
	if (path == "indicate_return") {
		result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none);
		return doir.core.host.HookResult.done;
	}
	if (path == "assembler.return_register") {
		if (lowering.current == ecrs.registry.invalidEntity) return failWith(evaluation, call, "REG-Phys: `return_register` names the register of the call being lowered, and no call is", "use it only in a body lowering runs for a call");
		if (lowering.currentRegister == noRegister) {
			immutable register = nextRegister(lowering, evaluation);
			if (register == noRegister) return failWith(evaluation, lowering.current, "REG-Phys: the program has more runtime values than the target has registers, and nothing spills until roadmap.md Phase 9", "compute fewer runtime values");
			immutable type = given.length == 1 ? given[0].entity : ecrs.registry.invalidEntity;
			if (!fp.dynarray.pushBack(lowering.bindings, Binding([lowering.current, type], doir.core.components.semantics.Comptime.init, register))) return refused(evaluation);
			lowering.currentRegister = register;
			++lowering.registers;
		}
		return number(lowering.currentRegister, result);
	}
	if (path == "assembler.register_for") {
		immutable runtime = given.length == 2 && given[1].kind == doir.core.components.semantics.ComptimeKind.entity;
		immutable named = runtime ? registerOf(lowering, given[1].entity) : noRegister;
		if (named != noRegister) return number(named, result);
		return failWith(evaluation, call, "REG-Phys: `register_for` gives the register of a runtime value, and this argument is not one", "pass it a parameter bound to a runtime value; a constant needs `std.comptime_to_runtime` first");
	}
	if (path == "assembler.placed_label" || path == "assembler.label_number") {
		immutable label = path == "assembler.placed_label" ? lowering.current : labelOf(given);
		immutable placed = numberOf(lowering, label);
		if (placed != 0) return number(placed, result);
		return failWith(evaluation, call, "B-Label: this names no label lowering placed", "pass a declaration bound to `std.place_label()`, in the body running for a call");
	}
	doir.core.evaluation.pending(evaluation, call, "pinning and sharing registers need the register allocator (roadmap.md Phase 9)");
	return doir.core.host.HookResult.pending;
}

/// Lowers each `Runtime` line of `program`'s root in lexical order onto the host target whose backend is `host`, then runs its `compiler_impl.write_object` if a line was lowered.
///
/// Params:
///   lowering = The lowering.
///   evaluation = The build's evaluation, every level evaluated.
///   program = The program's root.
///   host = The host target backend's root.
///
/// Returns: How it went.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Lowering lowering;
/// scope(exit) free(lowering);
/// assert(lower(lowering, evaluation, ecrs.context.addEntity(store), ecrs.context.addEntity(store)) == Lowered.done);
/// ---
Lowered lower(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program, ecrs.registry.EntityId host) {
	auto store = evaluation.store;
	lowering.host = host;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, program);
	if (block is null) return Lowered.done;
	if (!numberLabels(lowering, evaluation, fp.dynarray.slice(block.related))) return refusedLowering(evaluation);
	foreach (line; fp.dynarray.slice(block.related)) {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, line)) continue;
		Yield yield;
		immutable lowered = lowerLine(lowering, evaluation, line, 0, yield);
		if (lowered != Lowered.done) return lowered;
		++lowering.lines;
	}
	if (lowering.lines == 0) return Lowered.done;
	static immutable string[2] writer = ["compiler_impl", "write_object"];
	immutable write = findPath(evaluation, host, writer[]);
	if (write == ecrs.registry.invalidEntity) return failed(evaluation, program, "O-Format: the host target has no `compiler_impl.write_object`, so the program's code is never written", "paste an executable format into the host's backend namespace beside its machine");
	Yield yield;
	return inlineBody(lowering, evaluation, program, write, null, 0, yield);
}


// --- the walk ----------------------------------------------------------------

// What a block or body handed back: nothing yet, or the binding of its `block_result` or `return`.
private struct Yield {
	bool yielded;
	Binding value;
}

// Lowers `entries` in order until one hands a value back; numbers their labels first, since a jump may name a later one.
// bounded: `maxDepth`, which `lowerLine` checks before nesting
private Lowered lowerEntries(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] entries, size_t depth, ref Yield yield) {
	auto store = evaluation.store;
	if (!numberLabels(lowering, evaluation, entries)) return refusedLowering(evaluation);
	foreach (entry; entries) {
		doir.core.types.demand(evaluation, entry);
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) {
			// A block, function or namespace is named as the binding it is; a block runs only where `run_block` splices it.
			if (!fp.dynarray.pushBack(lowering.bindings, Binding([entry, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([entry], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister))) return refusedLowering(evaluation);
			continue;
		}
		if (!ecrs.context.hasComponent!(doir.core.components.ast.Call)(*store, entry)) {
			const constant = doir.core.folding.valueOf(evaluation, entry);
			if (!constant.isNull && !fp.dynarray.pushBack(lowering.bindings, Binding([entry, ecrs.registry.invalidEntity], constant.get, noRegister))) return refusedLowering(evaluation);
			continue;
		}
		immutable lowered = lowerLine(lowering, evaluation, entry, depth, yield);
		if (lowered != Lowered.done || yield.yielded) return lowered;
	}
	return Lowered.done;
}

// Lowers the call `line` holds: folds a comptime one, splices `run_block` and comptime `if` blocks, ends at a terminator, else inlines its callee.
// bounded: `maxDepth`, checked before each nesting
private Lowered lowerLine(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, size_t depth, ref Yield yield) {
	auto store = evaluation.store;
	if (depth >= maxDepth) {
		doir.core.evaluation.pending(evaluation, line, "a call that survives inlining needs code of its own, which roadmap.md Phase 7c's fourth slice emits");
		return Lowered.pending;
	}
	doir.core.types.demand(evaluation, line);
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(*store, line))
		return fp.dynarray.pushBack(lowering.bindings, Binding([line, ecrs.registry.invalidEntity], *folded, noRegister)) ? Lowered.done : refusedLowering(evaluation);
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	const arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (arguments.length > maxArguments) return failed(evaluation, line, "L-Lower: this call passes more arguments than lowering binds", "pass at most sixteen arguments");
	Binding[maxArguments] given;
	bool runtime = false;
	foreach (i, argument; arguments) {
		const bound = lookUp(lowering, evaluation, argument);
		if (bound.isNull) {
			doir.core.evaluation.pending(evaluation, line, "an argument of this call has no value lowering knows yet");
			return Lowered.pending;
		}
		given[i] = bound.get;
		runtime |= given[i].register != noRegister;
	}
	char[256] buffer;
	const path = doir.core.folding.stdPath(evaluation, callee, buffer);
	char[128] builtinBuffer;
	if (doir.core.profile.builtinPath(evaluation, callee, builtinBuffer).length != 0) return foldLine(lowering, evaluation, line, given[0 .. arguments.length], true);
	if (path == "return" || path == "block_result") {
		yield.yielded = true;
		if (arguments.length == 1) yield.value = given[0];
		return Lowered.done;
	}
	if (path == "run_block" && arguments.length == 1) return splice(lowering, evaluation, line, given[0], depth);
	immutable comptimeCondition = path == "if" && arguments.length == 3 && given[0].register == noRegister && given[0].value.kind == doir.core.components.semantics.ComptimeKind.integer;
	if (comptimeCondition) return splice(lowering, evaluation, line, given[0].value.bits ? given[1] : given[2], depth);
	// A machine's body for a std primitive emits code; comptime runs the primitive's own semantics instead (C-Interpret), so it never folds here.
	immutable primitive = path.length != 0 && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, callee) && within(*store, callee, lowering.host);
	// A loop runs its blocks at run time; one that folds needs a comptime host (B-Loop, roadmap.md Phase 7d).
	immutable loop = path == "while" || path == "for";
	if (!runtime && !primitive && !loop && (doir.core.folding.calleeFlags(evaluation, line) & doir.core.components.ast.Flags.NeverComptime) == 0) return foldLine(lowering, evaluation, line, given[0 .. arguments.length], false);
	immutable definition = definitionOf(evaluation, callee, lowering.host);
	if (definition == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(evaluation, line, "the host target gives this callee no body to lower it with yet (roadmap.md Phase 7c)");
		return Lowered.pending;
	}
	return inlineBody(lowering, evaluation, line, definition, given[0 .. arguments.length], depth, yield);
}

// The most arguments a lowered call may pass.
private enum size_t maxArguments = 16;

// Folds a comptime line with its arguments' values, a builtin receiving a runtime argument's binding (C-Valid), and binds the line to the value.
private Lowered foldLine(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, const(Binding)[] given, bool builtin) {
	doir.core.components.semantics.Comptime[maxArguments] values;
	foreach (i, ref bound; given) {
		if (bound.register != noRegister && !builtin) return failed(evaluation, line, "C-Call: a runtime value reaches a call lowering folds", "convert the constants this call reads with `std.comptime_to_runtime`, not its result");
		values[i] = bound.register == noRegister ? bound.value : doir.core.components.semantics.Comptime([bound.entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	doir.core.components.semantics.Comptime result;
	final switch (doir.core.folding.foldCallWith(evaluation, line, line, values[0 .. given.length], result)) {
		case doir.core.folding.Folding.folded: return fp.dynarray.pushBack(lowering.bindings, Binding([line, ecrs.registry.invalidEntity], result, noRegister)) ? Lowered.done : refusedLowering(evaluation);
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed: return Lowered.failed;
		case doir.core.folding.Folding.pending:
			if (evaluation.pendingAt == ecrs.registry.invalidEntity) doir.core.evaluation.pending(evaluation, line, "this comptime call does not fold without a comptime host (roadmap.md Phase 7d)");
			return Lowered.pending;
	}
}

// Lowers the block `chosen` names where `line` is, and binds the line to what the block hands back.
// bounded: `maxDepth`, through `lowerEntries`
private Lowered splice(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ref const Binding chosen, size_t depth) {
	auto block = chosen.register != noRegister ? null : ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, chosen.value.entity);
	if (block is null) return failed(evaluation, line, "B-Inline: this splices something that is not a block", "pass a block declared with `: block = { ... }`");
	Yield inner;
	immutable lowered = lowerEntries(lowering, evaluation, fp.dynarray.slice(block.related), depth + 1, inner);
	if (lowered != Lowered.done || !inner.yielded) return lowered;
	return rebind(lowering, line, inner.value) ? Lowered.done : refusedLowering(evaluation);
}

// Inlines `definition`'s body for `line`, parameters bound to `given` (D-Deduce); the line takes the register the body asks for, or the value it hands back.
// bounded: `maxDepth`, through `lowerEntries`
private Lowered inlineBody(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId definition, const(Binding)[] given, size_t depth, ref Yield caller) {
	auto store = evaluation.store;
	immutable bound = bindParameters(lowering, evaluation, definition, given);
	if (bound == Bound.refused) return refusedLowering(evaluation);
	if (bound == Bound.mismatched) return failed(evaluation, line, "L-Lower: this call's arguments do not match the parameters of the body lowering inlines for it", "declare the target's body with the parameters of the prototype it defines");
	immutable savedLine = lowering.current, savedRegister = lowering.currentRegister;
	lowering.current = line;
	lowering.currentRegister = noRegister;
	Yield inner;
	immutable lowered = lowerEntries(lowering, evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, definition).related), depth + 1, inner);
	immutable asked = lowering.currentRegister;
	lowering.current = savedLine;
	lowering.currentRegister = savedRegister;
	if (lowered != Lowered.done || asked != noRegister || !inner.yielded) return lowered;
	return rebind(lowering, line, inner.value) ? Lowered.done : refusedLowering(evaluation);
}

private enum Bound : ubyte {
	done,
	mismatched,
	refused,
}

// Binds `definition`'s explicit parameters to `given` in order, then each deduced one to the type of the first argument it types.
private Bound bindParameters(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId definition, const(Binding)[] given) {
	auto store = evaluation.store;
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, definition);
	if (declared is null) return given.length == 0 ? Bound.done : Bound.mismatched;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, doir.core.types.through(*store, declared.type));
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	size_t next = 0;
	foreach (parameter; formal) {
		if (typeWritten(evaluation, parameter) == deduced) continue;
		if (next >= given.length) return Bound.mismatched;
		Binding binding = given[next++];
		binding.entity = parameter;
		if (!fp.dynarray.pushBack(lowering.bindings, binding)) return Bound.refused;
	}
	if (next != given.length) return Bound.mismatched;
	foreach (parameter; formal) {
		if (typeWritten(evaluation, parameter) != deduced) continue;
		foreach (typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			immutable type = typeOfBinding(lowering, evaluation, typed);
			if (!fp.dynarray.pushBack(lowering.bindings, Binding([parameter, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([type], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister))) return Bound.refused;
			break;
		}
	}
	return Bound.done;
}


// --- helpers -----------------------------------------------------------------

private const(Binding)* bindingOf(ref const Lowering lowering, ecrs.registry.EntityId entity) {
	auto bindings = fp.dynarray.slice(lowering.bindings);
	foreach_reverse (ref binding; bindings)
		if (binding.entity == entity) return &binding;
	return null;
}

// What `argument` is bound to: its latest binding, or the comptime value the core gave it.
private std.typecons.Nullable!Binding lookUp(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId argument) {
	if (const found = bindingOf(lowering, argument)) return typeof(return)(*found);
	immutable target = doir.core.types.through(*evaluation.store, argument);
	if (const found = bindingOf(lowering, target)) return typeof(return)(*found);
	const constant = doir.core.folding.valueOf(evaluation, argument);
	if (!constant.isNull) return typeof(return)(Binding([argument, ecrs.registry.invalidEntity], constant.get, noRegister));
	// A `void` value is nothing, such as `std.nothing`, which a block hands back when it yields no value.
	if (typeWritten(evaluation, target) == doir.core.resolution.builtinNamed(evaluation, "void")) return typeof(return)(Binding([argument, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime.init, noRegister));
	// A block is named as itself, wherever it is declared (B-Inline).
	if (!ecrs.context.hasComponent!(doir.core.components.ast.Block)(*evaluation.store, target)) return typeof(return).init;
	return typeof(return)(Binding([argument, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([target], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister));
}

// Binds `line` to what a body or block handed back, the same register or value under the line's own name.
private bool rebind(ref Lowering lowering, ecrs.registry.EntityId line, Binding handed) {
	handed.entity = line;
	return fp.dynarray.pushBack(lowering.bindings, handed);
}

// The type a parameter's or line's bound value has: a runtime value's recorded type, a constant's own, or the declared one.
private ecrs.registry.EntityId typeOfBinding(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const found = bindingOf(lowering, entity);
	if (found !is null && found.register != noRegister && found.type != ecrs.registry.invalidEntity) return found.type;
	if (found !is null && found.register == noRegister && found.value.kind != doir.core.components.semantics.ComptimeKind.entity) return found.value.entity;
	return typeWritten(evaluation, entity);
}

private ecrs.registry.EntityId typeWritten(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	return type is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, type.type);
}

// Numbers each `std.place_label` line of `entries` afresh and binds it to its label.
private bool numberLabels(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] entries) {
	auto store = evaluation.store;
	foreach (entry; entries) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entry);
		if (call is null) continue;
		char[256] buffer;
		if (doir.core.folding.stdPath(evaluation, doir.core.types.through(*store, call.callee), buffer) != "place_label") continue;
		immutable next = fp.dynarray.size(lowering.labels) + 1;
		if (!fp.dynarray.pushBack(lowering.labels, Label([entry], next))) return false;
		if (!fp.dynarray.pushBack(lowering.bindings, Binding([entry, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([entry], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister))) return false;
	}
	return true;
}

// The label a `label_number` argument names: a placed label's binding, or none.
private ecrs.registry.EntityId labelOf(const(doir.core.components.semantics.Comptime)[] given) {
	if (given.length != 1 || given[0].kind != doir.core.components.semantics.ComptimeKind.entity) return ecrs.registry.invalidEntity;
	return given[0].entity;
}

// The latest number of the label `label` placed; 0 if it placed none.
private ulong numberOf(ref const Lowering lowering, ecrs.registry.EntityId label) {
	auto labels = fp.dynarray.slice(lowering.labels);
	foreach_reverse (ref placed; labels)
		if (placed.label == label) return placed.number;
	return 0;
}

private doir.core.host.HookResult number(ulong value, ref doir.core.components.semantics.Comptime result) {
	result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], value, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult failWith(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, hint); // a refusal sets `refused`
	return doir.core.host.HookResult.failed;
}

private doir.core.host.HookResult refused(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return doir.core.host.HookResult.failed;
}

private Lowered refusedLowering(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return Lowered.failed;
}

private Lowered failed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId at, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, at, diagnose.Kind.error, message, hint); // a refusal sets `refused`
	return Lowered.failed;
}

// The body a call of `callee` inlines on the host: its own, or the backend's definition of a std prototype; invalid if neither has one.
private ecrs.registry.EntityId definitionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, ecrs.registry.EntityId host) {
	auto store = evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, callee)) return callee;
	char[256] buffer;
	const path = doir.core.folding.stdPath(evaluation, callee, buffer);
	if (path.length == 0) return ecrs.registry.invalidEntity;
	const(char)[][32] segments;
	size_t count = 1;
	segments[0] = "std";
	size_t start = 0;
	foreach (i; 0 .. path.length + 1) {
		if (i < path.length && path[i] != '.') continue;
		if (count == segments.length) return ecrs.registry.invalidEntity;
		segments[count++] = path[start .. i];
		start = i + 1;
	}
	return findPath(evaluation, host, segments[0 .. count]);
}

// The declaration with a body at `path` below `block`, through every namespace of each name (R-Merge); invalid if there is none.
// bounded: `path`'s length
private ecrs.registry.EntityId findPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId block, const(char[])[] path) {
	auto store = evaluation.store;
	auto entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, block);
	if (entries is null || path.length == 0) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		if (name is null || doir.core.strings.text(*evaluation.strings, name.value) != path[0] || !ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry)) continue;
		immutable found = path.length == 1 ? entry : findPath(evaluation, entry, path[1 .. $]);
		if (found != ecrs.registry.invalidEntity) return found;
	}
	return ecrs.registry.invalidEntity;
}

// Whether `entity` is declared inside `root`'s block, at any depth.
private bool within(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, ecrs.registry.EntityId root) {
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		if (at == root) return true;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, at);
		if (parent is null) return false;
		at = parent.parent;
	}
	return false;
}

// The next register no value holds, from the host's classes in the order it declared them; `noRegister` past them.
private ulong nextRegister(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	ulong skip = lowering.registers;
	foreach (ref class_; fp.dynarray.slice(lowering.classes)) {
		if (!within(*evaluation.store, class_.site, lowering.host) || class_.last < class_.first) continue;
		immutable size = class_.last - class_.first + 1;
		if (skip < size) return class_.first + skip;
		skip -= size;
	}
	return noRegister;
}


// --- tests -------------------------------------------------------------------

@system unittest { // the register and label builtins name the call's register, its arguments' and its labels', and fail with a hint for anything else (REG-Phys, B-Label)
	static import ecrs.context;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);
	Lowering lowering;
	scope(exit) free(lowering);
	immutable host = ecrs.context.addEntity(store), line = ecrs.context.addEntity(store), argument = ecrs.context.addEntity(store), call = ecrs.context.addEntity(store);
	*ecrs.context.addComponent!(doir.core.components.ast.Parent)(store, call) = doir.core.components.ast.Parent([host]);
	lowering.host = host;
	assert(fp.dynarray.pushBack(lowering.classes, Class([call], 1, 20)), "the host declares t0 to t19");
	assert(fp.dynarray.pushBack(lowering.bindings, Binding([argument, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime.init, 7)), "the argument is in t6");

	doir.core.components.semantics.Comptime result;
	assert(fold(lowering, evaluation, call, "assembler.return_register", null, result) == doir.core.host.HookResult.failed, "no line is being lowered");
	assert(fp.string.contains(fp.string.slice(evaluation.diagnostics[0].hint), "body lowering runs"), "and the hint says where it works");
	lowering.current = line;
	assert(fold(lowering, evaluation, call, "assembler.return_register", null, result) == doir.core.host.HookResult.done, "the line gets a register");
	assert(result.bits == 1, "the first, t0");
	assert(fold(lowering, evaluation, call, "assembler.return_register", null, result) == doir.core.host.HookResult.done, "asked again");
	assert(result.bits == 1, "it is the same");
	assert(registerOf(lowering, line) == 1, "and the line is bound to it");

	immutable doir.core.components.semantics.Comptime[2] runtime = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.entity), doir.core.components.semantics.Comptime([argument], 0, doir.core.components.semantics.ComptimeKind.entity)];
	assert(fold(lowering, evaluation, call, "assembler.register_for", runtime[], result) == doir.core.host.HookResult.done, "a runtime argument's register");
	assert(result.bits == 7, "is t6");
	immutable doir.core.components.semantics.Comptime[2] constant = [runtime[0], doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 5, doir.core.components.semantics.ComptimeKind.integer)];
	assert(fold(lowering, evaluation, call, "assembler.register_for", constant[], result) == doir.core.host.HookResult.failed, "a constant has none");
	assert(fp.string.contains(fp.string.slice(evaluation.diagnostics[1].hint), "comptime_to_runtime"), "and the hint says how to give it one");

	assert(fp.dynarray.pushBack(lowering.labels, Label([line], 3)), "the line places label 3");
	assert(fold(lowering, evaluation, call, "assembler.placed_label", null, result) == doir.core.host.HookResult.done, "the placed label");
	assert(result.bits == 3, "is the line's");
	immutable doir.core.components.semantics.Comptime[1] named = [doir.core.components.semantics.Comptime([line], 0, doir.core.components.semantics.ComptimeKind.entity)];
	assert(fold(lowering, evaluation, call, "assembler.label_number", named[], result) == doir.core.host.HookResult.done, "a named label");
	assert(result.bits == 3, "has its number");
	immutable doir.core.components.semantics.Comptime[1] unplaced = [doir.core.components.semantics.Comptime([argument], 0, doir.core.components.semantics.ComptimeKind.entity)];
	assert(fold(lowering, evaluation, call, "assembler.label_number", unplaced[], result) == doir.core.host.HookResult.failed, "an unplaced one has none");
	assert(fold(lowering, evaluation, call, "assembler.pin_register", null, result) == doir.core.host.HookResult.pending, "pinning waits for the allocator");
}
