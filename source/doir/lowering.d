/// Lowering the program's runtime lines to the host target's code (`roadmap.md` Phase 7c, `L-Entry`, `L-Lower`).
/// Each line the core marked `Runtime`, in lexical order, runs its callee's body on the target at comptime, and the body's encoders emit its instructions.
/// A `std` prototype's body is the backend's declaration at the same path in its own `std` (`I-Extern`, `R-Mangle`); a function the backend declares runs as itself.
/// Registers are naive until `roadmap.md` Phase 9: each runtime value gets the next register of the machine's classes, in the order they were declared, and running out is an error.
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
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.pointer;

version(unittest) static import fp.string;

@nogc nothrow:

/// What `registerOf` returns for a value with no register.
enum ulong noRegister = ulong.max;

/// A range of registers a machine declared as one of its classes (`compiler.assembler.caller_saved_registers` and the others), at the call that declared it.
struct Class {
	mixin ecrs.relation.Relates!"site";
	ulong first; /// Its first register.
	ulong last; /// Its last register, inclusive.
}

/// The register a runtime value was given.
struct Assigned {
	mixin ecrs.relation.Relates!"value";
	ulong register; /// The register.
}

/// A build's lowering: the machines' register classes, the registers given out, and the call being lowered.
struct Lowering {
	fp.dynarray.DynamicArray!Class classes; /// Every class declared, in order; owned.
	fp.dynarray.DynamicArray!Assigned assigned; /// Each runtime value's register; owned.
	ecrs.registry.EntityId current = ecrs.registry.invalidEntity; /// The line being lowered, whose value `return_register` names.
	size_t lines; /// How many lines were lowered.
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
	fp.dynarray.free(lowering.assigned);
}

/// The register `value` was given, or `noRegister`.
///
/// Params:
///   lowering = The lowering.
///   value = A runtime binding.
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
	foreach (ref assigned; fp.dynarray.slice(lowering.assigned))
		if (assigned.value == value) return assigned.register;
	return noRegister;
}

/// Folds the register builtins a body runs while it is lowered: `compiler.assembler.register_for`, `return_register` and `indicate_return` (`REG-Phys`).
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
		immutable register = registerOf(lowering, lowering.current);
		if (register != noRegister) return registerValue(register, result);
		return failWith(evaluation, call, "REG-Phys: `return_register` names the register of the call being lowered, and this call has none", "use it only in a body lowering runs for a call whose value has a type with bits");
	}
	if (path == "assembler.register_for") {
		immutable runtime = given.length == 2 && given[1].kind == doir.core.components.semantics.ComptimeKind.entity;
		immutable named = runtime ? registerOf(lowering, given[1].entity) : noRegister;
		if (named != noRegister) return registerValue(named, result);
		return failWith(evaluation, call, "REG-Phys: `register_for` gives the register of a runtime value, and this argument is not one", "pass it a parameter bound to a runtime value; a constant needs `std.comptime_to_runtime` first");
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
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, program);
	if (block is null) return Lowered.done;
	foreach (line; fp.dynarray.slice(block.related)) {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, line)) continue;
		immutable lowered = lowerLine(lowering, evaluation, line, host);
		if (lowered != Lowered.done) return lowered;
		++lowering.lines;
	}
	if (lowering.lines == 0) return Lowered.done;
	static immutable string[2] writer = ["compiler_impl", "write_object"];
	immutable write = findPath(evaluation, host, writer[]);
	if (write == ecrs.registry.invalidEntity) return failed(evaluation, program, "O-Format: the host target has no `compiler_impl.write_object`, so the program's code is never written", "paste an executable format into the host's backend namespace beside its machine");
	return ran(evaluation, program, doir.core.folding.runBody(evaluation, program, write, null, null));
}


// --- helpers -----------------------------------------------------------------

private doir.core.host.HookResult registerValue(ulong register, ref doir.core.components.semantics.Comptime result) {
	result = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], register, doir.core.components.semantics.ComptimeKind.integer);
	return doir.core.host.HookResult.done;
}

private doir.core.host.HookResult failWith(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, hint); // a refusal sets `refused`
	return doir.core.host.HookResult.failed;
}

private Lowered failed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId at, const(char)[] message, const(char)[] hint) {
	cast(void) doir.core.evaluation.report(evaluation, at, diagnose.Kind.error, message, hint); // a refusal sets `refused`
	return Lowered.failed;
}

// What running a body at `at` came to; a body that stopped short is pending there.
private Lowered ran(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId at, doir.core.folding.Folding folding) {
	final switch (folding) {
		case doir.core.folding.Folding.folded: return Lowered.done;
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed: return Lowered.failed;
		case doir.core.folding.Folding.pending:
			if (evaluation.pendingAt == ecrs.registry.invalidEntity) doir.core.evaluation.pending(evaluation, at, "the target's body for this call runs something lowering cannot fold yet (roadmap.md Phase 7c)");
			return Lowered.pending;
	}
}

// Lowers one runtime line: gives its value a register and runs its callee's body on the host.
private Lowered lowerLine(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId host) {
	auto store = evaluation.store;
	immutable callee = doir.core.types.through(*store, ecrs.context.getComponent!(doir.core.components.ast.Call)(*store, line).callee);
	immutable definition = definitionOf(evaluation, callee, host);
	if (definition == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(evaluation, line, "the host target gives this callee no body to lower it with yet (roadmap.md Phase 7c lowers std's primitives, then calls of functions with bodies)");
		return Lowered.pending;
	}
	if (bitsOf(evaluation, line) != 0) {
		immutable register = nextRegister(lowering, evaluation, host);
		if (register == noRegister) return failed(evaluation, line, "REG-Phys: the program has more runtime values than the target has registers, and nothing spills until roadmap.md Phase 9", "compute fewer runtime values in the program's root");
		if (!fp.dynarray.pushBack(lowering.assigned, Assigned([line], register))) {
			evaluation.refused = true;
			return Lowered.failed;
		}
	}
	ecrs.registry.EntityId[16] parameters;
	doir.core.components.semantics.Comptime[16] values;
	immutable count = bind(lowering, evaluation, line, definition, parameters, values);
	if (count == fp.pointer.notFound) return failed(evaluation, line, "L-Lower: this call's arguments do not match the parameters of the target's body for it", "declare the body with the parameters of the prototype it defines");
	lowering.current = line;
	scope(exit) lowering.current = ecrs.registry.invalidEntity;
	return ran(evaluation, line, doir.core.folding.runBody(evaluation, line, definition, parameters[0 .. count], values[0 .. count]));
}

// The body a call of `callee` runs on the host: the backend's own function, or its definition of a std prototype; invalid if none.
private ecrs.registry.EntityId definitionOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, ecrs.registry.EntityId host) {
	auto store = evaluation.store;
	if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, callee)) return within(*store, callee, host) ? callee : ecrs.registry.invalidEntity;
	const(char)[][doir.core.limits.maxNesting] segments;
	size_t depth = 0;
	for (ecrs.registry.EntityId at = callee; depth < segments.length;) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (name is null || parent is null) return ecrs.registry.invalidEntity;
		segments[depth++] = doir.core.strings.text(*evaluation.strings, name.value);
		if (segments[depth - 1] == "std") break;
		at = parent.parent;
	}
	if (depth < 2 || segments[depth - 1] != "std") return ecrs.registry.invalidEntity;
	const(char)[][doir.core.limits.maxNesting] path;
	foreach (i; 0 .. depth) path[i] = segments[depth - 1 - i];
	return findPath(evaluation, host, path[0 .. depth]);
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

// How many bits the value `line` declares has; 0 for one with no type, or none the core laid out.
private size_t bitsOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line) {
	auto store = evaluation.store;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, line);
	if (type is null) return 0;
	auto definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, doir.core.types.through(*store, type.type));
	return definition is null ? 0 : definition.size;
}

// The next register no value holds, from the host's classes in the order it declared them; `noRegister` past them.
private ulong nextRegister(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId host) {
	size_t skip = fp.dynarray.size(lowering.assigned);
	foreach (ref class_; fp.dynarray.slice(lowering.classes)) {
		if (!within(*evaluation.store, class_.site, host) || class_.last < class_.first) continue;
		immutable size = class_.last - class_.first + 1;
		if (skip < size) return class_.first + skip;
		skip -= size;
	}
	return noRegister;
}

// Binds `definition`'s parameters to `line`'s arguments: constants as values, runtime values as bindings, deduced types as types; their count, or notFound.
private size_t bind(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId definition, ref ecrs.registry.EntityId[16] parameters, ref doir.core.components.semantics.Comptime[16] values) {
	auto store = evaluation.store;
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, definition);
	if (declared is null) return fp.pointer.notFound;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, doir.core.types.through(*store, declared.type));
	auto given = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	auto formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	auto actual = given is null ? null : fp.dynarray.slice(given.related);
	if (formal.length > parameters.length) return fp.pointer.notFound;
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	size_t next = 0;
	foreach (i, parameter; formal) {
		parameters[i] = parameter;
		auto written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		if (written !is null && doir.core.types.through(*store, written.type) == deduced) {
			values[i] = doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.none);
			continue;
		}
		if (next >= actual.length) return fp.pointer.notFound;
		immutable argument = actual[next++];
		const constant = doir.core.folding.valueOf(evaluation, argument);
		if (!constant.isNull) values[i] = constant.get;
		else if (registerOf(lowering, argument) != noRegister) values[i] = doir.core.components.semantics.Comptime([argument], 0, doir.core.components.semantics.ComptimeKind.entity);
		else return fp.pointer.notFound;
	}
	if (next != actual.length) return fp.pointer.notFound;
	// A deduced parameter is the type of the argument of the first parameter it types (D-Deduce).
	foreach (i, parameter; formal) {
		if (values[i].kind != doir.core.components.semantics.ComptimeKind.none) continue;
		foreach (j, typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			values[i] = doir.core.components.semantics.Comptime([typeOfValue(evaluation, values[j])], 0, doir.core.components.semantics.ComptimeKind.entity);
			break;
		}
	}
	return formal.length;
}

// The type of a bound value: a constant's own, or a runtime binding's declared type.
private ecrs.registry.EntityId typeOfValue(ref doir.core.evaluation.Evaluation evaluation, ref const doir.core.components.semantics.Comptime value) {
	if (value.kind != doir.core.components.semantics.ComptimeKind.entity) return value.entity;
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, value.entity);
	return type is null ? ecrs.registry.invalidEntity : doir.core.types.through(*evaluation.store, type.type);
}


// --- tests -------------------------------------------------------------------

@system unittest { // the register builtins name the call's register and its arguments', and fail with a hint for anything else (REG-Phys)
	static import ecrs.context;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);
	Lowering lowering;
	scope(exit) free(lowering);
	immutable line = ecrs.context.addEntity(store), argument = ecrs.context.addEntity(store), call = ecrs.context.addEntity(store);
	assert(fp.dynarray.pushBack(lowering.assigned, Assigned([line], 4)), "the line has t3");
	assert(fp.dynarray.pushBack(lowering.assigned, Assigned([argument], 7)), "its argument t6");

	doir.core.components.semantics.Comptime result;
	assert(fold(lowering, evaluation, call, "assembler.return_register", null, result) == doir.core.host.HookResult.failed, "no line is being lowered");
	assert(fp.string.contains(fp.string.slice(evaluation.diagnostics[0].hint), "body lowering runs"), "and the hint says where it works");
	lowering.current = line;
	assert(fold(lowering, evaluation, call, "assembler.return_register", null, result) == doir.core.host.HookResult.done, "the line's register");
	assert(result.bits == 4, "is t3");

	immutable doir.core.components.semantics.Comptime[2] runtime = [doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 0, doir.core.components.semantics.ComptimeKind.entity), doir.core.components.semantics.Comptime([argument], 0, doir.core.components.semantics.ComptimeKind.entity)];
	assert(fold(lowering, evaluation, call, "assembler.register_for", runtime[], result) == doir.core.host.HookResult.done, "a runtime argument's register");
	assert(result.bits == 7, "is t6");
	immutable doir.core.components.semantics.Comptime[2] constant = [runtime[0], doir.core.components.semantics.Comptime([ecrs.registry.invalidEntity], 5, doir.core.components.semantics.ComptimeKind.integer)];
	assert(fold(lowering, evaluation, call, "assembler.register_for", constant[], result) == doir.core.host.HookResult.failed, "a constant has none");
	assert(fp.string.contains(fp.string.slice(evaluation.diagnostics[1].hint), "comptime_to_runtime"), "and the hint says how to give it one");
	assert(fold(lowering, evaluation, call, "assembler.pin_register", null, result) == doir.core.host.HookResult.pending, "pinning waits for the allocator");
}
