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
static import doir.core.host_names;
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
static import fp.pointer;
static import fp.string;
static import std.typecons;


@nogc nothrow:

/// What `registerOf` returns for a value with no register.
enum ulong noRegister = ulong.max;

/// How deep lowering inlines bodies and blocks inside one another before it stops, pending calls that survive inlining (`roadmap.md` Phase 7c).
enum size_t maxDepth = 64;

/// Maximum number of arguments a lowered call or comptime `HostServices` call may pass.
enum size_t maxHostArguments = 16;

/// One argument to a `HostServices` hook call emitted for Mizu comptime execution (`H-Hook`).
struct HostArgument {
	mixin ecrs.relation.Relates!"type";
	doir.core.components.semantics.Comptime value; /// Static comptime value when `register == noRegister`.
	ulong register = noRegister; /// Register holding a dynamic operand, or `noRegister` for a static one.
	ulong mask = ulong.max; /// Low-bit mask for a dynamic numeric operand.
	doir.core.components.semantics.ComptimeKind kind; /// Kind of a dynamic operand (`integer`, `float_`, or `entity`).
}

/// One `HostServices` hook call emitted into comptime Mizu code (`H-Hook`).
struct HostCallSite {
	mixin ecrs.relation.Relates!("call", "prototype", "resultType");
	doir.core.host.Hook hook; /// The `HostServices` function pointer in `doir.core.host.table`.
	HostArgument[maxHostArguments] arguments; /// Written arguments in parameter order.
	size_t argumentCount; /// Number of valid entries in `arguments`.
	bool hasResult; /// True if the hook returns a value written into `out_`.
	bool entityResult; /// True if the returned value is an `EntityId` rather than raw bits.
}

/// Which class a register range is.
enum ClassKind : ubyte {
	callerSaved, /// `compiler.assembler.caller_saved_registers`.
	argument, /// `argument_registers`, where a call passes its arguments; never given to a value.
	calleeSaved, /// `callee_saved_registers`.
}

/// A range of registers a machine declared as one of its classes (`compiler.assembler.caller_saved_registers` and the others), at the call that declared it.
struct Class {
	mixin ecrs.relation.Relates!"site";
	ulong first; /// Its first register.
	ulong last; /// Its last register, inclusive.
	ClassKind kind; /// Which class.
}

/// One comptime parameter bound in an emitted function specialization (`C-Specialize`, `C-RuntimeParam`).
struct KeyEntry {
	mixin ecrs.relation.Relates!"parameter";
	doir.core.components.semantics.Comptime value; /// The comptime value the parameter is bound to.
}

/// One runtime parameter of an emitted function specialization, with its substituted type (`C-RuntimeParam`).
struct RuntimeParameter {
	mixin ecrs.relation.Relates!("parameter", "type");
}

/// A function specialization that survives inlining, emitted once after the program's lines (`L-Lower`, `C-Specialize`).
struct Function {
	mixin ecrs.relation.Relates!"routine";
	ulong labelNumber; /// Its entry label's unique number.
	fp.dynarray.DynamicArray!KeyEntry key; /// Its comptime parameters and their bound values; owned.
	fp.dynarray.DynamicArray!RuntimeParameter runtimeParameters; /// Its runtime parameters, in argument-register order; owned.
}

/// A call of an emitted function specialization, from another or from the program, which a recursion check reads.
struct CallEdge {
	mixin ecrs.relation.Relates!("caller", "callee", "site");
	size_t callerIndex = fp.pointer.notFound; /// Caller specialization index in `Lowering.functions`, or `notFound` from the program root.
	size_t calleeIndex = fp.pointer.notFound; /// Callee specialization index in `Lowering.functions`.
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
	ecrs.registry.EntityId standard = ecrs.registry.invalidEntity; /// The root of `std`'s level, whose functions are always inlined.
	fp.dynarray.DynamicArray!Function functions; /// The functions to emit, in the order first called; owned.
	fp.dynarray.DynamicArray!CallEdge calls; /// Every call of an emitted function; owned.
	ecrs.registry.EntityId emitting = ecrs.registry.invalidEntity; /// The function whose body is being emitted, whose `std.return` is `emit_return`.
	size_t emittingIndex = fp.pointer.notFound; /// Index in `functions` of the specialization being emitted, or `notFound`.
	ecrs.registry.EntityId activeCall = ecrs.registry.invalidEntity; /// The call line `compiler_impl.call` is marshaling runtime operands for.
	const(ecrs.registry.EntityId)[] activeOperands; /// The runtime-parameter arguments of `activeCall` (`C-RuntimeParam`), borrowed while `call` runs.
	size_t emittedFunctions; /// How many queued functions `lower_functions` emitted.
	ulong nextLabel; /// The last label number handed out, so every placement and specialization gets a distinct one from 1.
	ulong registers; /// How many registers were given out.
	size_t lines; /// How many of the program's lines were lowered.
	bool comptime; /// Whether this compiles a comptime evaluation for the comptime host, where a constant meeting runtime code is loaded into a register (`C-Interpret`).
	ulong hostCallOpcode = noRegister; /// Mizu extension instruction ID for `HostServices` calls in comptime mode (`H-Hook`), or `noRegister`.
	fp.dynarray.DynamicArray!HostCallSite hostCalls; /// Dynamic `HostServices` calls emitted for the comptime host (`H-Hook`); owned.
	size_t dynamicDepth; /// Nesting depth inside runtime branches or emitted function bodies.
	Lowering* outer; /// The lowering the builtins worked on before this comptime one, which they return to after it, borrowed; null for none.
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
	foreach (ref item; fp.dynarray.slice(lowering.functions)) {
		fp.dynarray.free(item.key);
		fp.dynarray.free(item.runtimeParameters);
	}
	fp.dynarray.free(lowering.classes);
	fp.dynarray.free(lowering.bindings);
	fp.dynarray.free(lowering.labels);
	fp.dynarray.free(lowering.functions);
	fp.dynarray.free(lowering.calls);
	fp.dynarray.free(lowering.hostCalls);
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
	if (foldLegacyFrame(lowering, evaluation, call, path, result)) return doir.core.host.HookResult.done;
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
		immutable named = runtime ? registerFor(lowering, evaluation, given[1].entity) : noRegister;
		if (named != noRegister) return number(named, result);
		// Inside a comptime evaluation there is no stage to cross, so a constant is loaded where runtime code needs it (C-Interpret).
		const constant = constantGiven(lowering, evaluation, given);
		if (!constant.isNull) return load(lowering, evaluation, call, constant.get, result);
		// A constant reaching a primitive's operand is the program's mistake, at the line being lowered (WF-ToRuntime).
		immutable number = given.length == 2 && (given[1].kind == doir.core.components.semantics.ComptimeKind.integer || given[1].kind == doir.core.components.semantics.ComptimeKind.float_);
		if (number && lowering.current != ecrs.registry.invalidEntity) return failWith(evaluation, lowering.current, "WF-ToRuntime: a constant is an operand of runtime code here, without `std.comptime_to_runtime`", "name the constant and convert it with `std.comptime_to_runtime` first");
		return failWith(evaluation, call, "REG-Phys: `register_for` gives the register of a runtime value, and this argument is not one", "pass it a parameter bound to a runtime value; a constant needs `std.comptime_to_runtime` first");
	}
	if (path == "assembler.placed_label" || path == "assembler.label_number") {
		immutable label = path == "assembler.placed_label" ? lowering.current : labelOf(given);
		immutable placed = numberOf(lowering, label);
		if (placed != 0) return number(placed, result);
		return failWith(evaluation, call, "B-Label: this names no label lowering placed", "pass a declaration bound to `std.place_label()`, in the body running for a call");
	}
	if (path == "argument_count" || path == "argument") {
		// A call's runtime operands, which the calling convention passes (L-Mono, T-Sig, C-RuntimeParam).
		immutable named = given.length != 0 && given[0].kind == doir.core.components.semantics.ComptimeKind.entity;
		const(ecrs.registry.EntityId)[] arguments = null;
		if (named && given[0].entity == lowering.activeCall) arguments = lowering.activeOperands;
		else if (named) {
			auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, given[0].entity);
			if (inputs !is null) arguments = fp.dynarray.slice(inputs.related);
		}
		if (path == "argument_count") {
			// A count the machine compares and adds to, so it carries the type its line declares (C-Interpret).
			result = doir.core.components.semantics.Comptime([typeResolved(lowering, evaluation, call)], arguments.length, doir.core.components.semantics.ComptimeKind.integer);
			return doir.core.host.HookResult.done;
		}
		if (given.length == 2 && given[1].bits < arguments.length) {
			result = doir.core.components.semantics.Comptime([arguments[given[1].bits]], 0, doir.core.components.semantics.ComptimeKind.entity);
			return doir.core.host.HookResult.done;
		}
		return failWith(evaluation, call, "T-Sig: `argument` names no argument of this call", "ask for an index below `argument_count(call)`");
	}
	doir.core.evaluation.pending(evaluation, call, "pinning and sharing registers need the register allocator (roadmap.md Phase 9)");
	return doir.core.host.HookResult.pending;
}

// Temporary frame query fallback for legacy `doir.comptime` until Slice 6 moves comptime onto `doir.core.backends.mizu`.
private bool foldLegacyFrame(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] path, ref doir.core.components.semantics.Comptime result) {
	if (path == "assembler.frame_size" || path == "assembler.stack_offset") {
		result = doir.core.components.semantics.Comptime([typeResolved(lowering, evaluation, call)], 0xFFFF_FFFFUL, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	if (path == "assembler.callee_saved_count" || path == "assembler.callee_saved_at") {
		result = doir.core.components.semantics.Comptime([typeResolved(lowering, evaluation, call)], 0, doir.core.components.semantics.ComptimeKind.integer);
		return true;
	}
	return false;
}

/// The passes lowering provides (`L-Lower`), which an edge onto builtin names in its pass list, `sequential(...)` or one name.
/// `inline_functions` lowers the program's lines, inlining what does not survive, and `lower_functions` emits what does; registers, immediates and labels are assigned and materialized as the machine's bodies run inside them, so those three passes check what the two left.
static immutable string[5] providedPasses = ["inline_functions", "assign_registers", "materialize_immediates", "materialize_labels", "lower_functions"];

/// Runs the passes `passes` names, in order, lowering each `Runtime` line of `program`'s root onto the host target whose backend is `host`, then runs the host's `compiler_impl.write_object` if a line was lowered.
/// A name lowering does not provide is an error at `edge`, the `lower_to` call whose list it is.
///
/// Params:
///   lowering = The lowering.
///   evaluation = The build's evaluation, every level evaluated.
///   program = The program's root.
///   host = The host target backend's root.
///   standard = The root of `std`'s level, or `invalidEntity`.
///   passes = The pass list of the host's edge onto builtin.
///   edge = That edge's `lower_to` call, where an error goes.
///
/// Returns: How it went.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Lowering lowering;
/// scope(exit) free(lowering);
/// immutable program = ecrs.context.addEntity(store);
/// assert(lower(lowering, evaluation, program, ecrs.context.addEntity(store), ecrs.registry.invalidEntity, "sequential(inline_functions, lower_functions)", program) == Lowered.done);
/// ---
Lowered lower(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program, ecrs.registry.EntityId host, ecrs.registry.EntityId standard, const(char)[] passes, ecrs.registry.EntityId edge) {
	lowering.host = host;
	lowering.standard = standard;
	const(char)[][providedPasses.length] order;
	immutable count = parsePasses(passes, order);
	if (count == 0) return failed(evaluation, edge, "L-Lower: this pass list names no pass, or one lowering does not provide", "write `sequential(...)` over inline_functions, assign_registers, materialize_immediates, materialize_labels and lower_functions");
	bool inlined = false;
	foreach (name; order[0 .. count]) {
		Lowered ran = Lowered.done;
		if (name == "inline_functions") {
			ran = lowerProgram(lowering, evaluation, program);
			inlined = true;
		} else if (name == "lower_functions") ran = emitFunctions(lowering, evaluation);
		else if (name == "assign_registers") ran = checkRegisters(lowering, evaluation, program);
		else if (name == "materialize_labels") ran = checkLabels(lowering, evaluation, program);
		if (ran != Lowered.done) return ran;
	}
	if (!inlined && hasRuntimeLine(evaluation, program)) return failed(evaluation, edge, "L-Lower: the host's edge onto builtin has no `inline_functions`, so the program's runtime lines are never lowered", "add `inline_functions` to its pass list");
	if (lowering.lines == 0) return Lowered.done;
	if (fp.dynarray.size(lowering.functions) != 0 && lowering.emittedFunctions == 0) return failed(evaluation, edge, "L-Lower: the program calls functions that survive inlining, and the host's edge onto builtin has no `lower_functions` after `inline_functions`", "add `lower_functions` to its pass list, after `inline_functions`");
	static immutable string[2] writer = ["compiler_impl", "write_object"];
	immutable write = findPath(evaluation, host, writer[]);
	if (write == ecrs.registry.invalidEntity) return failed(evaluation, program, "O-Format: the host target has no `compiler_impl.write_object`, so the program's code is never written", "paste an executable format into the host's backend namespace beside its machine");
	return inlineBody(lowering, evaluation, program, write, null, 0);
}

/// Compiles a comptime call for the comptime host (`C-Interpret`, `roadmap.md` Phase 7d): each argument's value loaded into a register, the call, a halt, then every function it calls.
/// `lowering` must be a fresh one in comptime mode holding the host's register classes; `value` gets what the call hands back, a register or a constant.
/// Its code goes where the host's encoders write, which the caller cuts back out.
///
/// Params:
///   lowering = A fresh lowering, `comptime` set.
///   evaluation = The build's evaluation.
///   call = The declaration holding the call.
///   routine = The function it calls, which has a body.
///   values = Its arguments' values, one per written argument.
///   host = The host target backend's root.
///   standard = The root of `std`'s level, or `invalidEntity`.
///   value = Where the call's value goes.
///
/// Returns: How it went.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Lowering lowering;
/// scope(exit) free(lowering);
/// lowering.comptime = true;
/// immutable call = ecrs.context.addEntity(store), host = ecrs.context.addEntity(store);
/// Binding value;
/// assert(compileCall(lowering, evaluation, call, call, null, host, ecrs.registry.invalidEntity, value) == Lowered.pending, "a host with no std.halt cannot stop the run");
/// ---
Lowered compileCall(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ecrs.registry.EntityId host, ecrs.registry.EntityId standard, ref Binding value) {
	assert(lowering.comptime, "a comptime call compiles in comptime mode");
	lowering.host = host;
	lowering.standard = standard;
	static immutable string[2] halting = ["std", "halt"];
	immutable halt = findPath(evaluation, host, halting[]);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*evaluation.store, call);
	const arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (halt == ecrs.registry.invalidEntity || arguments.length != values.length || values.length > maxArguments) {
		doir.core.evaluation.pending(evaluation, call, "the comptime host compiles only a call whose arguments it can bind, on a target with `std.halt`");
		return Lowered.pending;
	}
	Binding[maxArguments] given;
	foreach (i, argument; arguments) {
		given[i] = Binding([argument, values[i].entity], values[i], noRegister);
		if (!fp.dynarray.pushBack(lowering.bindings, given[i])) return refusedLowering(evaluation);
	}
	immutable called = survives(lowering, evaluation, routine, given[0 .. values.length]) ? emitCall(lowering, evaluation, call, routine, given[0 .. values.length], 1) : inlineBody(lowering, evaluation, call, routine, given[0 .. values.length], 1);
	if (called != Lowered.done) return called;
	const result = bindingOf(lowering, call);
	if (result is null) {
		doir.core.evaluation.pending(evaluation, call, "this call hands no value back that the comptime host can read");
		return Lowered.pending;
	}
	value = *result;
	immutable halted = inlineBody(lowering, evaluation, call, halt, null, 1);
	return halted == Lowered.done ? emitFunctions(lowering, evaluation) : halted;
}

// `inline_functions`: lowers each `Runtime` line of the program's root in lexical order (L-Entry).
private Lowered lowerProgram(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	auto store = evaluation.store;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, program);
	if (block is null) return Lowered.done;
	if (!numberLabels(lowering, evaluation, fp.dynarray.slice(block.related))) return refusedLowering(evaluation);
	foreach (line; fp.dynarray.slice(block.related)) {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, line)) continue;
		Yield yield;
		immutable lowered = lowerLine(lowering, evaluation, line, 0, false, yield);
		if (lowered != Lowered.done) return lowered;
		++lowering.lines;
	}
	return Lowered.done;
}

// `assign_registers`: every runtime line of the program's root that declares a value with bits is bound to a register or a value (REG-Virt).
private Lowered checkRegisters(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	auto store = evaluation.store;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, program);
	if (block is null || lowering.lines == 0) return Lowered.done;
	foreach (line; fp.dynarray.slice(block.related)) {
		if (!ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*store, line)) continue;
		const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*store, typeWritten(evaluation, line));
		if (definition !is null && definition.size != 0 && bindingOf(lowering, line) is null) return failed(evaluation, line, "REG-Virt: this runtime value was given no register", "have the machine's body for its callee ask for `return_register`, or hand a value back");
	}
	return Lowered.done;
}

// `materialize_labels`: every label of the program's root was numbered where it is placed (B-Label).
private Lowered checkLabels(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	auto store = evaluation.store;
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, program);
	if (block is null || lowering.lines == 0) return Lowered.done;
	foreach (line; fp.dynarray.slice(block.related)) {
		const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, line);
		char[256] buffer;
		if (call is null || doir.core.folding.stdPath(evaluation, doir.core.types.through(*store, call.callee), buffer) != "place_label") continue;
		if (numberOf(lowering, line) == 0) return failed(evaluation, line, "B-Label: this label was never numbered", "place labels with `std.place_label()` at a block's level");
	}
	return Lowered.done;
}

// Whether the program's root has a line marked `Runtime`.
private bool hasRuntimeLine(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId program) {
	auto block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, program);
	if (block is null) return false;
	foreach (line; fp.dynarray.slice(block.related))
		if (ecrs.context.hasComponent!(doir.core.components.semantics.Runtime)(*evaluation.store, line)) return true;
	return false;
}

// The pass names `passes` lists, `sequential(a, b)` or one name, into `order`; 0 if it is malformed or names one lowering does not provide.
private size_t parsePasses(const(char)[] passes, ref const(char)[][providedPasses.length] order) {
	const(char)[] list = trimmed(passes);
	if (fp.string.startsWith(list, "sequential(") && list.length > "sequential(".length && list[$ - 1] == ')') list = list["sequential(".length .. $ - 1];
	size_t count = 0;
	size_t start = 0;
	foreach (i; 0 .. list.length + 1) {
		if (i < list.length && list[i] != ',') continue;
		const name = trimmed(list[start .. i]);
		start = i + 1;
		bool provided = false;
		foreach (known; providedPasses) provided |= known == name;
		if (!provided || count == order.length) return 0;
		order[count++] = name;
	}
	return count;
}

private const(char)[] trimmed(const(char)[] text) {
	while (text.length && (text[0] == ' ' || text[0] == '\t')) text = text[1 .. $];
	while (text.length && (text[$ - 1] == ' ' || text[$ - 1] == '\t')) text = text[0 .. $ - 1];
	return text;
}


// --- the walk ----------------------------------------------------------------

// What a block or body handed back: nothing yet, or the binding of its `block_result` or `return`; an emitted function's return has already jumped back.
private struct Yield {
	bool yielded;
	bool returned;
	bool emitted;
	Binding value;
}

// Lowers `entries`, a machine's body if `machine`, until one hands a value back; numbers their labels first, so a jump may name a later one.
// bounded: `maxDepth`, which `lowerLine` checks before nesting
private Lowered lowerEntries(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] entries, size_t depth, bool machine, ref Yield yield) {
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
			const found = lookUp(lowering, evaluation, entry);
			if (!found.isNull && !rebind(lowering, entry, found.get)) return refusedLowering(evaluation);
			continue;
		}
		immutable lowered = lowerLine(lowering, evaluation, entry, depth, machine, yield);
		if (lowered != Lowered.done || yield.yielded) return lowered;
	}
	return Lowered.done;
}

// Lowers the call `line` holds: folds a comptime one, splices `run_block` and comptime `if` blocks, ends at a terminator, else inlines its callee.
// bounded: `maxDepth`, checked before each nesting
private Lowered lowerLine(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, size_t depth, bool machine, ref Yield yield) {
	auto store = evaluation.store;
	if (depth >= maxDepth) {
		doir.core.evaluation.pending(evaluation, line, "lowering inlines bodies no deeper than this; a function inlined into itself needs a call of its own");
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
	if (path == "return" || path == "block_result") return lowerTerminator(lowering, evaluation, line, path == "return", given[0 .. arguments.length], depth, yield);
	if (path == "run_block" && arguments.length == 1) return splice(lowering, evaluation, line, given[0], depth, machine, yield);
	if (path == "comptime_to_runtime" && arguments.length == 1) {
		immutable checked = checkToRuntime(lowering, evaluation, line, given[0]);
		if (checked != Lowered.done) return checked;
		if (lowering.comptime && given[0].register != noRegister) return rebind(lowering, line, given[0]) ? Lowered.done : refusedLowering(evaluation);
	}
	if (isComptimeIf(path, given[0 .. arguments.length])) return splice(lowering, evaluation, line, given[0].value.bits ? given[1] : given[2], depth, false, yield);
	if (shouldFoldLine(lowering, evaluation, line, path, runtime)) return foldLine(lowering, evaluation, line, given[0 .. arguments.length], false);
	immutable definition = definitionOf(evaluation, callee, lowering.host);
	if (definition == ecrs.registry.invalidEntity) return lowerPrototype(lowering, evaluation, line, callee, path, given[0 .. arguments.length], depth);
	if (survives(lowering, evaluation, definition, given[0 .. arguments.length])) return emitCall(lowering, evaluation, line, definition, given[0 .. arguments.length], depth);
	return inlineBody(lowering, evaluation, line, definition, given[0 .. arguments.length], depth);
}

// Handles `std.return` and `std.block_result` at `line`, emitting a return when ending the active emitted function (`WF-Term`).
private Lowered lowerTerminator(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, bool returned, const(Binding)[] given, size_t depth, ref Yield yield) {
	yield.yielded = true;
	yield.returned = returned;
	if (given.length == 1) yield.value = given[0];
	if (!yield.returned || lowering.emitting == ecrs.registry.invalidEntity || enclosingFunction(evaluation, line) != lowering.emitting) return Lowered.done;
	yield.emitted = true;
	return emitReturn(lowering, evaluation, line, yield.value, given.length == 1, depth);
}

// Whether `line` is a `std.if` whose condition is already a comptime integer (`C-Splice`).
private bool isComptimeIf(const(char)[] path, const(Binding)[] given) {
	return path == "if" && given.length == 3 && given[0].register == noRegister && given[0].value.kind == doir.core.components.semantics.ComptimeKind.integer;
}

// Whether `line` should fold at comptime rather than lower to machine code (`C-Call`, `B-Loop`, `H-Hook`).
private bool shouldFoldLine(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, const(char)[] path, bool runtime) {
	if (runtime || path == "while" || path == "for") return false;
	if (lowering.comptime && lowering.hostCallOpcode != noRegister && lowering.dynamicDepth > 0 && isEffectfulHook(path)) return false;
	return (doir.core.folding.calleeFlags(evaluation, line) & doir.core.components.ast.Flags.NeverComptime) == 0;
}

// Lowers a bodyless prototype at `line`: dispatches a `HostServices` hook on Mizu in comptime mode (`H-Hook`), else leaves the line pending.
private Lowered lowerPrototype(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId callee, const(char)[] path, const(Binding)[] given, size_t depth) {
	if (lowering.comptime && lowering.hostCallOpcode != noRegister) {
		immutable hook = doir.core.host.find(doir.core.host.table, path, doir.core.host_names.hostRevision);
		if (hook !is null) return emitHostCall(lowering, evaluation, line, callee, hook, given, depth);
	}
	doir.core.evaluation.pending(evaluation, line, "the host target gives this callee no body to lower it with yet (roadmap.md Phase 7c)");
	return Lowered.pending;
}

// The most arguments a lowered call may pass.
private enum size_t maxArguments = maxHostArguments;

// Rejects `std.comptime_to_runtime` on an already-runtime value (`C-ToRuntime`), a function (`C-FnType`), or an always-comptime type (`C-Type`).
private Lowered checkToRuntime(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ref const Binding operand) {
	if (!lowering.comptime && operand.register != noRegister)
		return failed(evaluation, line, "C-ToRuntime: this value is already runtime, so `std.comptime_to_runtime` cannot convert it", "pass a comptime value to `std.comptime_to_runtime`, or use this runtime binding directly");
	immutable type = typeResolved(lowering, evaluation, line);
	if (type == ecrs.registry.invalidEntity) return Lowered.done;
	if (doir.core.types.shapeOf(*evaluation.store, type) == doir.core.types.Shape.function_)
		return failed(evaluation, line, "C-FnType: a function is a comptime binding with no runtime form", "convert its address with `std.functions.address` instead");
	if ((doir.core.types.flagsAt(evaluation, type, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0)
		return failed(evaluation, line, "C-Type: a value of an always-comptime type has no runtime form", "keep this value at comptime instead of calling `std.comptime_to_runtime`");
	return Lowered.done;
}

// Whether `path` is a side-effecting `HostServices` hook that must run dynamically inside runtime control flow (`H-Hook`).
private bool isEffectfulHook(const(char)[] path) {
	return path == "diagnostics.assert"
		|| path == "meta.types.always_comptime" || path == "meta.types.never_comptime"
		|| path == "meta.types.union" || path == "meta.types.packed"
		|| path == "meta.functions.always_inline" || path == "meta.functions.never_inline"
		|| path == "meta.functions.always_inline_recursively" || path == "pointers.read_only";
}

// How a Mizu register carries a value across `HostServices`.
private struct ScalarLayout {
	doir.core.components.semantics.ComptimeKind kind;
	ulong mask;
}

// Describes how a Mizu register carries a value of `type` across `HostServices`; null if it cannot fit in one register.
private std.typecons.Nullable!ScalarLayout registerValueKind(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	if (type == ecrs.registry.invalidEntity) return typeof(return).init;
	char[128] builtinBuffer;
	char[256] buffer;
	if (type == doir.core.resolution.builtinNamed(evaluation, "type")
		|| doir.core.profile.builtinPath(evaluation, type, builtinBuffer) == "entity"
		|| doir.core.folding.stdPath(evaluation, type, buffer) == "meta.entity")
		return typeof(return)(ScalarLayout(doir.core.components.semantics.ComptimeKind.entity, ulong.max));
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.base) return typeof(return).init;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition is null || definition.size == 0 || definition.size > 64) return typeof(return).init;
	immutable flags = doir.core.types.flagsAt(evaluation, type, doir.core.positions.end);
	immutable kind = (flags & doir.core.components.ast.Flags.Float) != 0 ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
	immutable mask = definition.size >= 64 ? ulong.max : (ulong(1) << definition.size) - 1;
	return typeof(return)(ScalarLayout(kind, mask));
}

// Emits a Mizu `hostCall` opcode for `HostServices` hook `hook` at `line` (`H-Hook`).
private Lowered emitHostCall(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId prototype, doir.core.host.Hook hook, const(Binding)[] given, size_t depth) {
	static immutable string[2] emitterPath = ["mizu", "emit_immediate"];
	immutable emitImmediate = findPath(evaluation, lowering.host, emitterPath[]);
	if (emitImmediate == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(evaluation, line, "the host target has no `mizu.emit_immediate` to emit a comptime host hook");
		return Lowered.pending;
	}
	immutable resultType = typeResolved(lowering, evaluation, line);
	HostCallSite site;
	site.call = line;
	site.prototype = prototype;
	site.resultType = resultType;
	site.hook = hook;
	site.argumentCount = given.length;
	foreach (i, ref bound; given) {
		if (bound.register == noRegister) {
			site.arguments[i] = HostArgument([bound.value.entity], bound.value, noRegister, ulong.max, bound.value.kind);
			continue;
		}
		immutable argType = bound.type != ecrs.registry.invalidEntity ? typeResolvedEntity(lowering, bound.type) : typeResolved(lowering, evaluation, bound.entity);
		immutable layout = registerValueKind(evaluation, argType);
		if (layout.isNull) {
			doir.core.evaluation.pending(evaluation, line, "a runtime operand to this HostServices hook is not a scalar or entity the comptime host can marshal");
			return Lowered.pending;
		}
		site.arguments[i] = HostArgument([argType], doir.core.components.semantics.Comptime.init, bound.register, layout.get.mask, layout.get.kind);
	}
	ulong destination = 0;
	immutable voidType = doir.core.resolution.builtinNamed(evaluation, "void");
	if (resultType != ecrs.registry.invalidEntity && resultType != voidType) {
		immutable resultLayout = registerValueKind(evaluation, resultType);
		if (resultLayout.isNull) {
			doir.core.evaluation.pending(evaluation, line, "this HostServices hook returns a type the comptime host cannot carry in a register");
			return Lowered.pending;
		}
		destination = nextRegister(lowering, evaluation);
		if (destination == noRegister) return failed(evaluation, line, "REG-Phys: the comptime evaluation has more runtime values than Mizu has registers", "compute fewer values in one comptime call");
		++lowering.registers;
		site.hasResult = true;
		site.entityResult = resultLayout.get.kind == doir.core.components.semantics.ComptimeKind.entity;
	}
	immutable siteIndex = fp.dynarray.size(lowering.hostCalls);
	if (siteIndex > uint.max || !fp.dynarray.pushBack(lowering.hostCalls, site)) return refusedLowering(evaluation);
	immutable word = doir.core.resolution.builtinNamed(evaluation, "pointer_sized");
	immutable Binding[3] operands = [
		Binding([ecrs.registry.invalidEntity, word], doir.core.components.semantics.Comptime([word], lowering.hostCallOpcode, doir.core.components.semantics.ComptimeKind.integer), noRegister),
		Binding([ecrs.registry.invalidEntity, word], doir.core.components.semantics.Comptime([word], destination, doir.core.components.semantics.ComptimeKind.integer), noRegister),
		Binding([ecrs.registry.invalidEntity, word], doir.core.components.semantics.Comptime([word], siteIndex, doir.core.components.semantics.ComptimeKind.integer), noRegister),
	];
	immutable emitted = inlineBody(lowering, evaluation, line, emitImmediate, operands[], depth);
	if (emitted != Lowered.done) return emitted;
	immutable Binding boundLine = site.hasResult
		? Binding([line, resultType], doir.core.components.semantics.Comptime.init, destination)
		: Binding([line, resultType], doir.core.components.semantics.Comptime.init, noRegister);
	return fp.dynarray.pushBack(lowering.bindings, boundLine) ? Lowered.done : refusedLowering(evaluation);
}

// Folds a comptime line with its arguments' values, a builtin receiving a runtime argument's binding (C-Valid), and binds the line to the value.
private Lowered foldLine(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, const(Binding)[] given, bool builtin) {
	doir.core.components.semantics.Comptime[maxArguments] values;
	foreach (i, ref bound; given) {
		if (bound.register != noRegister && !builtin) return failed(evaluation, line, "C-Call: a runtime value reaches a call lowering folds", "convert the constants this call reads with `std.comptime_to_runtime`, not its result");
		values[i] = bound.register == noRegister ? bound.value : doir.core.components.semantics.Comptime([bound.entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	}
	doir.core.components.semantics.Comptime result;
	immutable savedTypeHook = evaluation.typeHook;
	void* savedTypeContext;
	savedTypeContext = evaluation.typeContext;
	evaluation.typeHook = &boundType;
	evaluation.typeContext = &lowering;
	scope(exit) {
		evaluation.typeHook = savedTypeHook;
		evaluation.typeContext = savedTypeContext;
	}
	final switch (doir.core.folding.foldCallWith(evaluation, line, line, values[0 .. given.length], result)) {
		case doir.core.folding.Folding.folded:
			if (result.kind != doir.core.components.semantics.ComptimeKind.entity && result.entity != ecrs.registry.invalidEntity) result.entity = typeResolvedEntity(lowering, result.entity);
			return fp.dynarray.pushBack(lowering.bindings, Binding([line, ecrs.registry.invalidEntity], result, noRegister)) ? Lowered.done : refusedLowering(evaluation);
		case doir.core.folding.Folding.notACall, doir.core.folding.Folding.failed: return Lowered.failed;
		case doir.core.folding.Folding.pending:
			if (evaluation.pendingAt == ecrs.registry.invalidEntity) doir.core.evaluation.pending(evaluation, line, "this comptime call does not fold without a comptime host (roadmap.md Phase 7d)");
			return Lowered.pending;
	}
}

// Lowers the block `chosen` names at `line`, binding the line to its `block_result`; a `return` ends an emitted function's branch, or else the caller.
// bounded: `maxDepth`, through `lowerEntries`
private Lowered splice(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ref const Binding chosen, size_t depth, bool branch, ref Yield yield) {
	auto block = chosen.register != noRegister ? null : ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, chosen.value.entity);
	if (block is null) return failed(evaluation, line, "B-Inline: this splices something that is not a block", "pass a block declared with `: block = { ... }`");
	Yield inner;
	if (branch) ++lowering.dynamicDepth;
	scope(exit) if (branch) --lowering.dynamicDepth;
	immutable lowered = lowerEntries(lowering, evaluation, fp.dynarray.slice(block.related), depth + 1, false, inner);
	if (lowered != Lowered.done || !inner.yielded) return lowered;
	if (!inner.returned) return rebind(lowering, line, inner.value) ? Lowered.done : refusedLowering(evaluation);
	if (branch && inner.emitted) return Lowered.done;
	if (!branch) {
		yield = inner;
		return Lowered.done;
	}
	doir.core.evaluation.pending(evaluation, line, "a return inside a runtime branch of an inlined function needs a join, which lowering does not build yet; leave the function without always_inline");
	return Lowered.pending;
}

// Inlines `definition`'s body for `line`, parameters bound to `given` (D-Deduce); the line takes the register the body asks for, or the value it hands back.
// bounded: `maxDepth`, through `lowerEntries`
private Lowered inlineBody(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId definition, const(Binding)[] given, size_t depth) {
	auto store = evaluation.store;
	immutable bound = bindParameters(lowering, evaluation, line, definition, given);
	if (bound == Bound.refused) return refusedLowering(evaluation);
	if (bound == Bound.mismatched) return failed(evaluation, line, "L-Lower: this call's arguments do not match the parameters of the body lowering inlines for it", "declare the target's body with the parameters of the prototype it defines");
	immutable savedLine = lowering.current, savedRegister = lowering.currentRegister;
	lowering.current = line;
	lowering.currentRegister = noRegister;
	Yield inner;
	immutable lowered = lowerEntries(lowering, evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, definition).related), depth + 1, within(*store, definition, lowering.host), inner);
	immutable asked = lowering.currentRegister;
	lowering.current = savedLine;
	lowering.currentRegister = savedRegister;
	if (lowered != Lowered.done || asked != noRegister || !inner.yielded) return lowered;
	return rebind(lowering, line, inner.value) ? Lowered.done : refusedLowering(evaluation);
}

// Whether a call of `definition` with `given` is emitted rather than inlined (`C-Inline`, `B-Inline`, `C-Specialize`).
private bool survives(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId definition, const(Binding)[] given) {
	auto store = evaluation.store;
	if (within(*store, definition, lowering.host) || within(*store, definition, lowering.standard)) return false;
	immutable type = typeWritten(evaluation, definition);
	if (doir.core.types.shapeOf(*store, type) != doir.core.types.Shape.function_) return false;
	immutable flags = doir.core.types.flagsAt(evaluation, type, doir.core.positions.end);
	if ((flags & (doir.core.components.ast.Flags.Inline | doir.core.components.ast.Flags.AlwaysComptime)) != 0) return false;
	immutable blockType = doir.core.resolution.builtinNamed(evaluation, "block");
	immutable packType = doir.core.resolution.builtinNamed(evaluation, "pack");
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, type);
	if (inputs !is null)
		foreach (parameter; fp.dynarray.slice(inputs.related)) {
			immutable parameterType = typeWritten(evaluation, parameter);
			if (parameterType == blockType || parameterType == packType) return false;
		}
	foreach (ref bound; given) {
		if (bound.register != noRegister || bound.value.kind != doir.core.components.semantics.ComptimeKind.entity) continue;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, bound.value.entity) && typeWritten(evaluation, bound.value.entity) == blockType) return false;
	}
	return true;
}

private enum size_t maxFormal = 2 * maxArguments;

private struct CallPlan {
	KeyEntry[maxFormal] key;
	size_t keyCount;
	RuntimeParameter[maxArguments] runtimeParameters;
	ecrs.registry.EntityId[maxArguments] operands;
	size_t runtimeCount;
}

// Whether a parameter of substituted type `parameterType` is comptime in an emitted body (`C-RuntimeParam`).
private bool isComptimeParameter(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parameterType) {
	if (parameterType == ecrs.registry.invalidEntity) return false;
	if (doir.core.types.shapeOf(*evaluation.store, parameterType) == doir.core.types.Shape.function_) return true;
	return (doir.core.types.flagsAt(evaluation, parameterType, doir.core.positions.end) & doir.core.components.ast.Flags.AlwaysComptime) != 0;
}

// Solves deduced parameters and splits `routine`'s parameters into `plan`'s specialization key (`C-Specialize`) and runtime operands (`C-RuntimeParam`, `WF-ToRuntime`).
private Lowered buildCallPlan(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId routine, const(Binding)[] given, ref CallPlan plan) {
	auto store = evaluation.store;
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, routine);
	if (declared is null) return given.length == 0 ? Lowered.done : failed(evaluation, line, "L-Lower: this call passes arguments to a callee with no function type", "declare the callee with a function type");
	immutable functionType = doir.core.types.through(*store, declared.type);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
	const formal = inputs is null ? null : fp.dynarray.slice(inputs.related);
	if (formal.length > maxFormal) return failed(evaluation, line, "L-Lower: this callee declares more parameters than lowering binds", "declare at most thirty-two parameters");
	auto callInputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, line);
	const arguments = callInputs is null ? null : fp.dynarray.slice(callInputs.related);
	immutable deduced = doir.core.resolution.builtinNamed(evaluation, "deduced_type");
	immutable typeBuiltin = doir.core.resolution.builtinNamed(evaluation, "type");
	Binding[maxFormal] explicitBindings;
	ecrs.registry.EntityId[maxFormal] explicitArguments;
	ecrs.registry.EntityId[maxFormal] solvedTypes;
	size_t next = 0;
	foreach (index, parameter; formal) {
		if (typeWritten(evaluation, parameter) == deduced) continue;
		if (next < given.length) {
			explicitArguments[index] = arguments[next];
			explicitBindings[index] = given[next++];
		} else {
			const defaultValue = doir.core.folding.valueOf(evaluation, parameter);
			if (defaultValue.isNull) return failed(evaluation, line, "L-Lower: this call passes too few arguments for the callee's parameters", "pass one argument per non-deduced parameter without a default");
			explicitArguments[index] = parameter;
			explicitBindings[index] = Binding([parameter, defaultValue.get.entity], defaultValue.get, noRegister);
		}
		if (typeWritten(evaluation, parameter) == typeBuiltin && explicitBindings[index].register == noRegister && explicitBindings[index].value.kind == doir.core.components.semantics.ComptimeKind.entity)
			solvedTypes[index] = explicitBindings[index].value.entity;
	}
	if (next != given.length) return failed(evaluation, line, "L-Lower: this call passes more arguments than the callee has parameters", "pass one argument per non-deduced parameter");
	solveDeducedInPlan(lowering, evaluation, line, formal, returned, deduced, explicitArguments[0 .. formal.length], explicitBindings[0 .. formal.length], solvedTypes[0 .. formal.length]);
	return classifyFormal(lowering, evaluation, line, formal, deduced, explicitArguments[0 .. formal.length], explicitBindings[0 .. formal.length], solvedTypes[0 .. formal.length], plan);
}

// Solves each `deduced type` parameter in `formal` from the arguments it types or from `line`'s destination type (`D-Deduce`, `D-Return`).
private void solveDeducedInPlan(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, const(ecrs.registry.EntityId)[] formal, const(doir.core.components.ast.FunctionReturn)* returned, ecrs.registry.EntityId deduced, const(ecrs.registry.EntityId)[] explicitArguments, const(Binding)[] explicitBindings, ecrs.registry.EntityId[] solvedTypes) {
	auto store = evaluation.store;
	foreach (index, parameter; formal) {
		if (typeWritten(evaluation, parameter) != deduced) continue;
		ecrs.registry.EntityId solved = ecrs.registry.invalidEntity;
		if (returned !is null && returned.type == parameter) solved = typeResolved(lowering, evaluation, line);
		foreach (j, typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			if (explicitBindings[j].register != noRegister && explicitBindings[j].type != ecrs.registry.invalidEntity) solved = explicitBindings[j].type;
			else if (explicitBindings[j].register == noRegister && explicitBindings[j].value.kind != doir.core.components.semantics.ComptimeKind.entity && explicitBindings[j].value.entity != ecrs.registry.invalidEntity) solved = explicitBindings[j].value.entity;
			else solved = typeResolved(lowering, evaluation, explicitArguments[j]);
			break;
		}
		solvedTypes[index] = solved;
	}
}

// Splits `formal` into `plan`'s comptime specialization key and runtime operands (`C-RuntimeParam`, `WF-ToRuntime`).
private Lowered classifyFormal(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, const(ecrs.registry.EntityId)[] formal, ecrs.registry.EntityId deduced, const(ecrs.registry.EntityId)[] explicitArguments, const(Binding)[] explicitBindings, const(ecrs.registry.EntityId)[] solvedTypes, ref CallPlan plan) {
	auto store = evaluation.store;
	foreach (index, parameter; formal) {
		if (typeWritten(evaluation, parameter) == deduced) {
			plan.key[plan.keyCount++] = KeyEntry([parameter], doir.core.components.semantics.Comptime([solvedTypes[index]], 0, doir.core.components.semantics.ComptimeKind.entity));
			continue;
		}
		const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, parameter);
		ecrs.registry.EntityId parameterType = ecrs.registry.invalidEntity;
		if (written !is null) {
			foreach (k, candidate; formal)
				if (candidate == written.type && solvedTypes[k] != ecrs.registry.invalidEntity) parameterType = solvedTypes[k];
			if (parameterType == ecrs.registry.invalidEntity) parameterType = typeResolvedEntity(lowering, doir.core.types.through(*store, written.type));
		}
		if (isComptimeParameter(evaluation, parameterType)) {
			if (explicitBindings[index].register != noRegister) return failed(evaluation, line, "C-Valid: a runtime value reaches a comptime parameter", "pass a comptime value to this parameter");
			plan.key[plan.keyCount++] = KeyEntry([parameter], explicitBindings[index].value);
			continue;
		}
		if (explicitBindings[index].register == noRegister && !lowering.comptime) return failed(evaluation, line, "WF-ToRuntime: a call that is emitted passes only runtime values, and this argument is a constant", "convert it with `std.comptime_to_runtime` first");
		if (plan.runtimeCount >= maxArguments) return failed(evaluation, line, "L-Lower: this call passes more runtime arguments than lowering binds", "pass at most sixteen runtime arguments");
		plan.runtimeParameters[plan.runtimeCount] = RuntimeParameter([parameter, parameterType]);
		plan.operands[plan.runtimeCount] = explicitArguments[index];
		++plan.runtimeCount;
	}
	return Lowered.done;
}

private bool sameSpecialization(ref const Function existing, ecrs.registry.EntityId routine, const(KeyEntry)[] key) {
	if (existing.routine != routine || fp.dynarray.size(existing.key) != key.length) return false;
	foreach (i, ref entry; fp.dynarray.slice(existing.key))
		if (entry.parameter != key[i].parameter || entry.value.kind != key[i].value.kind || entry.value.entity != key[i].value.entity || entry.value.bits != key[i].value.bits) return false;
	return true;
}

// Finds `routine`'s specialization for `plan.key` in `lowering.functions`, or queues a new one; `notFound` on refusal.
private size_t ensureSpecialization(ref Lowering lowering, ecrs.registry.EntityId routine, ref const CallPlan plan) {
	foreach (i, ref existing; fp.dynarray.slice(lowering.functions))
		if (sameSpecialization(existing, routine, plan.key[0 .. plan.keyCount])) return i;
	Function made = Function([routine], ++lowering.nextLabel);
	foreach (ref entry; plan.key[0 .. plan.keyCount])
		if (!fp.dynarray.pushBack(made.key, entry)) {
			fp.dynarray.free(made.key);
			return fp.pointer.notFound;
		}
	foreach (ref parameter; plan.runtimeParameters[0 .. plan.runtimeCount])
		if (!fp.dynarray.pushBack(made.runtimeParameters, parameter)) {
			fp.dynarray.free(made.key);
			fp.dynarray.free(made.runtimeParameters);
			return fp.pointer.notFound;
		}
	if (fp.dynarray.pushBack(lowering.functions, made)) return fp.dynarray.size(lowering.functions) - 1;
	fp.dynarray.free(made.key);
	fp.dynarray.free(made.runtimeParameters);
	return fp.pointer.notFound;
}

// Emits a call of `routine` at `line` through the host's `compiler_impl.call`, queueing its specialization once (`T-Sig`, `C-Specialize`).
private Lowered emitCall(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId routine, const(Binding)[] given, size_t depth) {
	CallPlan plan;
	immutable planned = buildCallPlan(lowering, evaluation, line, routine, given, plan);
	if (planned != Lowered.done) return planned;
	if (plan.runtimeCount > argumentRegisters(lowering, evaluation)) return failed(evaluation, line, "T-Sig: this call passes more arguments than the target has argument registers, and nothing is passed in memory until roadmap.md Phase 9", "pass fewer arguments");
	immutable index = ensureSpecialization(lowering, routine, plan);
	if (index == fp.pointer.notFound) return refusedLowering(evaluation);
	immutable labelNumber = lowering.functions[index].labelNumber;
	if (!fp.dynarray.pushBack(lowering.labels, Label([routine], labelNumber))) return refusedLowering(evaluation);
	if (!fp.dynarray.pushBack(lowering.calls, CallEdge([lowering.emitting, routine, line], lowering.emittingIndex, index))) return refusedLowering(evaluation);
	immutable hook = hookNamed(lowering, evaluation, "call");
	if (hook == ecrs.registry.invalidEntity) return failed(evaluation, line, "T-Sig: the host target has no `compiler_impl.call`, so a call that survives inlining cannot be emitted", "give the machine its calling-convention hooks, or mark the function always_inline");
	immutable savedCall = lowering.activeCall;
	const savedOperands = lowering.activeOperands;
	lowering.activeCall = line;
	lowering.activeOperands = plan.operands[0 .. plan.runtimeCount];
	scope(exit) {
		lowering.activeCall = savedCall;
		lowering.activeOperands = savedOperands;
	}
	immutable Binding[2] handles = [Binding([routine, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([routine], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister), Binding([line, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([line], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister)];
	immutable called = inlineBody(lowering, evaluation, line, hook, handles[], depth);
	if (called != Lowered.done) return called;
	const result = bindingOf(lowering, line);
	if (result is null || result.register == noRegister) return Lowered.done;
	// The call's register holds the function's value, of the type the line declares.
	return fp.dynarray.pushBack(lowering.bindings, Binding([line, typeResolved(lowering, evaluation, line)], doir.core.components.semantics.Comptime.init, result.register)) ? Lowered.done : refusedLowering(evaluation);
}

// Emits the emitted function's `return` at `line`: `compiler_impl.emit_return` for a value, the epilogue alone for none (WF-Term).
private Lowered emitReturn(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ref const Binding value, bool hasValue, size_t depth) {
	immutable routine = lowering.emitting;
	immutable nothing = !hasValue || (value.register == noRegister && value.value.kind == doir.core.components.semantics.ComptimeKind.none);
	if (!nothing && value.register == noRegister && !lowering.comptime) return failed(evaluation, line, "C-Term: an emitted function returns a runtime value, and this is a constant (WF-ToRuntime)", "convert it with `std.comptime_to_runtime` first");
	immutable hook = hookNamed(lowering, evaluation, nothing ? "epilogue" : "emit_return");
	if (hook == ecrs.registry.invalidEntity) return failed(evaluation, line, "T-Sig: the host target has no `compiler_impl.emit_return` or `epilogue`, so a function that survives inlining cannot return", "give the machine its calling-convention hooks");
	if (nothing) {
		immutable Binding[1] frame = [Binding([routine, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([routine], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister)];
		return inlineBody(lowering, evaluation, line, hook, frame[], depth);
	}
	immutable Binding[2] returned = [value, Binding([routine, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([routine], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister)];
	return inlineBody(lowering, evaluation, line, hook, returned[], depth);
}

// Emits each queued function specialization once, as bodies queue more: entry label, prologue, parameters, body, and a teardown if it runs off its end.
private Lowered emitFunctions(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	auto store = evaluation.store;
	static immutable string[2] placing = ["std", "place_label"];
	immutable place = findPath(evaluation, lowering.host, placing[]);
	immutable prologue = hookNamed(lowering, evaluation, "prologue"), epilogue = hookNamed(lowering, evaluation, "epilogue");
	for (size_t i = 0; i < fp.dynarray.size(lowering.functions); ++i) {
		immutable routine = lowering.functions[i].routine;
		immutable labelNumber = lowering.functions[i].labelNumber;
		if (place == ecrs.registry.invalidEntity || prologue == ecrs.registry.invalidEntity || epilogue == ecrs.registry.invalidEntity) return failed(evaluation, routine, "T-Sig: the host target has no `std.place_label`, `compiler_impl.prologue` or `epilogue`, so this function cannot be emitted", "give the machine its calling-convention hooks, or mark the function always_inline");
		immutable bindingsMark = fp.dynarray.size(lowering.bindings);
		lowering.emitting = routine;
		lowering.emittingIndex = i;
		scope(exit) {
			lowering.emitting = ecrs.registry.invalidEntity;
			lowering.emittingIndex = fp.pointer.notFound;
			cast(void) fp.dynarray.resize(lowering.bindings, bindingsMark); // shrinking allocates nothing
		}
		if (!fp.dynarray.pushBack(lowering.labels, Label([routine], labelNumber))) return refusedLowering(evaluation);
		immutable Binding[1] frame = [Binding([routine, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([routine], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister)];
		Lowered lowered = inlineBody(lowering, evaluation, routine, place, null, 0);
		if (lowered == Lowered.done) lowered = inlineBody(lowering, evaluation, routine, prologue, frame[], 0);
		if (lowered != Lowered.done) return lowered;
		lowered = bindSpecializationParameters(lowering, evaluation, i);
		if (lowered != Lowered.done) return lowered;
		Yield yield;
		++lowering.dynamicDepth;
		scope(exit) --lowering.dynamicDepth;
		lowered = lowerEntries(lowering, evaluation, fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(*store, routine).related), 1, false, yield);
		if (lowered == Lowered.done && !yield.emitted) lowered = inlineBody(lowering, evaluation, routine, epilogue, frame[], 0);
		if (lowered != Lowered.done) return lowered;
		++lowering.emittedFunctions;
	}
	return recursion(lowering, evaluation);
}

// Binds specialization `index`'s comptime parameters to their values (`C-Specialize`) and copies its runtime parameters out of their argument registers (`C-RuntimeParam`).
private Lowered bindSpecializationParameters(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, size_t index) {
	immutable routine = lowering.functions[index].routine;
	foreach (ref entry; fp.dynarray.slice(lowering.functions[index].key))
		if (!fp.dynarray.pushBack(lowering.bindings, Binding([entry.parameter, entry.value.entity], entry.value, noRegister))) return refusedLowering(evaluation);
	immutable runtimeCount = fp.dynarray.size(lowering.functions[index].runtimeParameters);
	if (runtimeCount == 0) return Lowered.done;
	static immutable string[2] copying = ["std", "copy"];
	immutable copy = findPath(evaluation, lowering.host, copying[]);
	if (copy == ecrs.registry.invalidEntity) return failed(evaluation, routine, "T-Sig: the host target has no `std.copy`, so an emitted function cannot keep its parameters", "give the machine a body for `std.copy`");
	RuntimeParameter[maxArguments] parameters;
	foreach (slot, ref parameter; fp.dynarray.slice(lowering.functions[index].runtimeParameters)) parameters[slot] = parameter;
	immutable first = firstArgumentRegister(lowering, evaluation);
	foreach (slot, parameter; parameters[0 .. runtimeCount]) {
		immutable Binding[2] moved = [Binding([parameter.type, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([parameter.type], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister), Binding([parameter.parameter, parameter.type], doir.core.components.semantics.Comptime.init, first + slot)];
		immutable copied = inlineBody(lowering, evaluation, parameter.parameter, copy, moved[], 1);
		if (copied != Lowered.done) return copied;
	}
	return Lowered.done;
}

// Pending at a call that reaches its own specialization again: its registers would be overwritten, and saving them is roadmap.md Phase 9's.
private Lowered recursion(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	auto calls = fp.dynarray.slice(lowering.calls);
	foreach (ref start; calls) {
		if (start.callerIndex == fp.pointer.notFound) continue;
		// Follows calls out of `start.calleeIndex`, at most one step per edge, looking for `start.callerIndex`.
		size_t[64] reached;
		size_t count = 1;
		reached[0] = start.calleeIndex;
		for (size_t at = 0; at < count; ++at)
			foreach (ref next; calls) {
				if (next.callerIndex != reached[at]) continue;
				if (next.calleeIndex == start.callerIndex) {
					doir.core.evaluation.pending(evaluation, start.site, "a function that calls itself needs its registers saved across the call, which roadmap.md Phase 9's allocator does");
					return Lowered.pending;
				}
				bool seen = false;
				foreach (earlier; reached[0 .. count]) seen |= earlier == next.calleeIndex;
				if (!seen && count < reached.length) reached[count++] = next.calleeIndex;
			}
	}
	return Lowered.done;
}

// The host's `compiler_impl` hook `name`; invalid if it has none with a body.
private ecrs.registry.EntityId hookNamed(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, string name) {
	const(char[])[2] path = ["compiler_impl", name];
	return findPath(evaluation, lowering.host, path[]);
}

// The function whose body `line` is in, through any blocks; invalid at a root.
private ecrs.registry.EntityId enclosingFunction(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line) {
	auto store = evaluation.store;
	ecrs.registry.EntityId at = line;
	foreach (climb; 0 .. 2 * doir.core.limits.maxNesting + 2) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (parent is null) return ecrs.registry.invalidEntity;
		at = parent.parent;
		if (doir.core.types.shapeOf(*store, typeWritten(evaluation, at)) == doir.core.types.Shape.function_) return at;
	}
	return ecrs.registry.invalidEntity;
}

private enum Bound : ubyte {
	done,
	mismatched,
	refused,
}

// Binds `definition`'s explicit parameters to `given` in order, then each deduced one to the type of the first argument it types, or else of `line`.
private Bound bindParameters(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId line, ecrs.registry.EntityId definition, const(Binding)[] given) {
	auto store = evaluation.store;
	auto declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, definition);
	if (declared is null) return given.length == 0 ? Bound.done : Bound.mismatched;
	immutable functionType = doir.core.types.through(*store, declared.type);
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, functionType);
	const returned = ecrs.context.findComponent!(doir.core.components.ast.FunctionReturn)(*store, functionType);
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
		// The return type it is, from the line's declared type (D-Return), unless an argument's type says first.
		ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
		if (returned !is null && returned.type == parameter) type = typeResolved(lowering, evaluation, line);
		foreach (typed; formal) {
			const written = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*store, typed);
			if (written is null || written.type != parameter) continue;
			type = typeOfBinding(lowering, evaluation, typed);
			break;
		}
		if (type != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(lowering.bindings, Binding([parameter, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime([type], 0, doir.core.components.semantics.ComptimeKind.entity), noRegister))) return Bound.refused;
	}
	return Bound.done;
}


// --- helpers -----------------------------------------------------------------

// The number a `register_for` names while compiling a comptime evaluation, given or bound to its argument; null outside one, or for anything else.
private std.typecons.Nullable!(doir.core.components.semantics.Comptime) constantGiven(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, const(doir.core.components.semantics.Comptime)[] given) {
	if (!lowering.comptime || given.length != 2) return typeof(return).init;
	doir.core.components.semantics.Comptime value = given[1];
	if (value.kind == doir.core.components.semantics.ComptimeKind.entity) {
		const bound = lookUp(lowering, evaluation, value.entity);
		if (bound.isNull || bound.get.register != noRegister) return typeof(return).init;
		value = bound.get.value;
	}
	immutable number = value.kind == doir.core.components.semantics.ComptimeKind.integer || value.kind == doir.core.components.semantics.ComptimeKind.float_;
	if (!number) return typeof(return).init;
	// An untyped number takes the type `register_for` is asked for, which the load's width needs.
	if (value.entity == ecrs.registry.invalidEntity && given[0].kind == doir.core.components.semantics.ComptimeKind.entity) value.entity = given[0].entity;
	if (value.entity == ecrs.registry.invalidEntity) return typeof(return).init;
	return typeof(return)(value);
}

// Loads `value` into a register of its own with the host's `comptime_to_runtime`, keyed to `call`, the `register_for` asking; its register.
private doir.core.host.HookResult load(ref Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, doir.core.components.semantics.Comptime value, ref doir.core.components.semantics.Comptime result) {
	static immutable string[2] converting = ["std", "comptime_to_runtime"];
	immutable convert = findPath(evaluation, lowering.host, converting[]);
	if (convert == ecrs.registry.invalidEntity) {
		doir.core.evaluation.pending(evaluation, call, "the host target has no `std.comptime_to_runtime` to load a constant with");
		return doir.core.host.HookResult.pending;
	}
	immutable Binding[1] given = [Binding([call, value.entity], value, noRegister)];
	final switch (inlineBody(lowering, evaluation, call, convert, given[], 1)) {
		case Lowered.done: break;
		case Lowered.failed: return doir.core.host.HookResult.failed;
		case Lowered.pending: return doir.core.host.HookResult.pending;
	}
	immutable register = registerOf(lowering, call);
	if (register != noRegister) return number(register, result);
	doir.core.evaluation.pending(evaluation, call, "the host's `std.comptime_to_runtime` gave the constant no register");
	return doir.core.host.HookResult.pending;
}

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
	if (!constant.isNull) {
		doir.core.components.semantics.Comptime resolved = constant.get;
		immutable isNumber = resolved.kind == doir.core.components.semantics.ComptimeKind.integer || resolved.kind == doir.core.components.semantics.ComptimeKind.float_;
		if (isNumber && resolved.entity != ecrs.registry.invalidEntity) resolved.entity = typeResolvedEntity(lowering, resolved.entity);
		return typeof(return)(Binding([argument, ecrs.registry.invalidEntity], resolved, noRegister));
	}
	// A `void` value is nothing, such as `std.nothing`, which a block hands back when it yields no value.
	if (typeResolved(lowering, evaluation, target) == doir.core.resolution.builtinNamed(evaluation, "void")) return typeof(return)(Binding([argument, ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime.init, noRegister));
	// A block is named as itself, wherever it is declared (B-Inline).
	if (!doir.core.evaluation.hasBody(*evaluation.store, target)) return typeof(return).init;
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
	if (found !is null && found.register != noRegister && found.type != ecrs.registry.invalidEntity) return typeResolvedEntity(lowering, found.type);
	if (found !is null && found.register == noRegister && (found.value.kind == doir.core.components.semantics.ComptimeKind.integer || found.value.kind == doir.core.components.semantics.ComptimeKind.float_)) return typeResolvedEntity(lowering, found.value.entity);
	return typeResolved(lowering, evaluation, entity);
}

// wrapper: Evaluation.typeHook callback resolving a formal type parameter through `lowering.bindings` (`C-Specialize`)
private ecrs.registry.EntityId boundType(void* context, ecrs.registry.EntityId type) {
	return typeResolvedEntity(*cast(const(Lowering)*) context, type);
}

// Resolves `type` through `lowering.bindings` when it names a comptime parameter or local bound to a type (`C-Specialize`).
private ecrs.registry.EntityId typeResolvedEntity(ref const Lowering lowering, ecrs.registry.EntityId type) {
	const found = bindingOf(lowering, type);
	if (found !is null && found.register == noRegister && found.value.kind == doir.core.components.semantics.ComptimeKind.entity && found.value.entity != ecrs.registry.invalidEntity) return found.value.entity;
	return type;
}

// Resolves `entity`'s declared type through aliases and `lowering.bindings` (`C-Specialize`).
private ecrs.registry.EntityId typeResolved(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, entity);
	if (declared is null) return ecrs.registry.invalidEntity;
	return typeResolvedEntity(lowering, doir.core.types.through(*evaluation.store, declared.type));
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
		immutable next = ++lowering.nextLabel;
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
	if (doir.core.evaluation.hasBody(*store, callee)) {
		if (!doir.core.evaluation.ensureBodyHydrated(evaluation, callee)) return ecrs.registry.invalidEntity;
		return callee;
	}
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
	immutable leaf = path.length == 1;
	foreach (entry; fp.dynarray.slice(entries.related)) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, entry);
		immutable hasEntries = leaf
			? doir.core.evaluation.hasBody(*store, entry)
			: ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entry);
		if (name is null || doir.core.strings.text(*evaluation.strings, name.value) != path[0] || !hasEntries) continue;
		if (leaf) {
			if (!doir.core.evaluation.ensureBodyHydrated(evaluation, entry)) return ecrs.registry.invalidEntity;
			return entry;
		}
		immutable found = findPath(evaluation, entry, path[1 .. $]);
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

// The register of the runtime value `entity` names, through an alias; `noRegister` if it names none.
private ulong registerFor(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity) {
	immutable direct = registerOf(lowering, entity);
	return direct != noRegister ? direct : registerOf(lowering, doir.core.types.through(*evaluation.store, entity));
}

// The host's first argument register, where a call's first argument goes; `noRegister` if it declares none.
private ulong firstArgumentRegister(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	foreach (ref class_; fp.dynarray.slice(lowering.classes))
		if (class_.kind == ClassKind.argument && within(*evaluation.store, class_.site, lowering.host)) return class_.first;
	return noRegister;
}

// How many argument registers the host's first argument class has.
private ulong argumentRegisters(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	foreach (ref class_; fp.dynarray.slice(lowering.classes))
		if (class_.kind == ClassKind.argument && within(*evaluation.store, class_.site, lowering.host) && class_.last >= class_.first) return class_.last - class_.first + 1;
	return 0;
}

// The next register no value holds, from the host's classes but its argument registers, in declared order; `noRegister` past them.
private ulong nextRegister(ref const Lowering lowering, ref doir.core.evaluation.Evaluation evaluation) {
	ulong skip = lowering.registers;
	foreach (ref class_; fp.dynarray.slice(lowering.classes)) {
		if (class_.kind == ClassKind.argument || !within(*evaluation.store, class_.site, lowering.host) || class_.last < class_.first) continue;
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
	assert(fp.dynarray.pushBack(lowering.classes, Class([call], 1, 20, ClassKind.callerSaved)), "the host declares t0 to t19");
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

@system unittest { // a pass list naming a pass lowering does not provide fails at its edge; a program with no runtime line needs no inlining (L-Lower)
	static import ecrs.context;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);
	Lowering lowering;
	scope(exit) free(lowering);
	immutable program = ecrs.context.addEntity(store), host = ecrs.context.addEntity(store), edge = ecrs.context.addEntity(store);
	assert(lower(lowering, evaluation, program, host, ecrs.registry.invalidEntity, "sequential(inline_functions, unroll_loops)", edge) == Lowered.failed, "an unknown pass fails");
	assert(evaluation.diagnostics[0].subject == edge, "at the edge");
	assert(fp.string.contains(fp.string.slice(evaluation.diagnostics[0].hint), "lower_functions"), "and the hint names the passes there are");
	assert(lower(lowering, evaluation, program, host, ecrs.registry.invalidEntity, "lower_functions", edge) == Lowered.done, "a program with no runtime line needs no inlining");
}
