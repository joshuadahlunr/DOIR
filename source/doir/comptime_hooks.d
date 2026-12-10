/// Mizu extension instruction dispatching `HostServices` hooks during in-process comptime execution (`roadmap.md` Phase 7d, `H-Hook`).
/// Registered only in `doir.comptime`'s `mizu.lookup.Lookup!(doir.comptime_hooks)` table so runtime `.mizu` binaries keep `mizu.lookup.defaultLookup.tableHash` untouched.
///
/// Examples:
/// ---
/// static import mizu.lookup;
/// alias Table = mizu.lookup.Lookup!(doir.comptime_hooks);
/// static assert(Table.entryCount == Table.builtinCount + 1);
/// assert(Table.lookupPointer(Table.lookupId(&hostCall)) is &hostCall);
/// ---
module doir.comptime_hooks;

static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.types;
static import doir.lowering;
static import ecrs.registry;
static import mizu.opcode;

@nogc nothrow:

/// Active Mizu comptime run state read by `hostCall` on the running thread (`H-Hook`).
struct RunContext {
	doir.core.evaluation.Evaluation* evaluation; /// Build evaluation hosting the comptime run, borrowed.
	ecrs.registry.EntityId rootCall = ecrs.registry.invalidEntity; /// Top-level comptime call site (`C-Order`, `M-Lexical`).
	const(doir.lowering.HostCallSite)[] sites; /// Emitted `HostServices` call sites indexed by opcode immediate, borrowed.
	bool hookFailed; /// True if a `HostServices` hook returned `HookResult.failed` (with its diagnostic already reported).
	bool hookPending; /// True if a `HostServices` hook returned `HookResult.pending`.
}

private RunContext* activeRun; // thread-local context for the comptime Mizu run currently executing on this thread

/// Installs `context` as the calling thread's active `HostServices` run context, returning the previous context for `popContext`.
///
/// Params:
///   context = The new active run context, which must outlive the Mizu run.
///
/// Returns: The previously installed context, or null.
/// Examples:
/// ---
/// RunContext context;
/// auto previous = pushContext(&context);
/// popContext(previous);
/// assert(previous is null);
/// ---
RunContext* pushContext(RunContext* context) {
	RunContext* previous;
	previous = activeRun;
	activeRun = context;
	return previous;
}

/// Restores `previous` as the calling thread's active `HostServices` run context.
///
/// Params:
///   previous = The context returned by `pushContext`.
/// Examples:
/// ---
/// RunContext context;
/// auto previous = pushContext(&context);
/// popContext(previous);
/// ---
void popContext(RunContext* previous) {
	activeRun = previous;
}

// Resolves an unresolved formal type parameter to the call site's substituted result type during `numbers.widen`/`truncate`/`float_convert`.
private struct ResultTypeContext {
	doir.core.evaluation.Evaluation* evaluation;
	ecrs.registry.EntityId resultType;
}

private ecrs.registry.EntityId resolveSiteResultType(void* raw, ecrs.registry.EntityId type) {
	auto context = cast(ResultTypeContext*) raw;
	if (type != context.resultType && doir.core.types.shapeOf(*context.evaluation.store, type) == doir.core.types.Shape.none)
		return context.resultType;
	return type;
}

// Invokes `site`'s `HostServices` hook using `registers` for dynamic operands; returns false when execution should stop.
private bool dispatchSite(ref RunContext run, ref const doir.lowering.HostCallSite site, mizu.opcode.Register outReg, ulong* registers) @trusted {
	doir.core.components.semantics.Comptime[doir.lowering.maxHostArguments] arguments;
	foreach (i; 0 .. site.argumentCount) {
		const argument = &site.arguments[i];
		if (argument.register == doir.lowering.noRegister) {
			arguments[i] = argument.value;
			continue;
		}
		immutable bits = registers[cast(size_t) argument.register];
		if (argument.kind == doir.core.components.semantics.ComptimeKind.entity)
			arguments[i] = doir.core.components.semantics.Comptime([cast(ecrs.registry.EntityId) bits], 0, doir.core.components.semantics.ComptimeKind.entity);
		else
			arguments[i] = doir.core.components.semantics.Comptime([argument.type], bits & argument.mask, argument.kind);
	}

	auto evaluation = run.evaluation;
	immutable savedTypeHook = evaluation.typeHook;
	void* savedTypeContext;
	savedTypeContext = evaluation.typeContext;
	auto typeContext = ResultTypeContext(evaluation, site.resultType);
	if (site.resultType != ecrs.registry.invalidEntity) {
		evaluation.typeHook = &resolveSiteResultType;
		evaluation.typeContext = &typeContext;
	}
	scope(exit) {
		evaluation.typeHook = savedTypeHook;
		evaluation.typeContext = savedTypeContext;
	}

	doir.core.components.semantics.Comptime result;
	final switch (site.hook(evaluation, run.rootCall, site.call, site.prototype, arguments.ptr, site.argumentCount, &result)) {
		case doir.core.host.HookResult.done:
			if (site.hasResult)
				registers[outReg] = site.entityResult ? cast(ulong) result.entity : result.bits;
			return true;
		case doir.core.host.HookResult.failed:
			run.hookFailed = true;
			return false;
		case doir.core.host.HookResult.pending:
			run.hookPending = true;
			return false;
	}
}

/// Mizu comptime instruction invoking `HostServices` hook site `immediate`, writing any result into register `out_` (`H-Hook`).
///
/// Params:
///   programCounter = Current opcode (`out_` is destination register, 32-bit immediate is site index).
///   registers = Mizu register file.
///   environment = Mizu execution environment.
///   stackPointer = Current top of Mizu stack.
///
/// Returns: Whatever the remaining program returns, or null if the hook stopped execution.
/// Examples:
/// ---
/// static import mizu.opcode;
/// static immutable mizu.opcode.Opcode[1] program = [mizu.opcode.Opcode(&hostCall)];
/// mizu.opcode.RegistersAndStack environment;
/// mizu.opcode.setupEnvironment(environment, program[]);
/// environment.errorHandler = (ref mizu.opcode.RegistersAndStack, mizu.opcode.Trap) @nogc nothrow {};
/// assert(mizu.opcode.startFromEnvironment(program[], environment) is null);
/// assert(environment.trap.code == mizu.opcode.TrapCode.invalidHandle);
/// ---
extern(C) void* hostCall(mizu.opcode.Opcode* programCounter, ulong* registers, mizu.opcode.RegistersAndStack* environment, ubyte* stackPointer) @trusted {
	assert(mizu.opcode.registersValid!("out_")(*programCounter), "register index out of range");
	auto run = activeRun;
	if (run is null) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "HostServices call outside a comptime run.");
		return null;
	}
	immutable index = mizu.opcode.immediate(*programCounter);
	if (index >= run.sites.length) {
		mizu.opcode.recordTrap(environment, programCounter, mizu.opcode.TrapCode.invalidHandle, "HostServices call site out of range.");
		return null;
	}
	if (!dispatchSite(*run, run.sites[index], programCounter.out_, registers)) return null;
	mixin(mizu.opcode.nextInstruction);
}

@system unittest { // hostCall dispatches a HostServices hook with register operands and stops cleanly on failure
	static import ecrs.context;
	static import mizu.instructions.core;
	static import mizu.lookup;

	static extern(C) doir.core.host.HookResult addOne(void*, ecrs.registry.EntityId, ecrs.registry.EntityId, ecrs.registry.EntityId, const(doir.core.components.semantics.Comptime)* arguments, size_t count, doir.core.components.semantics.Comptime* result) @nogc nothrow {
		if (count != 1) return doir.core.host.HookResult.pending;
		if (arguments[0].bits == 0) return doir.core.host.HookResult.failed;
		*result = doir.core.components.semantics.Comptime([arguments[0].entity], arguments[0].bits + 1, doir.core.components.semantics.ComptimeKind.integer);
		return doir.core.host.HookResult.done;
	}

	alias Table = mizu.lookup.Lookup!(doir.comptime_hooks);
	static assert(Table.lookupId(&hostCall) == Table.builtinCount, "hostCall sits right after Mizu builtins");

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto evaluation = doir.core.evaluation.Evaluation(&store);
	scope(exit) doir.core.evaluation.free(evaluation);

	doir.lowering.HostCallSite site;
	site.hook = &addOne;
	site.argumentCount = 1;
	site.arguments[0] = doir.lowering.HostArgument([ecrs.registry.invalidEntity], doir.core.components.semantics.Comptime.init, mizu.opcode.Registers.t(0), ulong.max, doir.core.components.semantics.ComptimeKind.integer);
	site.hasResult = true;

	mizu.opcode.Opcode[3] program = [
		mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.loadImmediate, mizu.opcode.Registers.t(0)), 41),
		mizu.opcode.setImmediate(mizu.opcode.Opcode(&hostCall, mizu.opcode.Registers.t(1)), 0),
		mizu.opcode.Opcode(&mizu.instructions.core.halt),
	];
	doir.lowering.HostCallSite[1] sites = [site];
	RunContext context = RunContext(&evaluation, ecrs.registry.invalidEntity, sites[]);
	RunContext* saved;
	saved = pushContext(&context);
	scope(exit) popContext(saved);

	mizu.opcode.RegistersAndStack environment;
	mizu.opcode.setupEnvironment(environment, program[]);
	assert(mizu.opcode.startFromEnvironment(program[], environment) is null, "program halts cleanly");
	assert(!context.hookFailed, "hook succeeded");
	assert(!context.hookPending, "hook did not stay pending");
	assert(environment.memory[mizu.opcode.Registers.t(1)] == 42, "hook wrote incremented register value");

	// When the hook returns failed, execution stops with hookFailed set and no VM trap.
	program[0] = mizu.opcode.setImmediate(mizu.opcode.Opcode(&mizu.instructions.core.loadImmediate, mizu.opcode.Registers.t(0)), 0);
	mizu.opcode.setupEnvironment(environment, program[]);
	assert(mizu.opcode.startFromEnvironment(program[], environment) is null, "failed hook stops execution");
	assert(context.hookFailed, "hook failure recorded");
	assert(environment.trap.code == mizu.opcode.TrapCode.none, "no VM trap overwrote hook failure");
}
