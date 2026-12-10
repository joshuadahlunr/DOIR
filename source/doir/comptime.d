/// Mizu as the comptime host (`roadmap.md` Phase 7d, `C-Interpret`): a comptime call whose body DOIRcore cannot fold is compiled by the lowering walker into scratch Mizu code, run in-process, and its value read back from its register.
/// Each run is on a timer (`IL-Steps`): `Host.timeout` seconds, or a time guessed from the size of the build's source (`guessTimeout`), after which Mizu's `label` traps (`mizu.opcode.pastDeadline`).
/// The scratch code is cut out of the host's sections afterwards (`doir.emission.rewind`), so the program's own code never holds it.
/// A call the walker cannot compile yet stays pending, its diagnostics dropped, so the host never rejects what a fuller one would run.
///
/// Examples:
/// ---
/// assert(guessTimeout(0) == 5.0);
/// assert(guessTimeout(64 * 1024 - 1) == 5.0);
/// assert(guessTimeout(64 * 1024) == 6.0);
/// ---
module doir.comptime;

static import bc.thread;
static import diagnose;
static import doir.comptime_hooks;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.host;
static import doir.core.positions;
static import doir.core.profile;
static import doir.core.resolution;
static import doir.core.strings;
static import doir.core.types;
static import doir.emission;
static import doir.lowering;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import mizu.lookup;
static import mizu.opcode;
static import mizu.portable_format;
static import mizu.serialize;
static import std.typecons;

@nogc nothrow:

/// The comptime host's settings and counts for one build.
struct Host {
	double timeout = 0; /// Seconds one evaluation may run, or 0 to guess them from `programBytes` (`guessTimeout`).
	size_t programBytes; /// The size of the program's source, which the guess grows with.
	size_t nesting; /// How many evaluations are being compiled inside one another now.
	size_t runs; /// How many evaluations ran on Mizu.
}

/// How deep evaluations may be compiled inside one another, a comptime call in a body being compiled for another, before the inner one stays pending.
enum size_t maxNesting = 8;

/// Mizu instruction lookup table for in-process comptime runs, extending Mizu builtins with `doir.comptime_hooks.hostCall` (`H-Hook`).
alias ComptimeLookup = mizu.lookup.Lookup!(doir.comptime_hooks);

/// Instruction ID of `doir.comptime_hooks.hostCall` inside `ComptimeLookup`.
enum ulong hostCallId = ComptimeLookup.lookupId(&doir.comptime_hooks.hostCall);

/// How to give a run that does finish more time.
enum timeoutHint = "if it does finish, give it longer with `--comptime-timeout <seconds>`; unless given, the limit is guessed from the size of the program";

/// The seconds one comptime evaluation may run in a program of `programBytes` bytes: five, and one more per whole 64 KiB, so a larger program may do more work at comptime.
/// Five seconds leaves room above `IL-Steps`' minimum of 2^24 steps, about 1.5 seconds of a loop on Mizu on a desktop of 2026.
/// The files every build has are left out, being the same for every program.
///
/// Params:
///   programBytes = The size of the program's source.
///
/// Returns: The time limit in seconds.
/// Examples:
/// ---
/// assert(guessTimeout(128 * 1024) == 7.0);
/// ---
double guessTimeout(size_t programBytes) {
	return 5.0 + cast(double) (programBytes / (64 * 1024));
}

/// Runs the call `call` holds of `routine` on `values` on Mizu, the `Evaluation.comptimeHook`'s work: compiles it into the host's code with `scratch`, cuts that code back out, runs it under the time limit, and reads its value.
/// A run that traps is an error at `call`: past its time `IL-Steps`, out of stack `IL-Memory`, undefined behavior `UB`.
///
/// Params:
///   host = The build's comptime host.
///   evaluation = The build's evaluation.
///   emission = The build's emission, whose host sections the compiled code goes into and is cut from.
///   scratch = A fresh lowering in comptime mode, holding the host target's register classes.
///   backend = The host target backend's root.
///   standard = The root of `std`'s level, or `invalidEntity`.
///   call = The declaration holding the call.
///   routine = The function it calls, which has a body.
///   values = Its arguments' values.
///   result = Where its value goes.
///
/// Returns: How it went; pending, with the reason, for what the host cannot run yet.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import doir.emission;
/// static import doir.lowering;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// doir.emission.Emission emission;
/// scope(exit) doir.emission.free(emission);
/// doir.lowering.Lowering scratch;
/// scope(exit) doir.lowering.free(scratch);
/// scratch.comptime = true;
/// Host host;
/// immutable call = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(evaluate(host, evaluation, emission, scratch, call, call, call, call, null, result) == doir.core.host.HookResult.pending, "a call with no number type hands nothing back");
/// ---
doir.core.host.HookResult evaluate(ref Host host, ref doir.core.evaluation.Evaluation evaluation, ref doir.emission.Emission emission, ref doir.lowering.Lowering scratch, ecrs.registry.EntityId backend, ecrs.registry.EntityId standard, ecrs.registry.EntityId call, ecrs.registry.EntityId routine, const(doir.core.components.semantics.Comptime)[] values, ref doir.core.components.semantics.Comptime result) {
	immutable returnKind = returnKindOf(evaluation, call);
	if (returnKind.type == ecrs.registry.invalidEntity) return pending(evaluation, call, "the comptime host hands back only a number of at most 64 bits or an entity/type, and this call's type is not one");
	if (host.nesting >= maxNesting) return pending(evaluation, call, "comptime calls are compiled inside one another deeper than the comptime host goes");
	immutable code = sectionNamed(evaluation, emission, backend, "code"), stack = sectionNamed(evaluation, emission, backend, "stack");
	if (code == fp.pointer.notFound || stack == fp.pointer.notFound) return pending(evaluation, call, "the host target has no Mizu `object.code` and `object.stack` sections to compile a comptime call into");

	doir.emission.Mark mark;
	if (!doir.emission.take(emission, mark)) return refused(evaluation);
	immutable codeStart = mark.ends[code].bytes;
	immutable reported = fp.dynarray.size(evaluation.diagnostics);
	doir.lowering.Binding value;
	scratch.hostCallOpcode = hostCallId;
	++host.nesting;
	immutable compiled = doir.lowering.compileCall(scratch, evaluation, call, routine, values, backend, standard, value);
	--host.nesting;
	if (compiled != doir.lowering.Lowered.done) {
		doir.emission.rewind(emission, mark);
		if (evaluation.refused) return doir.core.host.HookResult.failed;
		// What the walker cannot compile is not wrong; a fuller host would run it.
		dropDiagnostics(evaluation, reported);
		return pending(evaluation, call, "the comptime host cannot compile this call's body yet");
	}
	auto blob = binaryOf(emission.sections[code], codeStart, emission.sections[stack]);
	doir.emission.rewind(emission, mark);
	if (blob.isNull) return refused(evaluation);
	scope(exit) fp.dynarray.free(blob.get);
	auto loaded = mizu.portable_format.fromPortable!ComptimeLookup(fp.dynarray.slice(blob.get));
	if (loaded.isNull) return pending(evaluation, call, "Mizu could not load the code the comptime host compiled for this call");
	scope(exit) fp.dynarray.free(loaded.get.program);
	auto environment = &loaded.get.environment;
	auto program = fp.dynarray.slice(loaded.get.program);
	mizu.opcode.setupEnvironment(*environment, program);
	environment.errorHandler = &keepTrap;
	immutable seconds = host.timeout > 0 ? host.timeout : guessTimeout(host.programBytes);
	environment.deadline = bc.thread.monotonicNanoseconds() + cast(ulong) (seconds * 1e9);
	auto context = doir.comptime_hooks.RunContext(&evaluation, call, fp.dynarray.slice(scratch.hostCalls));
	doir.comptime_hooks.RunContext* previousContext;
	previousContext = doir.comptime_hooks.pushContext(&context);
	scope(exit) doir.comptime_hooks.popContext(previousContext);
	cast(void) mizu.opcode.startFromEnvironment(program, *environment);
	++host.runs;
	if (context.hookFailed) return doir.core.host.HookResult.failed;
	if (context.hookPending) return pending(evaluation, call, "a HostServices hook called during comptime execution is not implemented yet");
	if (environment.trap.code != mizu.opcode.TrapCode.none) return reportTrap(evaluation, call, environment.trap.code, seconds);
	if (returnKind.isEntity) {
		immutable entity = value.register == doir.lowering.noRegister ? value.value.entity : cast(ecrs.registry.EntityId) environment.memory[cast(size_t) value.register];
		result = doir.core.components.semantics.Comptime([entity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	result = value.register == doir.lowering.noRegister ? value.value : doir.core.components.semantics.Comptime([returnKind.type], environment.memory[cast(size_t) value.register], kindOf(evaluation, returnKind.type));
	result.entity = returnKind.type;
	result.bits &= maskOf(evaluation, returnKind.type);
	return doir.core.host.HookResult.done;
}


// --- helpers -----------------------------------------------------------------

private void keepTrap(ref mizu.opcode.RegistersAndStack, mizu.opcode.Trap) @nogc nothrow {}

// What a comptime call on Mizu may hand back: a 1..64-bit base type, or `type` / `std.meta.entity`.
private struct ReturnKind {
	ecrs.registry.EntityId type = ecrs.registry.invalidEntity;
	bool isEntity;
}

private ReturnKind returnKindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call) {
	const declared = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*evaluation.store, call);
	if (declared is null) return ReturnKind.init;
	immutable type = doir.core.types.through(*evaluation.store, declared.type);
	char[128] builtinBuffer;
	char[256] buffer;
	if (type == doir.core.resolution.builtinNamed(evaluation, "type")
		|| doir.core.profile.builtinPath(evaluation, type, builtinBuffer) == "entity"
		|| doir.core.folding.stdPath(evaluation, type, buffer) == "meta.entity")
		return ReturnKind(type, true);
	if (doir.core.types.shapeOf(*evaluation.store, type) != doir.core.types.Shape.base) return ReturnKind.init;
	const definition = ecrs.context.findComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type);
	if (definition is null || definition.size == 0 || definition.size > 64) return ReturnKind.init;
	return ReturnKind(type, false);
}

private doir.core.components.semantics.ComptimeKind kindOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	immutable float_ = (doir.core.types.flagsAt(evaluation, type, doir.core.positions.end) & doir.core.components.ast.Flags.Float) != 0;
	return float_ ? doir.core.components.semantics.ComptimeKind.float_ : doir.core.components.semantics.ComptimeKind.integer;
}

// The bits a value of `type` has, as a mask of its low bits.
private ulong maskOf(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId type) {
	immutable bits = ecrs.context.getComponent!(doir.core.components.ast.TypeDefinition)(*evaluation.store, type).size;
	return bits >= 64 ? ulong.max : (ulong(1) << bits) - 1;
}

// The index of the section Mizu's format names `object.<name>` in the backend, from the handle it was made as; `fp.pointer.notFound` if there is none.
private size_t sectionNamed(ref doir.core.evaluation.Evaluation evaluation, ref const doir.emission.Emission emission, ecrs.registry.EntityId backend, const(char)[] name) {
	immutable object = childNamed(evaluation, backend, "object");
	immutable declared = object == ecrs.registry.invalidEntity ? object : childNamed(evaluation, object, name);
	if (declared == ecrs.registry.invalidEntity) return fp.pointer.notFound;
	const handle = doir.core.folding.valueOf(evaluation, declared);
	if (handle.isNull || handle.get.bits >= fp.dynarray.size(emission.sections)) return fp.pointer.notFound;
	return cast(size_t) handle.get.bits;
}

private ecrs.registry.EntityId childNamed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId parent, const(char)[] name) {
	const block = ecrs.context.findComponent!(doir.core.components.ast.Block)(*evaluation.store, parent);
	if (block is null) return ecrs.registry.invalidEntity;
	foreach (entry; fp.dynarray.slice(block.related)) {
		const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(*evaluation.store, entry);
		if (named !is null && doir.core.strings.text(*evaluation.strings, named.value) == name) return entry;
	}
	return ecrs.registry.invalidEntity;
}

// Mizu's portable binary of `code` from `start` on and all of `stack`: header, opcodes, a zero opcode, then the stack's first bytes.
private std.typecons.Nullable!(fp.dynarray.DynamicArray!ubyte) binaryOf(ref const doir.emission.Section code, size_t start, ref const doir.emission.Section stack) {
	mizu.serialize.BinaryHeader header;
	header.tableHash = ComptimeLookup.tableHash;
	const opcodes = doir.emission.contents(code)[start .. $];
	const data = doir.emission.contents(stack);
	fp.dynarray.DynamicArray!ubyte blob;
	immutable total = header.sizeof + opcodes.length + mizu.serialize.SerializationOpcode.sizeof + data.length;
	if (fp.dynarray.resize(blob, total) is null) return typeof(return).init;
	auto bytes = fp.dynarray.slice(blob);
	fp.lifecycle.copy(bytes[0 .. header.sizeof], (cast(const(ubyte)*) &header)[0 .. header.sizeof]);
	fp.lifecycle.copy(bytes[header.sizeof .. header.sizeof + opcodes.length], opcodes);
	immutable terminator = header.sizeof + opcodes.length;
	bytes[terminator .. terminator + mizu.serialize.SerializationOpcode.sizeof] = 0;
	fp.lifecycle.copy(bytes[terminator + mizu.serialize.SerializationOpcode.sizeof .. $], data);
	return typeof(return)(blob);
}

// Drops the diagnostics reported since there were `count`.
private void dropDiagnostics(ref doir.core.evaluation.Evaluation evaluation, size_t count) {
	foreach (ref diagnostic; fp.dynarray.slice(evaluation.diagnostics)[count .. $]) doir.core.diagnostics.free(diagnostic);
	cast(void) fp.dynarray.resize(evaluation.diagnostics, count); // shrinking allocates nothing
}

// Reports why the run at `call` stopped; always `failed`.
private doir.core.host.HookResult reportTrap(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, mizu.opcode.TrapCode code, double seconds) {
	if (code == mizu.opcode.TrapCode.timedOut) {
		auto message = fp.string.joined("IL-Steps: this comptime evaluation ran past its time limit, ", seconds, " s, so it was stopped");
		if (message.isNull) return refused(evaluation);
		scope(exit) fp.string.free(message.get);
		cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, fp.string.slice(message.get), timeoutHint); // a refusal sets `refused`
		return doir.core.host.HookResult.failed;
	}
	const(char)[] message = "UB: this comptime evaluation did what is undefined at run time, which is an error at comptime";
	const(char)[] hint = "check the values this call is given";
	if (code == mizu.opcode.TrapCode.stackOverflow) {
		message = "IL-Memory: this comptime evaluation needs more stack than the comptime host has";
		hint = "use less stack at comptime, such as fewer or smaller `std.stack` cells";
	} else if (code == mizu.opcode.TrapCode.divisionByZero) message = "UB: this comptime evaluation divides by zero";
	else if (code == mizu.opcode.TrapCode.signedOverflow) message = "N-Overflow: this comptime evaluation's signed division overflows";
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, message, hint); // a refusal sets `refused`
	return doir.core.host.HookResult.failed;
}

private doir.core.host.HookResult pending(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, string reason) {
	doir.core.evaluation.pending(evaluation, call, reason);
	return doir.core.host.HookResult.pending;
}

private doir.core.host.HookResult refused(ref doir.core.evaluation.Evaluation evaluation) {
	evaluation.refused = true;
	return doir.core.host.HookResult.failed;
}
