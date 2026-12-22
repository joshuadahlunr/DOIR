/// The core profile's limits (`P-Core`): its tower is fixed, the builtin block, the machine it runs on, `std` and the program, so a call that builds a tower is ill-formed, as is one of the output builtins only a DOIR-source backend or format needs, and a paste or import of `standard.doir`, since `std` is built in.
/// `std.targets.compile_for` is accepted only with the host target, which makes it do nothing.
/// Each is reported at the call, with a hint naming the full compiler (`P-Full`).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// assert(allowed(evaluation, ecrs.context.addEntity(store)));
/// ---
module doir.core.profile;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.evaluation;
static import doir.core.folding;
static import doir.core.locations;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import fp.dynarray;
static import fp.pointer;
static import fp.string;

version(unittest) static import fp.testing;

@nogc nothrow:

/// How to fix a call the core profile rejects.
enum fullCompilerHint = "run this program with the full compiler, `doir`, which builds towers of levels, compiles for several targets and writes output files (P-Full)";

/// Which profile an evaluation runs under (`P-Core`, `P-Full`).
enum Profile : ubyte {
	core, /// DOIRcore's: a fixed tower, `std` built in, and no output; `allowed` rejects the rest.
	full, /// DOIR's: every call is allowed, and the output builtins fold through `doir.core.evaluation.Evaluation.builtinHook`.
}

/// The builtins that build a tower, below `compiler`.
static immutable string[7] towerBuiltins = ["levels.make", "levels.lower_to", "levels.check", "levels.bind_pass", "levels.set_host", "levels.bundle", "jit_backend"];

/// The output builtins and the namespaces of them, below `compiler` (`O-Section`, `O-Bits`, `O-Fixup`, `O-Artifact`, `O-Format`, `O-Build`).
static immutable string[14] outputBuiltins = ["emit_artifact", "emit", "emit_bytes", "emit_bits", "reserve", "position", "patch", "relocate", "sections.", "relocations.", "symbols.", "artifacts.", "build.", "assembler.bit_order"];

/// The path of `entity` below the builtin block's `compiler` namespace, such as `sections.make`, written into `buffer`.
/// Returns an empty slice if it is not there, or if the path does not fit `buffer`.
///
/// Params:
///   evaluation = The evaluation state.
///   entity = The target entity id.
///   buffer = Where the path is written.
///
/// Returns: The path, a slice of `buffer`, or empty.
/// Examples:
/// ---
/// static import ecrs.context;
/// static import doir.core.evaluation;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// char[128] buffer;
/// assert(builtinPath(evaluation, ecrs.context.addEntity(store), buffer).length == 0);
/// ---
const(char)[] builtinPath(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, ref char[128] buffer) {
	auto store = evaluation.store;
	auto levels = fp.dynarray.slice(evaluation.levels);
	if (levels.length == 0 || evaluation.strings is null) return null;
	ecrs.registry.EntityId[8] chain;
	size_t depth = 0;
	for (ecrs.registry.EntityId at = entity; depth < chain.length;) {
		auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (name is null || parent is null) return null;
		if (doir.core.strings.text(*evaluation.strings, name.value) == "compiler" && parent.parent == levels[$ - 1]) break;
		chain[depth++] = at;
		at = parent.parent;
	}
	if (depth == 0 || depth == chain.length) return null;
	size_t length = 0;
	foreach_reverse (i, at; chain[0 .. depth]) {
		const spelled = doir.core.strings.text(*evaluation.strings, ecrs.context.getComponent!(doir.core.components.ast.Name)(*store, at).value);
		if (length + spelled.length + 1 > buffer.length) return null;
		foreach (k, character; spelled) buffer[length + k] = character;
		length += spelled.length;
		if (i != 0) buffer[length++] = '.';
	}
	return buffer[0 .. length];
}

// Reports `call` as one the core profile rejects: `subject` names it, `reason` says why.
private void reject(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] subject, const(char)[] reason) {
	fp.string.String message;
	scope(exit) fp.string.free(message);
	if (!fp.string.concatenate(message, "P-Core: ") || !fp.string.concatenate(message, subject) || !fp.string.concatenate(message, reason)) {
		evaluation.refused = true;
		return;
	}
	cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, fp.string.slice(message), fullCompilerHint); // a refusal sets `refused`
}

/// Whether `path` names `standard.doir`, whatever directory it is in, which the core profile has built in (`P-Core`).
///
/// Params:
///   path = The file path.
///
/// Returns: True on success, or false on failure or allocation refusal.
/// Examples:
/// ---
/// assert(namesStandard("../standard.doir"));
/// assert(!namesStandard("nonstandard.doir"));
/// ---
bool namesStandard(const(char)[] path) {
	enum name = "standard.doir";
	return path.length >= name.length && path[$ - name.length .. $] == name && (path.length == name.length || path[$ - name.length - 1] == '/' || path[$ - name.length - 1] == '\\');
}

// Whether `callee` is std's `name` directly below `space` below std, or directly below std for an empty `space`.
private bool isStd(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId callee, const(char)[] space, const(char)[] name) {
	auto store = evaluation.store;
	auto spelled = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, callee);
	auto parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, callee);
	if (spelled is null || parent is null || doir.core.strings.text(*evaluation.strings, spelled.value) != name) return false;
	ecrs.registry.EntityId at = parent.parent;
	if (space.length) {
		auto inside = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
		const above = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
		if (inside is null || above is null || doir.core.strings.text(*evaluation.strings, inside.value) != space) return false;
		at = above.parent;
	}
	auto top = ecrs.context.findComponent!(doir.core.components.ast.Name)(*store, at);
	if (top is null || doir.core.strings.text(*evaluation.strings, top.value) != "std") return false;
	auto root = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*store, at);
	return root !is null && doir.core.evaluation.levelOf(evaluation, root.parent) != fp.pointer.notFound;
}

private ecrs.registry.EntityId enclosingRoot(ref const ecrs.context.Context store, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. doir.core.locations.maxClimb) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(store, at);
		if (parent is null) break;
		at = parent.parent;
	}
	return at;
}

/// Whether the call `declaration` holds, its callee resolved, is one the core profile allows (`P-Core`); a call it rejects is reported at the declaration.
/// A declaration that calls nothing is allowed, and so is every call under the full profile (`P-Full`).
/// Returns false for a rejected call, and on a refused allocation while reporting it, which sets `evaluation.refused`.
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
/// assert(allowed(evaluation, ecrs.context.addEntity(store)));
/// ---
bool allowed(ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId declaration) {
	auto store = evaluation.store;
	auto call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, declaration);
	if (call is null || evaluation.strings is null || evaluation.profile == Profile.full) return true;
	immutable level = doir.core.evaluation.levelOf(evaluation, enclosingRoot(*store, declaration));
	if (level != 0 && level != fp.pointer.notFound) return true;
	immutable callee = doir.core.types.through(*store, call.callee);
	char[128] buffer;
	const path = builtinPath(evaluation, callee, buffer);
	foreach (name; towerBuiltins)
		if (path == name) {
			reject(evaluation, declaration, "`compiler.levels` calls build a tower of levels", ", and the core profile's tower is fixed: the builtin block, the machine it runs on, std and the program");
			return false;
		}
	foreach (name; outputBuiltins)
		if (path.length && (name[$ - 1] == '.' ? fp.string.startsWith(path, name) : path == name)) {
			reject(evaluation, declaration, "this output builtin writes sections and files", ", which only a DOIR-source backend or format does, and the core profile builds none");
			return false;
		}
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, declaration);
	auto arguments = inputs is null ? null : fp.dynarray.slice(inputs.related);
	// A paste or import of standard.doir, which the core has built in.
	if ((path == "paste_file" || isStd(evaluation, callee, "", "import")) && arguments.length == 1) {
		auto value = doir.core.folding.valueOf(evaluation, arguments[0]);
		if (!value.isNull && value.get.kind == doir.core.components.semantics.ComptimeKind.bytes && namesStandard(doir.core.strings.text(*evaluation.strings, doir.core.strings.StringId(cast(uint) value.get.bits)))) {
			reject(evaluation, declaration, "this brings in standard.doir", ", and std is built into the core profile, every one of its names there without it");
			return false;
		}
	}
	if (isStd(evaluation, callee, "targets", "compile_for") && arguments.length == 2) {
		const target = doir.core.folding.valueOf(evaluation, arguments[1]);
		auto levels = fp.dynarray.slice(evaluation.levels);
		// The host target is the machine's level, the one above the builtin block.
		immutable host = levels.length >= 2 ? levels[$ - 2] : ecrs.registry.invalidEntity;
		if (target.isNull || target.get.entity != host) {
			reject(evaluation, declaration, "std.targets.compile_for names a target other than the host", ", the core profile's only one");
			return false;
		}
	}
	return true;
}



@system unittest { // the calls the core profile rejects are reported at the call with the full-compiler hint; an ordinary call, and compile_for with the host, are allowed
	static import doir.core.parse;
	static import doir.core.positions;
	static import doir.core.semantics;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	doir.core.strings.Strings strings;
	scope(exit) doir.core.strings.free(strings);
	doir.core.positions.Positions positions;
	scope(exit) doir.core.positions.free(positions);
	auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
	scope(exit) doir.core.evaluation.free(evaluation);
	immutable program = doir.core.parse.parse(store, strings, positions, "space : namespace = {}\npath : std.text = \"lib/standard.doir\"\nother : std.text = \"standard.doir.bak\"\nhost : compiler.level = machine_level\n"
		~ "_ : compiler.level = compiler.levels.make(space)\n_ : compiler.level = compiler.sections.make(space)\n_ : compiler.level = std.import(path)\n_ : compiler.level = std.import(other)\n_ : compiler.level = std.targets.compile_for(space, space)\n_ : compiler.level = compiler.levels.this_file()\n").get.root;
	immutable std = doir.core.parse.parse(store, strings, positions, "std : namespace = {\n\ttext : type = {}\n\timport : (p: text) -> compiler.level\n\ttargets : namespace = {\n\t\tcompile_for : (e: compiler.level, t: compiler.level) -> compiler.level\n\t}\n}\n").get.root;
	immutable machine = doir.core.parse.parse(store, strings, positions, "machine : namespace = {}\n").get.root;
	immutable builtin = doir.core.parse.parse(store, strings, positions, "type : type = {}\nnamespace : type = {}\nmachine_level : type = {}\ncompiler : namespace = {\n\tlevel : type = {}\n\tlevels : namespace = {\n\t\tmake : (n: level) -> level\n\t\tthis_file : () -> level\n\t}\n\tsections : namespace = {\n\t\tmake : (n: level) -> level\n\t}\n}\n").get.root;
	immutable ecrs.registry.EntityId[4] roots = [program, std, machine, builtin];
	foreach (root; roots) assert(doir.core.evaluation.addLevel(evaluation, root), "add level");
	auto entries = fp.dynarray.slice(ecrs.context.getComponent!(doir.core.components.ast.Block)(store, program).related);
	foreach (entry; entries) cast(void) doir.core.semantics.evaluate(evaluation, entry, null); // the rejected ones are reported
	size_t reported = 0;
	foreach (ref item; fp.dynarray.slice(evaluation.diagnostics)) {
		if (!fp.string.startsWith(fp.string.slice(item.message), "P-Core: ")) continue;
		++reported;
		assert(fp.string.slice(item.hint) == fullCompilerHint, "rejection carries full-compiler hint");
		assert(item.subject == entries[4] || item.subject == entries[5] || item.subject == entries[6] || item.subject == entries[8], "each rejection is at the call");
	}
	assert(reported == 4, "make, an output builtin, an import of standard.doir and compile_for with another target");
	evaluation.profile = Profile.full;
	foreach (entry; entries) assert(allowed(evaluation, entry), "the full profile allows every call (P-Full)");
	char[128] buffer;
	auto call = ecrs.context.getComponent!(doir.core.components.ast.Call)(store, entries[5]);
	assert(builtinPath(evaluation, doir.core.types.through(store, call.callee), buffer) == "sections.make", "a builtin's path is below compiler");
	assert(builtinPath(evaluation, entries[0], buffer).length == 0, "a program declaration has no builtin path");
	assert(namesStandard("standard.doir"), "plain standard.doir matches");
	assert(namesStandard("a\\standard.doir"), "backslash path standard.doir matches");
	assert(!namesStandard("standard.doir.bak"), "non-standard suffix does not match");
}
