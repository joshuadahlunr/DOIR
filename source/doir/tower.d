/// The tower of a build, read from its source before anything is evaluated (`L-Scan`, `L-Tower`, `L-Lower`, `T-Value`, `L-Sema`, `L-Bind`, `L-Mono`).
/// `readTower` finds every `compiler.levels.make`, `this_file`, `lower_to`, `check`, `bind_pass` and `set_host` call written at level scope, resolving their arguments by name alone across the files' roots, and `finishTower` adds the implicit edges, rejects cycles, ranks the levels and chooses the targets and the host.
/// Everything it finds wrong is reported to the evaluation, annotated, with a hint.
///
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import doir.core.parse;
/// static import doir.core.positions;
/// static import doir.core.strings;
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// scope(exit) doir.core.strings.free(strings);
/// doir.core.positions.Positions positions;
/// scope(exit) doir.core.positions.free(positions);
/// auto evaluation = doir.core.evaluation.Evaluation(&store, &strings, &positions);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// immutable builtin = doir.core.parse.parse(store, strings, positions, "compiler : namespace = {\n}\n").get.root;
/// immutable program = doir.core.parse.parse(store, strings, positions, "x : compiler.pointer_sized = 1\n").get.root;
/// Tower tower;
/// scope(exit) free(tower);
/// immutable ecrs.registry.EntityId[1] files = [program];
/// assert(readTower(tower, evaluation, builtin, files[]));
/// assert(finishTower(tower, evaluation));
/// assert(tower.levels[levelOfRoot(tower, program)].rank == 1);
/// ---
module doir.tower;

static import diagnose;
static import doir.core.components.ast;
static import doir.core.components.semantics;
static import doir.core.diagnostics;
static import doir.core.evaluation;
static import doir.core.host;
static import doir.core.limits;
static import doir.core.profile;
static import doir.core.strings;
static import doir.core.types;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.storage;
static import fp.dynarray;
static import fp.hashtable;
static import fp.pointer;
static import fp.string;

version(unittest) {
	static import doir.core.parse;
	static import doir.core.positions;
	static import fp.testing;
}

@nogc nothrow:


// --- types -------------------------------------------------------------------

/// What a level of the tower is (`L-Tower`).
enum LevelKind : ubyte {
	builtin, /// The builtin block, `compiler.levels.builtin` (ε).
	file, /// The root of a file the build names.
	namespace, /// A namespace `compiler.levels.make` made a level.
	defaultBackend, /// The backend the compiler adds when nothing lowers onto `builtin` (`T-Value`).
}

/// A level: its root block, the call that made it, if one did, and where it sits in the tower.
struct Level {
	mixin ecrs.relation.Relates!("root", "site");
	LevelKind kind; /// What it is.
	ushort rank; /// The longest path from it down to `builtin` (`L-Tower`), set by `finishTower`.
	bool explicitEdges; /// Whether a `lower_to` call leaves it, so it has no implicit edges (`L-Lower`).
	ulong below; /// The levels beneath it, a bit per index, set by `finishTower` (`Below`).
}

/// An edge of the tower: `from` lowers onto `to` (`L-Lower`).
struct Edge {
	mixin ecrs.relation.Relates!("site", "passes");
	size_t from; /// The index of the level that lowers.
	size_t to; /// The index of the level it lowers onto.
	bool explicit; /// Written as a `lower_to` call at `site`, its pass list the declaration `passes` names; implicit edges have neither.
}

/// A check a level is given (`L-Sema`), or a function `bind_pass` / `bind_query` names (`L-Bind`, `Q-Library`).
struct Named {
	mixin ecrs.relation.Relates!("site", "subject");
	doir.core.strings.StringId name; /// The check's, pass's, or query's name, the bytes of the string it folds to.
	size_t level; /// For a check, the index of the level it analyses; for a bound function, the index of the level it is declared in.
	bool imported; /// True when bound inside a frozen module loaded via `std.import`.
}

/// Whether a registered binding is a lowering/check pass (`bind_pass`) or memoized query (`bind_query`).
enum BindingKind : ubyte {
	pass, /// Bound via `compiler.levels.bind_pass`.
	query, /// Bound via `compiler.levels.bind_query`.
}

/// A pluggable frontend registered at level scope (`bind_frontend` / `bind_peg_frontend`, `I-Language`).
struct FrontendBinding {
	mixin ecrs.relation.Relates!("site", "lowerFn", "pegDecl");
	doir.core.strings.StringId name; /// Registered language name (such as `"doirp"`).
	doir.core.strings.StringId pegSource; /// PEG grammar source text for `bind_peg_frontend`, or `unnamed` for raw-byte `bind_frontend`.
	size_t level; /// Level index owning `lowerFn`.
	bool isPeg; /// True for `bind_peg_frontend`, false for raw-byte `bind_frontend`.
	bool imported; /// True when bound inside a frozen module loaded via `std.import`.
}

/// A file-extension-to-frontend mapping (`bind_frontend_extension`, `I-Language`).
struct ExtensionBinding {
	mixin ecrs.relation.Relates!"site";
	doir.core.strings.StringId extension; /// Extension text (such as `".doirp"`).
	doir.core.strings.StringId language; /// Registered frontend name.
	size_t level; /// Level index declaring the mapping.
}

/// An optional formatter function registered for a frontend (`bind_frontend_formatter`, `I-Language`).
struct FormatterBinding {
	mixin ecrs.relation.Relates!("site", "formatFn");
	doir.core.strings.StringId language; /// Registered frontend name.
	size_t level; /// Level index owning `formatFn`.
}

/// Whether a registered binding came from a tower level file or an imported library (`std.import`).
enum BindingSource : ubyte {
	level, /// Declared directly inside a tower level file.
	imported, /// Declared inside a frozen module loaded via `std.import`.
}

/// A tower call the scan read, with the callee and the arguments it resolved them to, so evaluation folds the call without resolving them again from a level that cannot see them (`L-Scan`).
struct Site {
	mixin ecrs.relation.Relates!("call", "callee");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) arguments; /// Resolved argument declaration entities; owned.
}

/// A build's tower; owned, freed by `free`.
struct Tower {
	fp.dynarray.DynamicArray!Level levels; /// Every level, the builtin block first.
	fp.dynarray.DynamicArray!Edge edges; /// Every edge, explicit and implicit.
	fp.dynarray.DynamicArray!Named checks; /// The checks the levels are given, in the order they are written.
	fp.dynarray.DynamicArray!Named bound; /// The functions `bind_pass` names, in the order they are written.
	fp.dynarray.DynamicArray!Named boundQueries; /// The functions `bind_query` names (`Q-Library`), in the order they are written.
	fp.dynarray.DynamicArray!FrontendBinding frontends; /// Frontends bound via `bind_frontend` / `bind_peg_frontend` (`I-Language`).
	fp.dynarray.DynamicArray!ExtensionBinding frontendExtensions; /// File-extension mappings bound via `bind_frontend_extension` (`I-Language`).
	fp.dynarray.DynamicArray!FormatterBinding frontendFormatters; /// Formatters bound via `bind_frontend_formatter` (`I-Language`).
	fp.dynarray.DynamicArray!size_t targets; /// The levels with an explicit edge onto `builtin` (`L-Lower`), by index.
	fp.dynarray.DynamicArray!size_t hosts; /// The targets `set_host` names, by index.
	fp.dynarray.DynamicArray!size_t jitBackends; /// The levels `compiler.jit_backend` names, by index.
	fp.dynarray.DynamicArray!size_t bundleSlices; /// Ordered target level indices named by `compiler.levels.bundle` (`O-Bundle`).
	fp.dynarray.DynamicArray!Site sites; /// Every tower call read at level scope, resolved.
	size_t host = fp.pointer.notFound; /// The host target, set by `finishTower` (`T-Value`).
	size_t jitBackend = fp.pointer.notFound; /// Explicit JIT/comptime backend level override set by `compiler.jit_backend`, or `fp.pointer.notFound` for the default host backend.
	size_t bundleLevel = fp.pointer.notFound; /// Bundle writer level named by `compiler.levels.bundle`, or `fp.pointer.notFound`.
	ecrs.registry.EntityId bundleSite = ecrs.registry.invalidEntity; /// Call site of `compiler.levels.bundle`.
	bool bundled; /// Whether a `compiler.levels.bundle` call is written (`O-Bundle`).
	size_t standard = fp.pointer.notFound; /// The level of `standard.doir`'s root, whose signature every target it sits over provides (`T-Sig`), or `fp.pointer.notFound`.
	bool failed; /// Whether the scan reported an error.
}

/// The checks and passes the compiler provides (`H-Boot`, `L-Sema`, `L-Lower`), which `bind_pass` may not rebind (`assign_registers` is pluggable under `REG-Phys`).
static immutable string[10] providedNames = [
	"nameReuse", "functionArity", "function_arity",
	"inline_functions", "materialize_immediates", "materialize_labels", "lower_functions", "place_sections", "write_object", "jit_load_memory",
];

/// What every target `std` sits over provides (`T-Sig`), relative to its backend namespace; one of `machine.u32` and `machine.u64` too.
static immutable string[10] requiredNames = ["machine.u1", "machine.u8", "machine.pointer_sized", "machine.pointer_difference", "machine.byte_order",
	"compiler_impl.prologue", "compiler_impl.epilogue", "compiler_impl.pass_arguments", "compiler_impl.call", "compiler_impl.emit_return"];

/// What every target `std.os` sits over provides (`OS-Sig`, `reference/operating_system.doir`), relative to its backend namespace.
static immutable string[43] requiredOsNames = [
	"std.os.files.standard_input", "std.os.files.standard_output", "std.os.files.standard_error",
	"std.os.files.open", "std.os.files.close", "std.os.files.read", "std.os.files.write",
	"std.os.files.seek", "std.os.files.remove", "std.os.files.rename",
	"std.os.directories.create", "std.os.directories.remove", "std.os.directories.open",
	"std.os.directories.next", "std.os.directories.close", "std.os.directories.current", "std.os.directories.change",
	"std.os.process.exit", "std.os.process.argument_count", "std.os.process.argument", "std.os.process.environment",
	"std.os.memory.page_size", "std.os.memory.map", "std.os.memory.unmap", "std.os.memory.protect",
	"std.os.time.monotonic", "std.os.time.wall_clock", "std.os.time.sleep",
	"std.os.threads.start", "std.os.threads.join", "std.os.threads.yield",
	"std.os.threads.create_lock", "std.os.threads.free_lock", "std.os.threads.acquire", "std.os.threads.release",
	"std.os.threads.create_condition", "std.os.threads.free_condition",
	"std.os.threads.wait", "std.os.threads.wake_one", "std.os.threads.wake_all",
	"std.os.heap.allocate", "std.os.heap.reallocate", "std.os.heap.free",
];

/// How to fix a tower call written below level scope (`L-Scan`, `L-Sema`, `L-Bind`).
enum levelScopeHint = "write it at level scope, in a file's root or a namespace, never in a function body, a block or a branch, since the tower is read before anything runs";


// --- lifecycle ---------------------------------------------------------------

/// Frees what `tower` owns.
///
/// Params:
///   tower = The tower.
/// Examples:
/// ---
/// Tower tower;
/// free(tower);
/// assert(tower.levels.isNull);
/// ---
void free(ref Tower tower) {
	foreach (ref site; fp.dynarray.slice(tower.sites)) fp.dynarray.free(site.arguments);
	fp.dynarray.free(tower.levels);
	fp.dynarray.free(tower.edges);
	fp.dynarray.free(tower.checks);
	fp.dynarray.free(tower.bound);
	fp.dynarray.free(tower.boundQueries);
	fp.dynarray.free(tower.frontends);
	fp.dynarray.free(tower.frontendExtensions);
	fp.dynarray.free(tower.frontendFormatters);
	fp.dynarray.free(tower.targets);
	fp.dynarray.free(tower.hosts);
	fp.dynarray.free(tower.jitBackends);
	fp.dynarray.free(tower.bundleSlices);
	fp.dynarray.free(tower.sites);
}

/// Bitmask of target indices `k` (`0 .. targets.length - 1`) reachable from `levelIndex` (`R-Unqual`, `T-Live`).
///
/// Params:
///   tower = A finished tower.
///   levelIndex = Level index in `tower.levels`.
///
/// Returns: Bitmask with bit `k` set when `levelIndex` is or sits above `tower.targets[k]`.
/// Examples:
/// ---
/// Tower tower;
/// assert(reachesTargets(tower, 0) == 0);
/// ---
ulong reachesTargets(ref const Tower tower, size_t levelIndex) {
	const levels = fp.dynarray.slice(tower.levels);
	if (levelIndex >= levels.length) return 0;
	ulong mask = 0;
	foreach (k, targetLevel; fp.dynarray.slice(tower.targets)) {
		if (k >= 64) break;
		if (levelIndex == targetLevel || (levels[levelIndex].below & (1UL << targetLevel)) != 0)
			mask |= 1UL << k;
	}
	return mask;
}

/// Index `k` in `tower.targets` whose backend root is `targetRoot`, or `fp.pointer.notFound`.
///
/// Params:
///   tower = A finished tower.
///   targetRoot = Backend level root entity.
///
/// Returns: Zero-based target index, or `fp.pointer.notFound`.
/// Examples:
/// ---
/// static import fp.pointer;
/// Tower tower;
/// assert(targetIndexOf(tower, 1) == fp.pointer.notFound);
/// ---
size_t targetIndexOf(ref const Tower tower, ecrs.registry.EntityId targetRoot) {
	const levels = fp.dynarray.slice(tower.levels);
	foreach (k, targetLevel; fp.dynarray.slice(tower.targets))
		if (targetLevel < levels.length && levels[targetLevel].root == targetRoot) return k;
	return fp.pointer.notFound;
}

/// Declaration name of target `targetIdx` (e.g. `"a"`, `"spirv"` for `targets.spirv`), used to locate `compiler_impl.bridges.<name>` (`T-Bridge`).
///
/// Params:
///   tower = A finished tower.
///   store = Entity store.
///   strings = String table.
///   targetIdx = Zero-based index into `tower.targets`.
///
/// Returns: Target declaration name, or empty slice if unnamed.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// doir.core.strings.Strings strings;
/// Tower tower;
/// assert(targetName(tower, store, strings, 0).length == 0);
/// ---
const(char)[] targetName(ref const Tower tower, ref const ecrs.context.Context store, ref const doir.core.strings.Strings strings, size_t targetIdx) {
	const targets = fp.dynarray.slice(tower.targets);
	const levels = fp.dynarray.slice(tower.levels);
	if (targetIdx >= targets.length || targets[targetIdx] >= levels.length) return null;
	const level = &levels[targets[targetIdx]];
	if (level.site != ecrs.registry.invalidEntity) {
		if (const named = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, level.site))
			return doir.core.strings.text(strings, named.value);
	}
	if (const rootNamed = ecrs.context.findComponent!(doir.core.components.ast.Name)(store, level.root))
		return doir.core.strings.text(strings, rootNamed.value);
	return null;
}

/// The index of the level rooted at `root`, or `fp.pointer.notFound`.
///
/// Params:
///   tower = A tower.
///   root = A file root, a namespace, or the builtin block's root.
///
/// Returns: Its index in `tower.levels`.
/// Examples:
/// ---
/// static import fp.pointer;
/// Tower tower;
/// assert(levelOfRoot(tower, 3) == fp.pointer.notFound);
/// ---
size_t levelOfRoot(ref const Tower tower, ecrs.registry.EntityId root) {
	foreach (i, ref level; fp.dynarray.slice(tower.levels))
		if (level.root == root) return i;
	return fp.pointer.notFound;
}


// --- the scan ----------------------------------------------------------------

/// Reads the tower's levels and explicit edges, its checks and bound passes, and its hosts from `files`, each a file root the build names, above the builtin block at `builtin` (`L-Scan`).
/// Returns false if an allocation was refused; what it finds wrong is reported to `evaluation` and sets `tower.failed`.
///
/// Params:
///   tower = An empty tower.
///   evaluation = The build's evaluation, whose store holds the parsed and pasted files.
///   builtin = The builtin block's root.
///   files = The roots of the build's other files.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// Tower tower;
/// free(tower);
/// ---
bool readTower(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId builtin, const(ecrs.registry.EntityId)[] files) {
	assert(fp.dynarray.size(tower.levels) == 0, "reading a tower twice");
	assert(evaluation.strings !is null, "the scan reads names");

	if (!fp.dynarray.pushBack(tower.levels, Level([builtin, ecrs.registry.invalidEntity], LevelKind.builtin))) return false;
	foreach (root; files)
		if (!fp.dynarray.pushBack(tower.levels, Level([root, ecrs.registry.invalidEntity], LevelKind.file))) return false;
	auto scan = Scan(&tower, &evaluation, builtin, files, evaluation.store, evaluation.strings);
	// The levels first, since an edge may name a level made further down.
	foreach (root; files)
		if (!scan.walk(root, true, Pass.levels)) return false;
	foreach (root; files)
		if (!scan.walk(root, true, Pass.calls)) return false;
	return true;
}

/// Adds the default backend rooted at the namespace `root` (`T-Value`), the level whatever would lower onto `builtin` lowers onto instead, once `readTower` found no target.
/// Returns false if an allocation was refused.
///
/// Params:
///   tower = A tower `readTower` read, with no target.
///   root = The default backend's namespace.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// Tower tower;
/// assert(addDefaultBackend(tower, 1));
/// free(tower);
/// ---
bool addDefaultBackend(ref Tower tower, ecrs.registry.EntityId root) {
	assert(fp.dynarray.size(tower.targets) == 0, "a default backend beside a target");

	immutable index = fp.dynarray.size(tower.levels);
	if (!fp.dynarray.pushBack(tower.levels, Level([root, ecrs.registry.invalidEntity], LevelKind.defaultBackend, 0, true))) return false;
	return fp.dynarray.pushBack(tower.edges, Edge([ecrs.registry.invalidEntity, ecrs.registry.invalidEntity], index, 0, true)) && fp.dynarray.pushBack(tower.targets, index);
}

/// Adds the default backend rooted at `defaultRoot` (`T-Value`) and scans its declared `lower_to` edges against `files` so even the default target declares its own pass schedules (`L-Lower`).
/// Returns false if an allocation was refused.
///
/// Params:
///   tower = A tower `readTower` read, with no target.
///   evaluation = The build's evaluation holding the parsed files.
///   files = The other file roots already read into `tower`.
///   defaultRoot = The default backend file root.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// Tower tower;
/// free(tower);
/// ---
bool addDefaultBackendWithEdges(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation, const(ecrs.registry.EntityId)[] files, ecrs.registry.EntityId defaultRoot) {
	assert(fp.dynarray.size(tower.targets) == 0, "a default backend beside a target");
	assert(fp.dynarray.size(tower.levels) >= 1, "a tower has a builtin level");

	if (!fp.dynarray.pushBack(tower.levels, Level([defaultRoot, ecrs.registry.invalidEntity], LevelKind.defaultBackend, 0, false))) return false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) allFiles;
	scope(exit) fp.dynarray.free(allFiles);
	foreach (root; files)
		if (!fp.dynarray.pushBack(allFiles, root)) return false;
	if (!fp.dynarray.pushBack(allFiles, defaultRoot)) return false;
	auto scan = Scan(&tower, &evaluation, tower.levels[0].root, fp.dynarray.slice(allFiles), evaluation.store, evaluation.strings);
	return scan.walk(defaultRoot, true, Pass.levels) && scan.walk(defaultRoot, true, Pass.calls);
}

/// Reports a backend that pastes two operating systems or two formats (`OS-Target`), adds the implicit edges (`L-Lower`), reports a cycle or an ambiguous edge (`L-Scan`), two ways down to one target (`L-Lower`) and a reference upward (`L-Mono`), ranks the levels (`L-Tower`), chooses the host (`T-Value`), and reports a target `std` sits over that lacks a name `std` requires (`T-Sig`).
/// Returns false if an allocation was refused; what it finds wrong is reported to `evaluation` and sets `tower.failed`.
///
/// Params:
///   tower = A tower `readTower` read.
///   evaluation = The build's evaluation.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// Tower tower;
/// free(tower);
/// ---
bool finishTower(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation) {
	assert(fp.dynarray.size(tower.levels) >= 1, "finishing a tower with no builtin level");
	if (fp.dynarray.size(tower.levels) > doir.core.evaluation.maxTowerLevels) {
		tower.failed = true;
		return doir.core.evaluation.report(evaluation, tower.levels[1].root, diagnose.Kind.error, "L-Tower: this build has more levels than the compiler can rank", "join some of the build's levels, or split the build");
	}
	auto scan = Scan(&tower, &evaluation, tower.levels[0].root, null, evaluation.store, evaluation.strings);
	scope(exit) freeScan(scan);
	return scan.pastes() && scan.implicitEdges() && scan.cycles() && (tower.failed || (scan.ranks() && scan.waysDown() && scan.upward() && scan.chooseHost() && scan.checkBindings() && scan.signatures()));
}

/// The levels beneath level `index`, its own `below` set as a list of indices, the highest-ranked first.
///
/// Params:
///   tower = A finished tower.
///   index = A level's index.
///   buffer = Where the list goes.
///
/// Returns: The slice of `buffer` holding it.
/// Examples:
/// ---
/// Tower tower;
/// size_t[64] buffer;
/// free(tower);
/// ---
const(size_t)[] beneath(ref const Tower tower, size_t index, ref size_t[64] buffer) {
	size_t count = 0;
	foreach (i, ref level; fp.dynarray.slice(tower.levels))
		if (tower.levels[index].below & (1UL << i)) buffer[count++] = i;
	auto found = buffer[0 .. count];
	// Insertion sort by rank, highest first; a tower is a handful of levels.
	foreach (i; 1 .. found.length)
		for (size_t j = i; j > 0 && tower.levels[found[j - 1]].rank < tower.levels[found[j]].rank; --j) {
			immutable swap = found[j];
			found[j] = found[j - 1];
			found[j - 1] = swap;
		}
	return found;
}

/// Computes the top-down sequence of edge indices in `tower.edges` lowering `fromLevel` down through `targetLevel` onto `builtin` (level 0), ordered by descending source-level rank (`L-Lower`).
/// Returns false only on allocation refusal.
///
/// Params:
///   tower = A finished tower.
///   fromLevel = Starting level index (typically the program's level).
///   targetLevel = Target backend level index lowering onto `builtin`.
///   outEdges = Receives the ordered edge indices in `tower.edges`.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import fp.dynarray;
/// Tower tower;
/// fp.dynarray.DynamicArray!size_t path;
/// scope(exit) fp.dynarray.free(path);
/// assert(descentPath(tower, 0, 0, path));
/// assert(fp.dynarray.size(path) == 0);
/// ---
bool descentPath(ref const Tower tower, size_t fromLevel, size_t targetLevel, ref fp.dynarray.DynamicArray!size_t outEdges) {
	fp.dynarray.clear(outEdges);
	const levels = fp.dynarray.slice(tower.levels);
	const edges = fp.dynarray.slice(tower.edges);
	if (fromLevel >= levels.length || targetLevel >= levels.length || fromLevel == 0) return true;
	ulong active = 0;
	if (fromLevel == targetLevel || (levels[fromLevel].below & (1UL << targetLevel)) != 0)
		active |= 1UL << fromLevel;
	foreach (i; 1 .. levels.length) {
		if ((levels[fromLevel].below & (1UL << i)) == 0) continue;
		if (i == targetLevel || (levels[i].below & (1UL << targetLevel)) != 0)
			active |= 1UL << i;
	}
	if (active == 0) return true;
	size_t[doir.core.evaluation.maxTowerLevels] ordered;
	size_t count = 0;
	foreach (i; 1 .. levels.length)
		if ((active & (1UL << i)) != 0) ordered[count++] = i;
	foreach (i; 1 .. count)
		for (size_t j = i; j > 0 && levels[ordered[j - 1]].rank < levels[ordered[j]].rank; --j) {
			immutable swap = ordered[j];
			ordered[j] = ordered[j - 1];
			ordered[j - 1] = swap;
		}
	foreach (lvl; ordered[0 .. count]) {
		foreach (edgeIdx, ref edge; edges) {
			if (edge.from != lvl) continue;
			immutable leadsToTarget = lvl == targetLevel
				? edge.to == 0
				: (edge.to == targetLevel || (levels[edge.to].below & (1UL << targetLevel)) != 0);
			if (!leadsToTarget) continue;
			if (!fp.dynarray.pushBack(outEdges, edgeIdx)) return false;
		}
	}
	return true;
}


/// Writes each tower call's callee and arguments as the scan resolved them, as `Call` and `FunctionInputs`, leaving their lookups intact (`L-Scan`): the scan reads them across every file, so a backends file may name `std.level` though `std` is above it.
/// Returns false if an allocation was refused.
///
/// Params:
///   tower = A finished tower the scan accepted.
///   store = The build's store.
///
/// Returns: True on success, or false on allocation refusal.
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// Tower tower;
/// assert(bindSites(tower, store));
/// ---
bool bindSites(ref const Tower tower, ref ecrs.context.Context store) {
	assert(!tower.failed, "binding the calls of a tower the scan rejected");

	foreach (ref site; fp.dynarray.slice(tower.sites)) {
		doir.core.components.ast.FunctionInputs inputs;
		bool owned = true;
		scope(exit) if (owned) inputs.finalize();
		foreach (argument; fp.dynarray.slice(site.arguments))
			if (!fp.dynarray.pushBack(inputs.related, argument)) return false;
		if (!ecrs.context.setComponent!(doir.core.components.ast.Call)(store, site.call, doir.core.components.ast.Call([site.callee]))) return false;
		if (!ecrs.context.setComponent!(doir.core.components.ast.FunctionInputs)(store, site.call, inputs)) return false;
		owned = false;
	}
	return true;
}

/// Folds a call of the builtin `compiler.levels.<name>` once the scan has read the tower (`T-Value`): a level's value is the entity of its root, `make` the namespace's, `this_file` its file's, and `lower_to`, `check`, `set_host` and `bind_pass` their first argument (`L-Lower`, `L-Sema`, `L-Bind`).
/// A bundle is pending, since `roadmap.md` Phase 12 builds bundles.
///
/// Params:
///   tower = The build's tower, read and finished.
///   evaluation = The evaluation folding the call.
///   call = The declaration holding the call.
///   name = The builtin's name below `compiler.levels.`.
///   arguments = Its arguments, as comptime values.
///   result = Where its value goes.
///
/// Returns: How the call went.
/// Examples:
/// ---
/// static import doir.core.components.semantics;
/// static import doir.core.evaluation;
/// static import doir.core.host;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Tower tower;
/// immutable root = ecrs.context.addEntity(store);
/// doir.core.components.semantics.Comptime result;
/// assert(fold(tower, evaluation, root, "this_file", null, &result) == doir.core.host.HookResult.done);
/// assert(result.entity == root);
/// ---
doir.core.host.HookResult fold(ref const Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId call, const(char)[] name, const(doir.core.components.semantics.Comptime)[] arguments, doir.core.components.semantics.Comptime* result) {
	assert(result !is null, "folding with nowhere for the value");
	assert(!tower.failed, "folding over a tower the scan rejected");

	if (name == "this_file" && arguments.length == 0) {
		ecrs.registry.EntityId at = call;
		foreach (climb; 0 .. 4096) {
			const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*evaluation.store, at);
			if (parent is null) break;
			at = parent.parent;
		}
		*result = doir.core.components.semantics.Comptime([at], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (name == "bundle") {
		if (arguments.length < 3 || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
			cast(void) doir.core.evaluation.report(evaluation, call, diagnose.Kind.error, "O-Bundle: bundle expects a bundle level and at least two target levels", "write `compiler.levels.bundle(universal, target_a, target_b)`");
			return doir.core.host.HookResult.failed;
		}
		*result = doir.core.components.semantics.Comptime([arguments[0].entity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (name == "bind_peg_frontend") {
		if (arguments.length != 3 || arguments[2].kind != doir.core.components.semantics.ComptimeKind.entity) {
			doir.core.evaluation.pending(evaluation, call, "this tower builtin is not recognized by the tower scan");
			return doir.core.host.HookResult.pending;
		}
		*result = doir.core.components.semantics.Comptime([arguments[2].entity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	if (name == "bind_frontend_extension") {
		if (arguments.length != 2 || arguments[0].kind != doir.core.components.semantics.ComptimeKind.bytes) {
			doir.core.evaluation.pending(evaluation, call, "this tower builtin is not recognized by the tower scan");
			return doir.core.host.HookResult.pending;
		}
		*result = arguments[0];
		return doir.core.host.HookResult.done;
	}
	if (name == "bind_frontend_formatter") {
		if (arguments.length != 2 || arguments[1].kind != doir.core.components.semantics.ComptimeKind.entity) {
			doir.core.evaluation.pending(evaluation, call, "this tower builtin is not recognized by the tower scan");
			return doir.core.host.HookResult.pending;
		}
		*result = doir.core.components.semantics.Comptime([arguments[1].entity], 0, doir.core.components.semantics.ComptimeKind.entity);
		return doir.core.host.HookResult.done;
	}
	size_t arity = 0;
	if (name == "make" || name == "set_host" || name == "jit_backend") arity = 1;
	else if (name == "check" || name == "bind_pass" || name == "bind_query" || name == "bind_frontend") arity = 2;
	else if (name == "lower_to") arity = 3;
	if (arity == 0 || arguments.length != arity || arguments[0].kind != doir.core.components.semantics.ComptimeKind.entity) {
		doir.core.evaluation.pending(evaluation, call, "this tower builtin is not recognized by the tower scan");
		return doir.core.host.HookResult.pending;
	}
	*result = doir.core.components.semantics.Comptime([arguments[0].entity], 0, doir.core.components.semantics.ComptimeKind.entity);
	return doir.core.host.HookResult.done;
}

// bounded: `doir.core.limits.maxNesting`, the maximum namespace nesting depth
/// Registers every resolved `compiler.levels.bind_pass` and `bind_query` call inside a spliced `.bin.doir` module rooted at `root` into `tower`.
///
/// Params:
///   tower = Tower whose `bound` and `boundQueries` lists receive discovered bindings.
///   evaluation = Active evaluation holding the spliced entities.
///   root = Root block entity of the spliced `.bin.doir` module.
///   levelIndex = Tower level index owning `root`.
///   source = Whether `root` is a tower level or an imported library (`BindingSource.imported`).
///   depth = Current recursion depth (bounded by `doir.core.limits.maxNesting`).
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.evaluation;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto evaluation = doir.core.evaluation.Evaluation(&store);
/// scope(exit) doir.core.evaluation.free(evaluation);
/// Tower tower;
/// scope(exit) free(tower);
/// immutable root = ecrs.context.addEntity(store);
/// assert(scanCachedBoundPasses(tower, evaluation, root, 0));
/// ---
bool scanCachedBoundPasses(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId root, size_t levelIndex, BindingSource source = BindingSource.level, size_t depth = 0) {
	if (depth >= doir.core.limits.maxNesting || evaluation.store is null) return true;
	auto store = evaluation.store;
	const entries = ecrs.context.findComponent!(doir.core.components.ast.Block)(*store, root);
	if (entries is null) return true;
	foreach (entity; fp.dynarray.slice(entries.related)) {
		if (!recordCachedBoundPass(tower, evaluation, entity, levelIndex, source)) return false;
		const flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*store, entity);
		if (flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0
			&& ecrs.context.hasComponent!(doir.core.components.ast.Block)(*store, entity)) {
			if (!scanCachedBoundPasses(tower, evaluation, entity, levelIndex, source, depth + 1)) return false;
		}
	}
	return true;
}

/// Registers a dynamically folded `bind_pass` or `bind_query` binding (e.g. from an imported library) into `tower` if not already registered.
///
/// Params:
///   tower = Tower receiving the binding.
///   site = Call site entity.
///   targetFn = Bound function entity.
///   nameId = Interned pass or query name.
///   levelIndex = Owning tower level index.
///   kind = Pass or query binding kind.
///   source = Whether the binding came from a tower level or an imported library.
///
/// Returns: True on success, false on allocation refusal.
/// Examples:
/// ---
/// static import doir.core.strings;
/// static import ecrs.registry;
/// Tower tower;
/// scope(exit) free(tower);
/// assert(registerDynamicBinding(tower, ecrs.registry.invalidEntity, ecrs.registry.invalidEntity, doir.core.strings.StringId(1), 0, BindingKind.pass, BindingSource.imported));
/// ---
bool registerDynamicBinding(ref Tower tower, ecrs.registry.EntityId site, ecrs.registry.EntityId targetFn, doir.core.strings.StringId nameId, size_t levelIndex, BindingKind kind, BindingSource source) {
	if (nameId == doir.core.strings.unnamed) return true;
	auto list = kind == BindingKind.pass ? &tower.bound : &tower.boundQueries;
	foreach (ref existing; fp.dynarray.slice(*list))
		if (existing.name == nameId) return true;
	return fp.dynarray.pushBack(*list, Named([site, targetFn], nameId, levelIndex, source == BindingSource.imported));
}

private doir.core.strings.StringId readFoldedBytesId(ref const ecrs.context.Context store, ecrs.registry.EntityId declaration) {
	if (const folded = ecrs.context.findComponent!(doir.core.components.semantics.Comptime)(store, declaration)) {
		if (folded.kind == doir.core.components.semantics.ComptimeKind.bytes) return doir.core.strings.StringId(cast(uint) folded.bits);
	}
	if (const literal = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(store, declaration)) {
		if (literal.kind == doir.core.components.ast.ConstantVal.Kind.bytes) return literal.bytesValue;
	}
	return doir.core.strings.unnamed;
}

private bool recordCachedFrontend(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, const(char)[] path, const(ecrs.registry.EntityId)[] arguments, size_t levelIndex, BindingSource source) {
	auto store = evaluation.store;
	if (path == "levels.bind_frontend" && arguments.length == 2) {
		immutable targetFn = doir.core.types.through(*store, arguments[0]);
		immutable nameId = readFoldedBytesId(*store, doir.core.types.through(*store, arguments[1]));
		if (!doir.core.evaluation.hasBody(*store, targetFn) || nameId == doir.core.strings.unnamed) return true;
		foreach (ref existing; fp.dynarray.slice(tower.frontends))
			if (existing.name == nameId) return true;
		return fp.dynarray.pushBack(tower.frontends, FrontendBinding([entity, targetFn, ecrs.registry.invalidEntity], nameId, doir.core.strings.unnamed, levelIndex, false, source == BindingSource.imported));
	}
	if (path == "levels.bind_peg_frontend" && arguments.length == 3) {
		immutable nameId = readFoldedBytesId(*store, doir.core.types.through(*store, arguments[0]));
		immutable pegDeclaration = doir.core.types.through(*store, arguments[1]);
		immutable pegId = readFoldedBytesId(*store, pegDeclaration);
		immutable lowerFn = doir.core.types.through(*store, arguments[2]);
		if (!doir.core.evaluation.hasBody(*store, lowerFn) || nameId == doir.core.strings.unnamed || pegId == doir.core.strings.unnamed) return true;
		foreach (ref existing; fp.dynarray.slice(tower.frontends))
			if (existing.name == nameId) return true;
		return fp.dynarray.pushBack(tower.frontends, FrontendBinding([entity, lowerFn, pegDeclaration], nameId, pegId, levelIndex, true, source == BindingSource.imported));
	}
	if (path == "levels.bind_frontend_extension" && arguments.length == 2) {
		immutable extId = readFoldedBytesId(*store, doir.core.types.through(*store, arguments[0]));
		immutable langId = readFoldedBytesId(*store, doir.core.types.through(*store, arguments[1]));
		if (extId == doir.core.strings.unnamed || langId == doir.core.strings.unnamed) return true;
		foreach (ref existing; fp.dynarray.slice(tower.frontendExtensions))
			if (existing.extension == extId) return true;
		return fp.dynarray.pushBack(tower.frontendExtensions, ExtensionBinding([entity], extId, langId, levelIndex));
	}
	if (path == "levels.bind_frontend_formatter" && arguments.length == 2) {
		immutable langId = readFoldedBytesId(*store, doir.core.types.through(*store, arguments[0]));
		immutable formatterFn = doir.core.types.through(*store, arguments[1]);
		if (langId == doir.core.strings.unnamed || !doir.core.evaluation.hasBody(*store, formatterFn)) return true;
		foreach (ref existing; fp.dynarray.slice(tower.frontendFormatters))
			if (existing.language == langId) return true;
		return fp.dynarray.pushBack(tower.frontendFormatters, FormatterBinding([entity, formatterFn], langId, levelIndex));
	}
	return true;
}

private bool recordCachedBoundPass(ref Tower tower, ref doir.core.evaluation.Evaluation evaluation, ecrs.registry.EntityId entity, size_t levelIndex, BindingSource source) {
	auto store = evaluation.store;
	const call = ecrs.context.findComponent!(doir.core.components.ast.Call)(*store, entity);
	if (call is null) return true;
	immutable callee = doir.core.types.through(*store, call.callee);
	char[128] pathBuf;
	const path = doir.core.profile.builtinPath(evaluation, callee, pathBuf);
	const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*store, entity);
	if (inputs is null) return true;
	const arguments = fp.dynarray.slice(inputs.related);
	if (path == "levels.bind_frontend" || path == "levels.bind_peg_frontend" || path == "levels.bind_frontend_extension" || path == "levels.bind_frontend_formatter")
		return recordCachedFrontend(tower, evaluation, entity, path, arguments, levelIndex, source);
	if ((path != "levels.bind_pass" && path != "levels.bind_query") || arguments.length != 2) return true;
	immutable targetFn = doir.core.types.through(*store, arguments[0]);
	immutable nameDeclaration = doir.core.types.through(*store, arguments[1]);
	if (!doir.core.evaluation.hasBody(*store, targetFn)) return true;
	immutable nameId = readFoldedBytesId(*store, nameDeclaration);
	immutable kind = path == "levels.bind_query" ? BindingKind.query : BindingKind.pass;
	return registerDynamicBinding(tower, entity, targetFn, nameId, levelIndex, kind, source);
}


// --- helpers -----------------------------------------------------------------

private enum Pass : ubyte { levels, calls }

// The tower calls the scan reads, by the callee spelled out.
private enum Call : ubyte { none, make, thisFile, lowerTo, check, bindPass, bindQuery, bindFrontend, bindPegFrontend, bindFrontendExtension, bindFrontendFormatter, setHost, bundle, jitBackend }

private static immutable string[Call.max + 1] callNames = [
	"",
	"compiler.levels.make",
	"compiler.levels.this_file",
	"compiler.levels.lower_to",
	"compiler.levels.check",
	"compiler.levels.bind_pass",
	"compiler.levels.bind_query",
	"compiler.levels.bind_frontend",
	"compiler.levels.bind_peg_frontend",
	"compiler.levels.bind_frontend_extension",
	"compiler.levels.bind_frontend_formatter",
	"compiler.levels.set_host",
	"compiler.levels.bundle",
	"compiler.jit_backend",
];

// A name an entity writes.
private struct Use {
	mixin ecrs.relation.Relates!"entity";
	doir.core.strings.StringId name;
}

// What a name the scan resolves leads to.
private struct Led {
	size_t level = fp.pointer.notFound; // The level it names, or notFound.
	ecrs.registry.EntityId declaration = ecrs.registry.invalidEntity; // The declaration it reached.
	bool twice; // It was found in two places (L-Scan).
}

private struct Scan {
	Tower* tower;
	doir.core.evaluation.Evaluation* evaluation;
	ecrs.registry.EntityId builtin;
	const(ecrs.registry.EntityId)[] files;
	ecrs.context.Context* store; // The evaluation's.
	doir.core.strings.Strings* strings; // The evaluation's.
	fp.hashtable.HashTable!Holding holding; // Which levels declare each name at their root, made on first use; owned.
	fp.hashtable.HashTable!Holding paramHolding; // Which levels declare a function parameter with each name, made on first use; owned.
	bool paramHoldingReady; // True once `paramHolding` has been indexed.
	fp.hashtable.HashTable!(ecrs.registry.EntityId) indexedBlocks; // Large blocks whose child names have been indexed into `blockNames`; owned.
	fp.hashtable.HashTable!BlockNameSlot blockNames; // `(block, name) -> (firstEntity, count)` for large blocks (`>= 32` children); owned.
}

private void freeScan(ref Scan scan) {
	fp.hashtable.free(scan.holding);
	fp.hashtable.free(scan.paramHolding);
	fp.hashtable.free(scan.indexedBlocks);
	fp.hashtable.free(scan.blockNames);
}

// The levels that declare `name` at their root, a bit per level index.
private struct Holding {
	doir.core.strings.StringId name;
	ulong levels;
}

private struct ByHoldingName {
	alias Slot = Holding;
	alias Key = doir.core.strings.StringId;

	@nogc nothrow:
	ref const(Key) keyOf(return ref const Slot slot) const { return slot.name; }
	size_t hash(ref const Key key) const { return key.value * 0x9e37_79b9_7f4a_7c15UL; }
	bool equal(ref const Key first, ref const Key second) const { return first == second; }
}

private struct BlockNameKey {
	ecrs.registry.EntityId block;
	doir.core.strings.StringId name;
}

private struct BlockNameSlot {
	BlockNameKey key;
	ecrs.registry.EntityId firstEntity;
	uint count;
}

private struct ByEntityId {
	alias Slot = ecrs.registry.EntityId;
	alias Key = ecrs.registry.EntityId;

	@nogc nothrow:
	ref const(Key) keyOf(return ref const Slot slot) const { return slot; }
	size_t hash(ref const Key key) const { return cast(size_t) key * 0x9e37_79b9_7f4a_7c15UL; }
	bool equal(ref const Key first, ref const Key second) const { return first == second; }
}

private struct ByBlockNameKey {
	alias Slot = BlockNameSlot;
	alias Key = BlockNameKey;

	@nogc nothrow:
	ref const(Key) keyOf(return ref const Slot slot) const { return slot.key; }
	size_t hash(ref const Key key) const {
		return (cast(size_t) key.block * 0x9e37_79b9_7f4a_7c15UL) ^ (cast(size_t) key.name.value * 0xbf58_476d_1ce4_e5b9UL);
	}
	bool equal(ref const Key first, ref const Key second) const { return first.block == second.block && first.name == second.name; }
}

private bool fail(ref Scan scan, ecrs.registry.EntityId subject, const(char)[] message, const(char)[] hint, const(doir.core.diagnostics.Related)[] related = null) {
	scan.tower.failed = true;
	return doir.core.evaluation.report(*scan.evaluation, subject, diagnose.Kind.error, message, hint, related);
}

private Call callOf(ref Scan scan, ecrs.registry.EntityId entity) {
	auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*scan.store, entity);
	if (call is null) return Call.none;
	const name = doir.core.strings.text(*scan.strings, call.name);
	foreach (i, candidate; callNames)
		if (i != 0 && name == candidate) return cast(Call) i;
	return Call.none;
}

private const(doir.core.strings.StringId)[] argumentsOf(ref Scan scan, ecrs.registry.EntityId entity) {
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*scan.store, entity);
	return inputs is null ? null : fp.dynarray.slice(inputs.names);
}

private bool isNamespace(ref Scan scan, ecrs.registry.EntityId entity) {
	auto flags = ecrs.context.findComponent!(doir.core.components.ast.Flags)(*scan.store, entity);
	return flags !is null && (flags.flags & doir.core.components.ast.Flags.Namespace) != 0 && ecrs.context.hasComponent!(doir.core.components.ast.Block)(*scan.store, entity);
}

private const(ecrs.registry.EntityId)[] childrenOf(ref Scan scan, ecrs.registry.EntityId block) {
	const children = ecrs.context.findComponent!(doir.core.components.ast.Block)(*scan.store, block);
	return children is null ? null : fp.dynarray.slice(children.related);
}

private doir.core.strings.StringId nameOf(ref Scan scan, ecrs.registry.EntityId entity) {
	auto name = ecrs.context.findComponent!(doir.core.components.ast.Name)(*scan.store, entity);
	return name is null ? doir.core.strings.unnamed : name.value;
}

private bool isGeneratedPegBindFrontendBody(ref Scan scan, ecrs.registry.EntityId block) {
	immutable blockName = scan.nameOf(block);
	if (blockName == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, blockName) != "bind_frontend") return false;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, block);
	if (parent is null) return false;
	bool hasSource = false;
	bool hasMetaAttr = false;
	foreach (sibling; scan.childrenOf(parent.parent)) {
		immutable sId = scan.nameOf(sibling);
		if (sId == doir.core.strings.unnamed) continue;
		const sname = doir.core.strings.text(*scan.strings, sId);
		if (sname == "source") hasSource = true;
		else if (sname == "grammar_metadata_attr") hasMetaAttr = true;
	}
	return hasSource && hasMetaAttr;
}

private bool readPegHelperBindFrontend(ref Scan scan, ecrs.registry.EntityId entity) {
	const call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*scan.store, entity);
	if (call is null || call.name == doir.core.strings.unnamed) return true;
	const calleeName = doir.core.strings.text(*scan.strings, call.name);
	if (calleeName != "bind_frontend" && (calleeName.length <= 14 || calleeName[$ - 14 .. $] != ".bind_frontend"))
		return true;
	immutable callee = scan.resolve(entity, call.name);
	if (callee.declaration == ecrs.registry.invalidEntity || !scan.isGeneratedPegBindFrontendBody(callee.declaration))
		return true;
	const arguments = scan.argumentsOf(entity);
	if (arguments.length != 2) return true;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, callee.declaration);
	if (parent is null) return true;
	ecrs.registry.EntityId sourceDecl = ecrs.registry.invalidEntity;
	foreach (sibling; scan.childrenOf(parent.parent)) {
		immutable sId = scan.nameOf(sibling);
		if (sId != doir.core.strings.unnamed && doir.core.strings.text(*scan.strings, sId) == "source") {
			sourceDecl = sibling;
			break;
		}
	}
	if (sourceDecl == ecrs.registry.invalidEntity) return true;
	const sourceConst = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*scan.store, sourceDecl);
	if (sourceConst is null || sourceConst.kind != doir.core.components.ast.ConstantVal.Kind.bytes) return true;
	immutable pegText = sourceConst.bytesValue;
	immutable name = scan.stringNamed(entity, arguments[0]);
	if (name == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, name).length == 0)
		return scan.fail(entity, "I-Language: frontend name must fold to a non-empty string literal", "pass a string-literal declaration for the language name");
	immutable lowerFn = scan.resolve(entity, arguments[1]);
	if (lowerFn.declaration == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*scan.store, lowerFn.declaration) || scan.isNamespace(lowerFn.declaration))
		return scan.fail(entity, "I-Language: bind_frontend requires a CST lowering function with a body", "pass a function taking `(cst_root, target_block, insert_before)`");
	foreach (ref other; fp.dynarray.slice(scan.tower.frontends))
		if (other.name == name) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([other.site], "the frontend is first registered here")];
			return scan.fail(entity, "I-Language: this language name is already bound to another frontend", "choose a unique language name for each frontend", related[]);
		}
	return fp.dynarray.pushBack(scan.tower.frontends, FrontendBinding([entity, lowerFn.declaration, sourceDecl], name, pegText, scan.levelContaining(lowerFn.declaration), true, false));
}

// Walks `block`'s declarations, reading the tower calls at level scope and reporting those below it.
// bounded: the nesting of the files' blocks
private bool walk(ref Scan scan, ecrs.registry.EntityId block, bool levelScope, Pass pass) {
	foreach (entity; scan.childrenOf(block)) {
		immutable call = scan.callOf(entity);
		if (pass == Pass.levels) {
			// Makes first, at level scope only; the other pass reports one below it.
			if (call == Call.make && levelScope && !scan.read(entity, call)) return false;
		} else if (call != Call.none && !levelScope) {
			if (!(call == Call.bindPegFrontend && scan.isGeneratedPegBindFrontendBody(block)))
				if (!scan.fail(entity, scan.belowScopeMessage(call), levelScopeHint)) return false;
		} else if (call != Call.none && call != Call.make) {
			if (!scan.read(entity, call)) return false;
		} else if (call == Call.none && levelScope) {
			if (!scan.readImport(entity) || !scan.readPegHelperBindFrontend(entity)) return false;
		}
		const children = ecrs.context.findComponent!(doir.core.components.ast.Block)(*scan.store, entity);
		if (children !is null && !scan.walk(entity, levelScope && scan.isNamespace(entity), pass)) return false;
	}
	return true;
}

private string belowScopeMessage(ref Scan scan, Call call) {
	final switch (call) {
		case Call.none: assert(false, "not a tower call");
		case Call.make, Call.thisFile, Call.lowerTo, Call.setHost, Call.bundle, Call.jitBackend: return "L-Scan: the scan reads this call before anything runs, so it cannot be written below level scope";
		case Call.check: return "L-Sema: a level's checks are found without running anything, so this check cannot be written below level scope";
		case Call.bindPass: return "L-Bind: a bound pass is found without running anything, so this bind_pass cannot be written below level scope";
		case Call.bindQuery: return "Q-Library: a bound query is found without running anything, so this bind_query cannot be written below level scope";
		case Call.bindFrontend, Call.bindPegFrontend, Call.bindFrontendExtension, Call.bindFrontendFormatter:
			return "I-Language: a frontend registration is read before lowering foreign blocks, so it cannot be written below level scope";
	}
}

// Records the tower call `entity` makes with the arguments it resolved; one the scan could not resolve is left for evaluation to report.
private bool record(ref Scan scan, ecrs.registry.EntityId entity, Call call, const(ecrs.registry.EntityId)[] arguments) {
	immutable callee = scan.findPath(scan.builtin, callNames[call]).declaration;
	if (callee == ecrs.registry.invalidEntity) return true;
	foreach (argument; arguments)
		if (argument == ecrs.registry.invalidEntity) return true;
	Site site = Site([entity, callee]);
	foreach (argument; arguments) {
		if (!fp.dynarray.pushBack(site.arguments, argument)) {
			fp.dynarray.free(site.arguments);
			return false;
		}
	}
	if (!fp.dynarray.pushBack(scan.tower.sites, site)) {
		fp.dynarray.free(site.arguments);
		return false;
	}
	return true;
}

// Reads the tower call `entity` makes at level scope.
private bool read(ref Scan scan, ecrs.registry.EntityId entity, Call call) {
	auto arguments = scan.argumentsOf(entity);
	final switch (call) {
		case Call.none: assert(false, "not a tower call");
		case Call.make: return scan.readMake(entity, arguments);
		case Call.thisFile: return scan.record(entity, call, null);
		case Call.lowerTo: return scan.readLowerTo(entity, arguments);
		case Call.check: return scan.readCheck(entity, arguments);
		case Call.bindPass: return scan.readBindPass(entity, arguments, BindingKind.pass);
		case Call.bindQuery: return scan.readBindPass(entity, arguments, BindingKind.query);
		case Call.bindFrontend: return scan.readBindFrontend(entity, arguments);
		case Call.bindPegFrontend: return scan.readBindPegFrontend(entity, arguments);
		case Call.bindFrontendExtension: return scan.readBindFrontendExtension(entity, arguments);
		case Call.bindFrontendFormatter: return scan.readBindFrontendFormatter(entity, arguments);
		case Call.setHost:
			if (arguments.length != 1) return scan.fail(entity, "T-Value: set_host takes the one level that runs the program's root", "pass the target that is the host, as in `compiler.levels.set_host(mizu)`");
			immutable led = scan.levelNamed(entity, arguments[0]);
			if (led.level == fp.pointer.notFound) return true; // reported
			immutable ecrs.registry.EntityId[1] host = [led.declaration];
			return fp.dynarray.pushBack(scan.tower.hosts, led.level) && scan.record(entity, call, host[]);
		case Call.bundle: return scan.readBundle(entity, arguments);
		case Call.jitBackend:
			if (arguments.length != 1) return scan.fail(entity, "T-Value: compiler.jit_backend takes the one level that compiles JIT and comptime code", "pass a backend level, as in `compiler.jit_backend(x64_jit)`");
			immutable led = scan.levelNamed(entity, arguments[0]);
			if (led.level == fp.pointer.notFound) return true; // reported
			immutable ecrs.registry.EntityId[1] chosen = [led.declaration];
			return fp.dynarray.pushBack(scan.tower.jitBackends, led.level) && scan.record(entity, call, chosen[]);
	}
}

private bool readMake(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 1) return scan.fail(entity, "T-Value: make takes the one namespace that becomes a level", "pass a namespace, as in `compiler.levels.make(mizu_backend)`");
	immutable led = scan.resolve(entity, arguments[0]);
	if (led.twice) return true; // reported
	if (led.declaration == ecrs.registry.invalidEntity)
		return scan.fail(entity, "L-Scan: make names nothing the scan can find, so it cannot tell which namespace becomes a level", "name a namespace declared at level scope in one of the build's files");
	if (!scan.isNamespace(led.declaration)) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([led.declaration], "this is not a namespace")];
		return scan.fail(entity, "T-Value: make takes a namespace, and this names a value", "make a level of a namespace, as in `backend : namespace = { ... }`", related[]);
	}
	immutable ecrs.registry.EntityId[1] made = [led.declaration];
	if (!scan.record(entity, Call.make, made[])) return false;
	if (levelOfRoot(*scan.tower, led.declaration) != fp.pointer.notFound) return true;
	return fp.dynarray.pushBack(scan.tower.levels, Level([led.declaration, entity], LevelKind.namespace));
}

private bool readLowerTo(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 3) return scan.fail(entity, "L-Lower: lower_to takes the level that lowers, the level it lowers onto and its passes", "write `compiler.levels.lower_to(from, to, passes)`");
	immutable from = scan.levelNamed(entity, arguments[0]), to = scan.levelNamed(entity, arguments[1]);
	if (from.level == fp.pointer.notFound || to.level == fp.pointer.notFound) return true; // reported
	if (from.level == 0) return scan.fail(entity, "L-Lower: builtin is the bottom of the tower, so no edge leaves it", "lower a level onto builtin, as in `compiler.levels.lower_to(backend, compiler.levels.builtin, passes)`, never builtin onto another");
	foreach (ref edge; fp.dynarray.slice(scan.tower.edges))
		if (edge.explicit && edge.from == from.level && edge.to == to.level) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([edge.site], "the same edge is written here first")];
			return scan.fail(entity, "L-Lower: two edges join the same two levels, giving the lower one two sets of passes", "write each edge once, with its passes in one list", related[]);
		}
	auto passes = scan.resolve(entity, arguments[2]);
	immutable ecrs.registry.EntityId[3] written = [from.declaration, to.declaration, passes.declaration];
	if (!scan.record(entity, Call.lowerTo, written[])) return false;
	scan.tower.levels[from.level].explicitEdges = true;
	if (to.level == 0 && !fp.dynarray.pushBack(scan.tower.targets, from.level)) return false;
	return fp.dynarray.pushBack(scan.tower.edges, Edge([entity, passes.declaration], from.level, to.level, true));
}

private bool readCheck(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 2) return scan.fail(entity, "L-Sema: check takes the level it analyses and the check's name", "write `compiler.levels.check(level, name)`");
	immutable led = scan.levelNamed(entity, arguments[0]);
	if (led.level == fp.pointer.notFound) return true; // reported
	if (led.level == 0) return scan.fail(entity, "L-Sema: the builtin block's analysis is the compiler's own, so builtin cannot be given a check", "give the check to a level above builtin, such as a backend or the level it was meant for");
	immutable name = scan.stringNamed(entity, arguments[1]);
	if (name == doir.core.strings.unnamed) return scan.fail(entity, "L-Sema: a check's name must fold without running anything, and this one does not", "name a declaration whose value is a string literal, as in `arity : compiler.byte_pointer = \"functionArity\"`");
	immutable ecrs.registry.EntityId[2] written = [led.declaration, scan.resolve(entity, arguments[1]).declaration];
	return scan.record(entity, Call.check, written[]) && fp.dynarray.pushBack(scan.tower.checks, Named([entity, ecrs.registry.invalidEntity], name, led.level));
}

private bool readBindPass(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments, BindingKind kind) {
	immutable isQuery = kind == BindingKind.query;
	if (arguments.length != 2) return scan.fail(entity, isQuery ? "Q-Library: bind_query takes the function and the name it binds" : "L-Bind: bind_pass takes the function and the name it binds", isQuery ? "write `compiler.levels.bind_query(function, name)`" : "write `compiler.levels.bind_pass(function, name)`");
	immutable function_ = scan.resolve(entity, arguments[0]);
	if (function_.declaration == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*scan.store, function_.declaration) || scan.isNamespace(function_.declaration))
		return scan.fail(entity, isQuery ? "Q-Library: bind_query binds a function, and this names none" : "L-Bind: bind_pass binds a function, and this names none", "pass a function declared with a body, as in `compiler.levels.bind_pass(forbid_recursion, name)`");
	immutable name = scan.stringNamed(entity, arguments[1]);
	if (name == doir.core.strings.unnamed) return scan.fail(entity, isQuery ? "Q-Library: a bound query's name must fold without running anything, and this one does not" : "L-Bind: a bound pass's name must fold without running anything, and this one does not", "name a declaration whose value is a string literal, as in `name : compiler.byte_pointer = \"forbidRecursion\"`");
	const text = doir.core.strings.text(*scan.strings, name);
	foreach (provided; providedNames)
		if (text == provided) return scan.fail(entity, "L-Bind: this name is a check or pass the compiler provides, so bind_pass cannot bind it", "choose a name the compiler does not provide, such as one prefixed with the library's own");
	foreach (ref other; fp.dynarray.slice(scan.tower.bound))
		if (other.name == name) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([other.site], "the name is first bound here")];
			return scan.fail(entity, "L-Bind: this name is already bound to another function", "bind each function under a name of its own", related[]);
		}
	foreach (ref other; fp.dynarray.slice(scan.tower.boundQueries))
		if (other.name == name) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([other.site], "the name is first bound here")];
			return scan.fail(entity, "Q-Library: this name is already bound to another query", "bind each function under a name of its own", related[]);
		}
	immutable ecrs.registry.EntityId[2] written = [function_.declaration, scan.resolve(entity, arguments[1]).declaration];
	auto targetList = isQuery ? &scan.tower.boundQueries : &scan.tower.bound;
	return scan.record(entity, isQuery ? Call.bindQuery : Call.bindPass, written[])
		&& fp.dynarray.pushBack(*targetList, Named([entity, function_.declaration], name, scan.levelContaining(function_.declaration), false));
}

private bool readBindFrontend(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 2)
		return scan.fail(entity, "I-Language: bind_frontend takes the lowering function and language name", "write `compiler.levels.bind_frontend(lower_fn, name)`");
	immutable lowerFn = scan.resolve(entity, arguments[0]);
	if (lowerFn.declaration == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*scan.store, lowerFn.declaration) || scan.isNamespace(lowerFn.declaration))
		return scan.fail(entity, "I-Language: bind_frontend requires a function declared with a body", "pass a comptime function taking `(source, len, target_block, insert_before)`");
	immutable name = scan.stringNamed(entity, arguments[1]);
	if (name == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, name).length == 0)
		return scan.fail(entity, "I-Language: frontend name must fold to a non-empty string literal", "name a declaration whose value is a string literal, as in `lang : compiler.byte_pointer = \"mini\"`");
	foreach (ref other; fp.dynarray.slice(scan.tower.frontends))
		if (other.name == name) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([other.site], "the frontend is first registered here")];
			return scan.fail(entity, "I-Language: this language name is already bound to another frontend", "choose a unique language name for each frontend", related[]);
		}
	immutable ecrs.registry.EntityId[2] written = [lowerFn.declaration, scan.resolve(entity, arguments[1]).declaration];
	return scan.record(entity, Call.bindFrontend, written[])
		&& fp.dynarray.pushBack(scan.tower.frontends, FrontendBinding([entity, lowerFn.declaration, ecrs.registry.invalidEntity], name, doir.core.strings.unnamed, scan.levelContaining(lowerFn.declaration), false, false));
}

private bool readBindPegFrontend(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 3)
		return scan.fail(entity, "I-Language: bind_peg_frontend takes language name, PEG grammar source, and lowering function", "write `compiler.levels.bind_peg_frontend(name, grammar, lower_fn)`");
	immutable name = scan.stringNamed(entity, arguments[0]);
	if (name == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, name).length == 0)
		return scan.fail(entity, "I-Language: frontend name must fold to a non-empty string literal", "pass a string-literal declaration for the language name");
	immutable pegDecl = scan.resolve(entity, arguments[1]);
	immutable pegText = scan.stringNamed(entity, arguments[1]);
	if (pegText == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, pegText).length == 0)
		return scan.fail(entity, "I-Language: PEG grammar source must fold to a non-empty string literal", "bind the PEG grammar to a raw string literal constant");
	immutable lowerFn = scan.resolve(entity, arguments[2]);
	if (lowerFn.declaration == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*scan.store, lowerFn.declaration) || scan.isNamespace(lowerFn.declaration))
		return scan.fail(entity, "I-Language: bind_peg_frontend requires a CST lowering function with a body", "pass a function taking `(cst_root, target_block, insert_before)`");
	foreach (ref other; fp.dynarray.slice(scan.tower.frontends))
		if (other.name == name) {
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([other.site], "the frontend is first registered here")];
			return scan.fail(entity, "I-Language: this language name is already bound to another frontend", "choose a unique language name for each frontend", related[]);
		}
	immutable ecrs.registry.EntityId[3] written = [scan.resolve(entity, arguments[0]).declaration, pegDecl.declaration, lowerFn.declaration];
	return scan.record(entity, Call.bindPegFrontend, written[])
		&& fp.dynarray.pushBack(scan.tower.frontends, FrontendBinding([entity, lowerFn.declaration, pegDecl.declaration], name, pegText, scan.levelContaining(lowerFn.declaration), true, false));
}

private bool readBindFrontendExtension(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 2)
		return scan.fail(entity, "I-Language: bind_frontend_extension takes a file extension and a frontend name", "write `compiler.levels.bind_frontend_extension(ext, name)`");
	immutable ext = scan.stringNamed(entity, arguments[0]);
	immutable lang = scan.stringNamed(entity, arguments[1]);
	if (ext == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, ext).length == 0)
		return scan.fail(entity, "I-Language: file extension must fold to a non-empty string literal", "bind an extension string such as `\".doirp\"`");
	if (lang == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, lang).length == 0)
		return scan.fail(entity, "I-Language: frontend name must fold to a non-empty string literal", "pass the registered frontend name");
	immutable ecrs.registry.EntityId[2] written = [scan.resolve(entity, arguments[0]).declaration, scan.resolve(entity, arguments[1]).declaration];
	return scan.record(entity, Call.bindFrontendExtension, written[])
		&& fp.dynarray.pushBack(scan.tower.frontendExtensions, ExtensionBinding([entity], ext, lang, scan.levelContaining(entity)));
}

private bool readBindFrontendFormatter(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (arguments.length != 2)
		return scan.fail(entity, "I-Language: bind_frontend_formatter takes a frontend name and formatter function", "write `compiler.levels.bind_frontend_formatter(name, format_fn)`");
	immutable lang = scan.stringNamed(entity, arguments[0]);
	if (lang == doir.core.strings.unnamed || doir.core.strings.text(*scan.strings, lang).length == 0)
		return scan.fail(entity, "I-Language: frontend name must fold to a non-empty string literal", "pass the registered frontend name");
	immutable formatFn = scan.resolve(entity, arguments[1]);
	if (formatFn.declaration == ecrs.registry.invalidEntity || !doir.core.evaluation.hasBody(*scan.store, formatFn.declaration) || scan.isNamespace(formatFn.declaration))
		return scan.fail(entity, "I-Language: bind_frontend_formatter requires a formatter function with a body", "pass a comptime function taking `(cst_root)`");
	immutable ecrs.registry.EntityId[2] written = [scan.resolve(entity, arguments[0]).declaration, formatFn.declaration];
	return scan.record(entity, Call.bindFrontendFormatter, written[])
		&& fp.dynarray.pushBack(scan.tower.frontendFormatters, FormatterBinding([entity, formatFn.declaration], lang, scan.levelContaining(formatFn.declaration)));
}

private bool readBundle(ref Scan scan, ecrs.registry.EntityId entity, const(doir.core.strings.StringId)[] arguments) {
	if (scan.tower.bundled) {
		immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([scan.tower.bundleSite], "first bundle declared here")];
		return scan.fail(entity, "O-Bundle: a build declares at most one bundle", "keep one compiler.levels.bundle call per build", related[]);
	}
	if (arguments.length < 3)
		return scan.fail(entity, "O-Bundle: a bundle needs at least two target slices, since a single target is already the host of its own file", "pass the bundle level and at least two target levels, as in `compiler.levels.bundle(universal, a, b)`");
	immutable from = scan.levelNamed(entity, arguments[0]);
	if (from.level == fp.pointer.notFound) return true; // reported
	if (from.level == 0)
		return scan.fail(entity, "O-Bundle: compiler.levels.builtin cannot be a bundle writer level", "make a namespace level with `compiler_impl.write_bundle` and pass it as the first argument");
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) recorded;
	scope(exit) fp.dynarray.free(recorded);
	if (!fp.dynarray.pushBack(recorded, from.declaration)) return false;
	foreach (argName; arguments[1 .. $]) {
		immutable slice = scan.levelNamed(entity, argName);
		if (slice.level == fp.pointer.notFound) return true; // reported
		foreach (earlier; fp.dynarray.slice(scan.tower.bundleSlices)) {
			if (earlier == slice.level)
				return scan.fail(entity, "O-Bundle: the same target cannot appear twice in one bundle", "list each target slice once");
		}
		if (!fp.dynarray.pushBack(scan.tower.bundleSlices, slice.level) || !fp.dynarray.pushBack(recorded, slice.declaration))
			return false;
	}
	scan.tower.bundled = true;
	scan.tower.bundleLevel = from.level;
	scan.tower.bundleSite = entity;
	return scan.record(entity, Call.bundle, fp.dynarray.slice(recorded));
}

// Follows an import at level scope whose path is bound to a string literal, reporting each tower call in the file it names (L-Scan, I-Import).
private bool readImport(ref Scan scan, ecrs.registry.EntityId entity) {
	auto call = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*scan.store, entity);
	if (call is null || doir.core.strings.text(*scan.strings, call.name) != "std.import") return true;
	auto arguments = scan.argumentsOf(entity);
	if (arguments.length != 1) return true;
	immutable path = scan.stringNamed(entity, arguments[0]);
	if (path == doir.core.strings.unnamed) return true;
	return scan.importMakesNoLevel(entity, doir.core.strings.text(*scan.strings, path));
}

private bool hasTowerCallOutsideComments(const(char)[] text, const(char)[] needle) {
	size_t lineStart = 0;
	while (lineStart < text.length) {
		size_t lineEnd = lineStart;
		bool inString = false;
		bool escaped = false;
		size_t codeEnd = text.length;
		while (lineEnd < text.length && text[lineEnd] != '\n') {
			immutable character = text[lineEnd];
			if (codeEnd == text.length) {
				if (inString) {
					if (escaped) escaped = false;
					else if (character == '\\') escaped = true;
					else if (character == '"') inString = false;
				} else if (character == '"') {
					inString = true;
				} else if (character == '/' && lineEnd + 1 < text.length && text[lineEnd + 1] == '/') {
					codeEnd = lineEnd;
				}
			}
			++lineEnd;
		}
		const code = text[lineStart .. (codeEnd < lineEnd ? codeEnd : lineEnd)];
		if (fp.string.find(code, needle) != fp.pointer.notFound) return true;
		lineStart = lineEnd + 1;
	}
	return false;
}

private bool importMakesNoLevel(ref Scan scan, ecrs.registry.EntityId site, const(char)[] path) {
	auto file = doir.core.evaluation.fileOf(*scan.evaluation, scan.rootOf(site));
	if (file is null) return true;
	auto full = relativeTo(fp.string.slice(file.path), path);
	if (full.isNull) return false;
	scope(exit) fp.string.free(full);
	auto read = scan.evaluation.readFile(fp.string.slice(full));
	if (read.isNull) return true; // the import reports it
	scope(exit) fp.string.free(read.get);
	const text = fp.string.slice(read.get);
	foreach (i, name; callNames) {
		if (i == 0 || i == Call.bindPass || i == Call.bindQuery || i == Call.bindFrontend || i == Call.bindPegFrontend || i == Call.bindFrontendExtension || i == Call.bindFrontendFormatter || !hasTowerCallOutsideComments(text, name)) continue;
		return scan.fail(site, "L-Scan: an imported file arrives finished, so the tower call in it cannot shape this build's tower", "paste the file with compiler.paste_file instead, or move the call into a file the build names");
	}
	return true;
}

private ecrs.registry.EntityId rootOf(ref Scan scan, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. 4096) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at);
		if (parent is null) return at;
		at = parent.parent;
	}
	return at;
}

// The level a declaration belongs to: the innermost level enclosing it (LevelOf).
private size_t levelContaining(ref Scan scan, ecrs.registry.EntityId entity) {
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. 4096) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at);
		if (parent is null) break;
		at = parent.parent;
		immutable level = levelOfRoot(*scan.tower, at);
		if (level != fp.pointer.notFound) return level;
	}
	return levelOfRoot(*scan.tower, at);
}

// The level `name`, written at `site`, leads to through declarations whose values are make, this_file or lower_to calls; reports why when it leads to none.
private Led levelNamed(ref Scan scan, ecrs.registry.EntityId site, doir.core.strings.StringId name) {
	if (doir.core.strings.text(*scan.strings, name) == "compiler.levels.builtin") return Led(0, scan.findPath(scan.builtin, "compiler.levels.builtin").declaration);
	auto led = scan.resolve(site, name);
	if (led.twice) return Led.init;
	// bounded: each step follows a declaration; a chain longer than the levels is a cycle of names
	foreach (step; 0 .. 64) {
		if (led.declaration == ecrs.registry.invalidEntity) break;
		immutable call = scan.callOf(led.declaration);
		if (call == Call.make) {
			auto arguments = scan.argumentsOf(led.declaration);
			if (arguments.length != 1) break;
			auto made = scan.resolve(led.declaration, arguments[0]);
			immutable level = made.declaration == ecrs.registry.invalidEntity ? fp.pointer.notFound : levelOfRoot(*scan.tower, made.declaration);
			if (level == fp.pointer.notFound) return Led.init; // the make reports it
			return Led(level, led.declaration);
		}
		if (call == Call.thisFile) return Led(levelOfRoot(*scan.tower, scan.rootOf(led.declaration)), led.declaration);
		if (call == Call.lowerTo) {
			auto arguments = scan.argumentsOf(led.declaration);
			if (arguments.length != 3) break;
			if (doir.core.strings.text(*scan.strings, arguments[0]) == "compiler.levels.builtin") return Led(0, scan.findPath(scan.builtin, "compiler.levels.builtin").declaration);
			led = scan.resolve(led.declaration, arguments[0]);
			continue;
		}
		auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*scan.store, led.declaration);
		auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*scan.store, led.declaration);
		if (value is null && target is null) break;
		led = scan.resolve(led.declaration, value !is null ? value.name : target.name);
	}
	if (led.twice) return Led.init;
	if (led.declaration == ecrs.registry.invalidEntity) {
		cast(void) scan.fail(site, "L-Scan: this names nothing the scan can find, so it cannot tell which level it means", "name a level made at level scope with compiler.levels.make or this_file, in one of the build's files"); // `refused` says if it failed
		return Led.init;
	}
	immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([led.declaration], "its value is not a make, this_file or lower_to call the scan can read")];
	cast(void) scan.fail(site, "L-Scan: this names no level, so the scan cannot tell which level it means", "name a declaration whose value is compiler.levels.make, this_file or lower_to spelled out, not a wrapper, an alias of one, or another call", related[]); // `refused` says if it failed
	return Led.init;
}

// The bytes of the string literal `name`, written at `site`, leads to, or `unnamed`.
private doir.core.strings.StringId stringNamed(ref Scan scan, ecrs.registry.EntityId site, doir.core.strings.StringId name) {
	auto led = scan.resolve(site, name);
	foreach (step; 0 .. 64) {
		if (led.declaration == ecrs.registry.invalidEntity) return doir.core.strings.unnamed;
		auto constant = ecrs.context.findComponent!(doir.core.components.ast.ConstantVal)(*scan.store, led.declaration);
		if (constant !is null) return constant.kind == doir.core.components.ast.ConstantVal.Kind.bytes ? constant.bytesValue : doir.core.strings.unnamed;
		auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*scan.store, led.declaration);
		if (value is null) return doir.core.strings.unnamed;
		led = scan.resolve(led.declaration, value.name);
	}
	return doir.core.strings.unnamed;
}

// Resolves the dotted `name` written at `site` by name alone: outward through enclosing blocks, then across the files' roots, ignoring levels (L-Scan).
private Led resolve(ref Scan scan, ecrs.registry.EntityId site, doir.core.strings.StringId name) {
	// `find` interns nothing, so the text stays where it is while the path is searched.
	const path = doir.core.strings.text(*scan.strings, name);
	if (path.length == 0) return Led.init;
	ecrs.registry.EntityId at = site;
	foreach (climb; 0 .. 4096) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at);
		if (parent is null) break;
		at = parent.parent;
		if (ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at) is null) break; // a root: searched with the others below
		// A declaration's own name does not name it in its value: `minimal : level = make(minimal)` makes the namespace.
		auto found = scan.findPath(at, path, site);
		if (found.declaration != ecrs.registry.invalidEntity || found.twice) return found;
	}
	Led led;
	ecrs.registry.EntityId first = ecrs.registry.invalidEntity;
	foreach (root; scan.files) {
		auto found = scan.findPath(root, path);
		if (found.twice) return found;
		if (found.declaration == ecrs.registry.invalidEntity) continue;
		if (first != ecrs.registry.invalidEntity && found.declaration != first) {
			immutable doir.core.diagnostics.Related[2] related = [doir.core.diagnostics.Related([first], "found here"), doir.core.diagnostics.Related([found.declaration], "and here")];
			cast(void) scan.fail(site, "L-Scan: the scan finds this name in two files, and a name it finds twice is an error, not a choice", "rename one of the declarations, or name it through a namespace only one file declares", related[]); // `refused` says if it failed
			led.twice = true;
			return led;
		}
		first = found.declaration;
	}
	led.declaration = first;
	return led;
}

// The declaration the dotted `path` names from `block`, through namespaces of the same name merged (R-Merge).
private Led findPath(ref Scan scan, ecrs.registry.EntityId block, const(char)[] path, ecrs.registry.EntityId skipping = ecrs.registry.invalidEntity) {
	size_t dot = 0;
	while (dot < path.length && path[dot] != '.') ++dot;
	immutable segment = doir.core.strings.find(*scan.strings, path[0 .. dot]);
	if (segment == doir.core.strings.unnamed) return Led.init;
	Led led;
	foreach (child; scan.childrenOf(block)) {
		if (scan.nameOf(child) != segment || child == skipping) continue;
		if (dot == path.length) {
			if (led.declaration == ecrs.registry.invalidEntity) led.declaration = child;
			continue;
		}
		if (!scan.isNamespace(child)) continue;
		auto inner = scan.findPath(child, path[dot + 1 .. $]);
		if (inner.twice) return inner;
		if (inner.declaration != ecrs.registry.invalidEntity && led.declaration == ecrs.registry.invalidEntity) led.declaration = inner.declaration;
	}
	return led;
}

// `block` and every namespace of the same name beside it, which merge with it (R-Merge), into `buffer`.
private const(ecrs.registry.EntityId)[] mergedWith(ref Scan scan, ecrs.registry.EntityId block, ref ecrs.registry.EntityId[16] buffer) {
	buffer[0] = block;
	size_t count = 1;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, block);
	immutable name = scan.nameOf(block);
	if (parent is null || !scan.isNamespace(block) || name == doir.core.strings.unnamed) return buffer[0 .. 1];
	foreach (other; scan.childrenOf(parent.parent))
		if (other != block && count < buffer.length && scan.nameOf(other) == name && scan.isNamespace(other)) buffer[count++] = other;
	return buffer[0 .. count];
}

// --- finishing ---

private enum PasteRole : ubyte { operatingSystem, format, abi }

// What a file pasted by the paste call `paste` into `block` is: an operating system declares `std.os`, a format `object`, an ABI `compiler_impl.prologue` (`OS-Target`, `O-Format`).
private bool pastedDeclares(ref Scan scan, ecrs.registry.EntityId block, ecrs.registry.EntityId paste, PasteRole role) {
	const pasted = ecrs.context.findComponent!(doir.core.components.semantics.Pasted)(*scan.store, paste);
	if (pasted is null) return false;
	immutable wanted = doir.core.strings.find(*scan.strings, role == PasteRole.operatingSystem ? "std" : role == PasteRole.format ? "object" : "compiler_impl");
	immutable nested = doir.core.strings.find(*scan.strings, role == PasteRole.operatingSystem ? "os" : "prologue");
	foreach (child; scan.childrenOf(block)) {
		const from = ecrs.context.findComponent!(doir.core.components.semantics.PastedFrom)(*scan.store, child);
		if (from is null || from.root != pasted.root || scan.nameOf(child) != wanted || !scan.isNamespace(child)) continue;
		if (role == PasteRole.format) return true;
		foreach (inner; scan.childrenOf(child))
			if (scan.nameOf(inner) == nested && (role != PasteRole.operatingSystem || scan.isNamespace(inner))) return true;
	}
	return false;
}

// A target pastes at most one operating system, one format, and one ABI (`OS-Target`).
private bool pastes(ref Scan scan) {
	foreach (ref level; fp.dynarray.slice(scan.tower.levels)) {
		if (level.kind != LevelKind.namespace) continue;
		foreach (role; [PasteRole.operatingSystem, PasteRole.format, PasteRole.abi]) {
			ecrs.registry.EntityId first = ecrs.registry.invalidEntity;
			foreach (child; scan.childrenOf(level.root)) {
				if (!scan.pastedDeclares(level.root, child, role)) continue;
				if (first == ecrs.registry.invalidEntity) {
					first = child;
					continue;
				}
				const firstLabel = role == PasteRole.operatingSystem ? "the first operating system is pasted here"
					: role == PasteRole.format ? "the first format is pasted here" : "the first ABI is pasted here";
				const message = role == PasteRole.operatingSystem
					? "OS-Target: this backend pastes a second operating system, and a target has one, so every std.os name would be defined twice"
					: role == PasteRole.format
						? "OS-Target: this backend pastes a second executable format, and a target has one, so every object name would be defined twice"
						: "OS-Target: this backend pastes a second calling-convention ABI, and a target has one, so every compiler_impl hook would be defined twice";
				const doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([first], firstLabel)];
				if (!scan.fail(child, message, "paste one per backend, and make another backend namespace for the other", related[])) return false;
				break;
			}
		}
	}
	return true;
}

private bool hasEdge(ref Scan scan, size_t from, size_t to) {
	foreach (ref edge; fp.dynarray.slice(scan.tower.edges))
		if (edge.from == from && edge.to == to) return true;
	return false;
}

// The levels beneath `index` over the edges so far, a bit per index; a cycle stops at what it has seen.
private ulong reach(ref Scan scan, size_t index) {
	ulong seen = 0, frontier = 1UL << index;
	foreach (round; 0 .. fp.dynarray.size(scan.tower.levels)) {
		ulong next = 0;
		foreach (ref edge; fp.dynarray.slice(scan.tower.edges))
			if ((frontier & (1UL << edge.from)) && !(seen & (1UL << edge.to))) next |= 1UL << edge.to;
		if (next == 0) break;
		seen |= next;
		frontier = next;
	}
	return seen;
}

// The levels holding a declaration named `segment` at their root, the builtin block included, through an index made on first use.
private ulong holders(ref Scan scan, doir.core.strings.StringId segment) {
	if (scan.holding.isNull && !scan.indexHolders()) return scan.holdersByWalking(segment);
	auto found = fp.hashtable.find(ByHoldingName(), scan.holding, segment);
	return found is null ? 0 : found.levels;
}

// Indexes the names each level declares at its root; false on refusal, leaving no index.
private bool indexHolders(ref Scan scan) {
	auto made = fp.hashtable.create!Holding();
	if (made.isNull) return false;
	foreach (i, ref level; fp.dynarray.slice(scan.tower.levels))
		foreach (child; scan.childrenOf(level.root)) {
			immutable name = scan.nameOf(child);
			if (name == doir.core.strings.unnamed) continue;
			auto slot = fp.hashtable.find(ByHoldingName(), made, name);
			if (slot is null) slot = fp.hashtable.insert(ByHoldingName(), made, Holding(name, 0));
			if (slot is null) {
				fp.hashtable.free(made);
				return false;
			}
			slot.levels |= 1UL << i;
		}
	scan.holding = made;
	return true;
}

private ulong holdersByWalking(ref Scan scan, doir.core.strings.StringId segment) {
	ulong found = 0;
	foreach (i, ref level; fp.dynarray.slice(scan.tower.levels))
		foreach (child; scan.childrenOf(level.root))
			if (scan.nameOf(child) == segment) {
				found |= 1UL << i;
				break;
			}
	return found;
}

// Indexes child names of a large block (`>= 32` children) into `scan.blockNames` on first lookup; false on refusal.
private bool indexLargeBlock(ref Scan scan, ecrs.registry.EntityId block, const(ecrs.registry.EntityId)[] children) {
	if (scan.indexedBlocks.isNull) {
		scan.indexedBlocks = fp.hashtable.create!(ecrs.registry.EntityId)();
		if (scan.indexedBlocks.isNull) return false;
	}
	if (scan.blockNames.isNull) {
		scan.blockNames = fp.hashtable.create!BlockNameSlot();
		if (scan.blockNames.isNull) return false;
	}
	foreach (child; children) {
		immutable name = scan.nameOf(child);
		if (name == doir.core.strings.unnamed) continue;
		immutable key = BlockNameKey(block, name);
		if (auto slot = fp.hashtable.find(ByBlockNameKey(), scan.blockNames, key)) {
			++slot.count;
		} else if (fp.hashtable.insert(ByBlockNameKey(), scan.blockNames, BlockNameSlot(key, child, 1)) is null) {
			return false;
		}
	}
	return fp.hashtable.insert(ByEntityId(), scan.indexedBlocks, block) !is null;
}

private bool blockDeclaresOther(ref Scan scan, ecrs.registry.EntityId block, doir.core.strings.StringId segment, ecrs.registry.EntityId excluding) {
	const children = scan.childrenOf(block);
	if (children.length < 32) {
		foreach (child; children)
			if (scan.nameOf(child) == segment && child != excluding) return true;
		return false;
	}
	if (scan.indexedBlocks.isNull || fp.hashtable.find(ByEntityId(), scan.indexedBlocks, block) is null) {
		if (!scan.indexLargeBlock(block, children)) {
			foreach (child; children)
				if (scan.nameOf(child) == segment && child != excluding) return true;
			return false;
		}
	}
	const found = fp.hashtable.find(ByBlockNameKey(), scan.blockNames, BlockNameKey(block, segment));
	return found !is null && (found.count > 1 || found.firstEntity != excluding);
}

// Whether `segment` is declared in a block enclosing `entity` inside its level, so naming it leaves the level for nothing.
private bool declaredWithin(ref Scan scan, ecrs.registry.EntityId entity, size_t level, doir.core.strings.StringId segment) {
	ecrs.registry.EntityId at = entity;
	immutable levelRoot = scan.tower.levels[level].root;
	foreach (climb; 0 .. 4096) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at);
		if (parent is null) return false;
		at = parent.parent;
		if (levelOfRoot(*scan.tower, at) != fp.pointer.notFound && at != levelRoot) return false;
		if (at == levelRoot && (scan.holders(segment) & (1UL << level)) == 0) return false;
		ecrs.registry.EntityId[16] merged;
		foreach (block; scan.mergedWith(at, merged))
			if (scan.blockDeclaresOther(block, segment, entity)) return true;
		if (at == levelRoot) return false;
	}
	return false;
}

// The first segment of the dotted name `name`, interned, or `unnamed`.
private doir.core.strings.StringId firstSegment(ref Scan scan, doir.core.strings.StringId name) {
	const text = doir.core.strings.text(*scan.strings, name);
	size_t dot = 0;
	while (dot < text.length && text[dot] != '.') ++dot;
	return doir.core.strings.find(*scan.strings, text[0 .. dot]);
}

// Each name `entity` writes, by its lookups, other than the arguments of a tower call.
private void namesOf(ref Scan scan, ecrs.registry.EntityId entity, ref doir.core.strings.StringId[8] buffer, ref size_t count, ref const(doir.core.strings.StringId)[] arguments) {
	count = 0;
	arguments = null;
	if (auto type = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*scan.store, entity)) buffer[count++] = type.name;
	if (auto returned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*scan.store, entity)) buffer[count++] = returned.name;
	if (auto target = ecrs.context.findComponent!(doir.core.components.ast.LookupAlias)(*scan.store, entity)) buffer[count++] = target.name;
	if (auto value = ecrs.context.findComponent!(doir.core.components.ast.LookupValue)(*scan.store, entity)) buffer[count++] = value.name;
	if (auto callee = ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*scan.store, entity)) {
		buffer[count++] = callee.name;
		if (scan.callOf(entity) == Call.none) arguments = scan.argumentsOf(entity);
	}
	if (auto inputs = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionInputs)(*scan.store, entity))
		if (ecrs.context.findComponent!(doir.core.components.ast.LookupCall)(*scan.store, entity) is null) arguments = fp.dynarray.slice(inputs.names);
}

// Appends each name each entity of level `index` writes, outside a tower call's arguments, to `uses`, not descending into levels nested in it.
// bounded: the nesting of the level's blocks
private bool usesIn(ref Scan scan, size_t index, ecrs.registry.EntityId block, ref fp.dynarray.DynamicArray!Use uses) {
	foreach (entity; scan.childrenOf(block)) {
		if (levelOfRoot(*scan.tower, entity) != fp.pointer.notFound) continue;
		if (ecrs.context.hasComponent!(doir.core.components.ast.LanguageBlock)(*scan.store, entity)) {
			immutable stdName = doir.core.strings.find(*scan.strings, "std");
			if (stdName != doir.core.strings.unnamed && !fp.dynarray.pushBack(uses, Use([entity], stdName))) return false;
		}
		doir.core.strings.StringId[8] buffer;
		size_t count;
		const(doir.core.strings.StringId)[] arguments;
		scan.namesOf(entity, buffer, count, arguments);
		foreach (name; buffer[0 .. count])
			if (!fp.dynarray.pushBack(uses, Use([entity], name))) return false;
		foreach (name; arguments)
			if (!fp.dynarray.pushBack(uses, Use([entity], name))) return false;
		if (!scan.usesInType(entity, uses)) return false;
		if (ecrs.context.hasComponent!(doir.core.components.ast.Block)(*scan.store, entity) && !scan.usesIn(index, entity, uses)) return false;
	}
	return true;
}

// The parameters and return of a function type written in place hold names too.
private bool usesInType(ref Scan scan, ecrs.registry.EntityId entity, ref fp.dynarray.DynamicArray!Use uses) {
	auto type = ecrs.context.findComponent!(doir.core.components.ast.TypeOf)(*scan.store, entity);
	if (type is null) return true;
	const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, type.type);
	if (parent is null || parent.parent != entity) return true;
	if (auto returned = ecrs.context.findComponent!(doir.core.components.ast.LookupFunctionReturn)(*scan.store, type.type))
		if (!fp.dynarray.pushBack(uses, Use([type.type], returned.name))) return false;
	auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*scan.store, type.type);
	if (inputs is null) return true;
	foreach (parameter; fp.dynarray.slice(inputs.related))
		if (auto written = ecrs.context.findComponent!(doir.core.components.ast.LookupTypeOf)(*scan.store, parameter))
			if (!fp.dynarray.pushBack(uses, Use([parameter], written.name))) return false;
	return true;
}

// One mask per distinct external holder bitmask, keeping the first use for diagnostics.
private bool holdersOfUses(ref Scan scan, size_t index, const(Use)[] uses, ref fp.dynarray.DynamicArray!Use reached, ref fp.dynarray.DynamicArray!ulong masks) {
	foreach (ref use; uses) {
		immutable segment = scan.firstSegment(use.name);
		if (segment == doir.core.strings.unnamed) continue;
		immutable holding = scan.holders(segment) & ~(1UL << index);
		if (holding == 0 || scan.declaredWithin(use.entity, index, segment) || scan.isParameterOf(index, segment)) continue;
		bool alreadyRecorded = false;
		foreach (existing; fp.dynarray.slice(masks)) {
			if (existing == holding) {
				alreadyRecorded = true;
				break;
			}
		}
		if (alreadyRecorded) continue;
		if (!fp.dynarray.pushBack(reached, use) || !fp.dynarray.pushBack(masks, holding)) return false;
	}
	return true;
}

private bool implicitEdges(ref Scan scan) {
	immutable count = fp.dynarray.size(scan.tower.levels);
	ulong[64] belowOf;
	ulong[64] ambiguity;
	ecrs.registry.EntityId[64] ambiguityAt;
	// What each level's uses reach is fixed; only the levels beneath each holder change from round to round.
	fp.dynarray.DynamicArray!Use[64] reached;
	fp.dynarray.DynamicArray!ulong[64] masks;
	scope(exit) foreach (i; 0 .. 64) {
		fp.dynarray.free(reached[i]);
		fp.dynarray.free(masks[i]);
	}
	foreach (i; 1 .. count) {
		if (scan.tower.levels[i].explicitEdges) continue;
		fp.dynarray.DynamicArray!Use uses;
		scope(exit) fp.dynarray.free(uses);
		if (!scan.usesIn(i, scan.tower.levels[i].root, uses) || !scan.holdersOfUses(i, fp.dynarray.slice(uses), reached[i], masks[i])) return false;
	}
	// Each round recomputes every implicit edge with the levels beneath each holder as the previous round left them, until nothing changes.
	foreach (round; 0 .. count + 1) {
		foreach (i; 0 .. count) belowOf[i] = scan.reach(i);
		bool changed = false;
		foreach (i; 1 .. count) {
			ambiguity[i] = 0;
			if (scan.tower.levels[i].explicitEdges) continue;
			ulong found = 0;
			foreach (use, holding; fp.dynarray.slice(masks[i])) {
				// A holder beneath another holder is reached through it.
				ulong top = holding;
				foreach (j; 0 .. count)
					if (holding & (1UL << j)) top &= ~belowOf[j];
				if ((top & (top - 1)) != 0 && ambiguity[i] == 0) {
					ambiguity[i] = top;
					ambiguityAt[i] = reached[i][use].entity;
				}
				found |= top;
			}
			found &= ~1UL; // builtin only when nothing else is named
			foreach (j; 0 .. count) {
				immutable wanted = j == 0 ? found == 0 : (found & (1UL << j)) != 0;
				if (wanted == scan.hasEdge(i, j)) continue;
				changed = true;
				if (wanted) {
					if (!fp.dynarray.pushBack(scan.tower.edges, Edge([ecrs.registry.invalidEntity, ecrs.registry.invalidEntity], i, j, false))) return false;
				} else scan.removeEdge(i, j);
			}
		}
		if (!changed) break;
	}
	foreach (i; 1 .. count) {
		if (ambiguity[i] == 0) continue;
		doir.core.diagnostics.Related[2] related;
		size_t answering = 0;
		foreach (j; 0 .. count)
			if ((ambiguity[i] & (1UL << j)) && answering < 2) related[answering++] = doir.core.diagnostics.Related([scan.tower.levels[j].site != ecrs.registry.invalidEntity ? scan.tower.levels[j].site : scan.tower.levels[j].root], "this level answers the name");
		if (!scan.fail(ambiguityAt[i], "L-Scan: two levels both answer this name, so the level it is written in has no one implicit edge", "write this level's edges explicitly with compiler.levels.lower_to, or name the level through a namespace only one answers", related[0 .. answering])) return false;
	}
	return true;
}

private void removeEdge(ref Scan scan, size_t from, size_t to) {
	foreach (i, ref edge; fp.dynarray.slice(scan.tower.edges))
		if (!edge.explicit && edge.from == from && edge.to == to) {
			fp.dynarray.swapRemove(scan.tower.edges, i);
			return;
		}
}

private bool cycles(ref Scan scan) {
	foreach (i, ref level; fp.dynarray.slice(scan.tower.levels)) {
		if (!(scan.reach(i) & (1UL << i))) continue;
		doir.core.diagnostics.Related[8] related;
		size_t named = 0;
		foreach (j, ref other; fp.dynarray.slice(scan.tower.levels))
			if ((scan.reach(j) & (1UL << j)) && (scan.reach(i) & (1UL << j)) && (scan.reach(j) & (1UL << i)) && named < related.length)
				related[named++] = doir.core.diagnostics.Related([other.site != ecrs.registry.invalidEntity ? other.site : other.root], "this level is on the cycle");
		ecrs.registry.EntityId at = level.site != ecrs.registry.invalidEntity ? level.site : level.root;
		foreach (ref edge; fp.dynarray.slice(scan.tower.edges))
			if (edge.explicit && edge.from == i && (scan.reach(edge.to) & (1UL << i))) at = edge.site;
		return scan.fail(at, "L-Scan: the tower's edges form a cycle, so no level on it is below the others", "remove one of the edges on the cycle; a tower lowers each level onto levels strictly below it", related[0 .. named]);
	}
	return true;
}

private bool ranks(ref Scan scan) {
	immutable count = fp.dynarray.size(scan.tower.levels);
	foreach (i; 0 .. count) scan.tower.levels[i].below = scan.reach(i);
	// Longest path to builtin: relax each edge as often as there are levels.
	foreach (i; 0 .. count) scan.tower.levels[i].rank = 0;
	foreach (round; 0 .. count)
		foreach (ref edge; fp.dynarray.slice(scan.tower.edges))
			if (scan.tower.levels[edge.from].rank < scan.tower.levels[edge.to].rank + 1) scan.tower.levels[edge.from].rank = cast(ushort)(scan.tower.levels[edge.to].rank + 1);
	return true;
}

// Each level has one way down to each target (L-Lower).
private bool waysDown(ref Scan scan) {
	foreach (i, ref level; fp.dynarray.slice(scan.tower.levels)) {
		if (!level.explicitEdges) continue;
		foreach (target; fp.dynarray.slice(scan.tower.targets)) {
			if (target == i) continue;
			ecrs.registry.EntityId first = ecrs.registry.invalidEntity;
			foreach (ref edge; fp.dynarray.slice(scan.tower.edges)) {
				if (!edge.explicit || edge.from != i || (edge.to != target && !(scan.tower.levels[edge.to].below & (1UL << target)))) continue;
				if (first == ecrs.registry.invalidEntity) {
					first = edge.site;
					continue;
				}
				immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([first], "this edge reaches the same target")];
				if (!scan.fail(edge.site, "L-Lower: two of this level's edges reach the same target, so it has two ways down to it", "keep one edge per target; lower through the intermediate level or straight onto the target, not both", related[])) return false;
				break;
			}
		}
	}
	return true;
}

// A level whose edges are written out names nothing above or beside it (L-Mono).
private bool upward(ref Scan scan) {
	foreach (i, ref level; fp.dynarray.slice(scan.tower.levels)) {
		if (i == 0 || !level.explicitEdges || level.kind == LevelKind.defaultBackend) continue;
		immutable visible = level.below | 1UL;
		fp.dynarray.DynamicArray!Use uses;
		scope(exit) fp.dynarray.free(uses);
		if (!scan.usesIn(i, level.root, uses)) return false;
		foreach (ref use; fp.dynarray.slice(uses)) {
			immutable segment = scan.firstSegment(use.name);
			if (segment == doir.core.strings.unnamed) continue;
			// Most names are held by a level beneath this one; one this level holds too counts only if its whole path resolves here.
			immutable holding = scan.holders(segment), others = holding & ~(1UL << i);
			if (others == 0 || (others & visible) != 0 || scan.declaredWithinPath(use.entity, i, use.name) || scan.isParameterOf(i, segment)) continue;
			return scan.fail(use.entity, "L-Mono: this level's edges are written out and none reaches the level this names, so it cannot name it", "name only what this level or the levels beneath it declare, or add an edge onto the level it names");
		}
	}
	return true;
}

// Indexes every function-type parameter name per level once using `FunctionInputs` storage instead of scanning every entity in the store.
private bool indexParamHolders(ref Scan scan) {
	auto made = fp.hashtable.create!Holding();
	if (made.isNull) return false;
	immutable inputsId = ecrs.registry.componentId!(doir.core.components.ast.FunctionInputs)();
	const storage = inputsId == fp.pointer.notFound ? null : ecrs.context.getStorage(cast(const) *scan.store, inputsId);
	if (storage !is null) {
		foreach (owner; ecrs.storage.slotOwnersOf(*storage)) {
			if (owner == ecrs.registry.invalidEntity) continue;
			const inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*scan.store, owner);
			if (inputs is null) continue;
			foreach (parameter; fp.dynarray.slice(inputs.related)) {
				immutable paramName = scan.nameOf(parameter);
				if (paramName == doir.core.strings.unnamed) continue;
				const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, parameter);
				if (parent is null || parent.parent != owner) continue;
				immutable lvl = scan.levelContaining(parameter);
				if (lvl == fp.pointer.notFound || lvl >= 64) continue;
				auto slot = fp.hashtable.find(ByHoldingName(), made, paramName);
				if (slot is null) slot = fp.hashtable.insert(ByHoldingName(), made, Holding(paramName, 0));
				if (slot is null) {
					fp.hashtable.free(made);
					return false;
				}
				slot.levels |= 1UL << lvl;
			}
		}
	}
	scan.paramHolding = made;
	scan.paramHoldingReady = true;
	return true;
}

private bool isParameterByWalking(ref Scan scan, size_t index, doir.core.strings.StringId name) {
	foreach (entity; ecrs.context.entities(*scan.store)) {
		if (scan.nameOf(entity) != name) continue;
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, entity);
		if (parent is null) continue;
		auto inputs = ecrs.context.findComponent!(doir.core.components.ast.FunctionInputs)(*scan.store, parent.parent);
		if (inputs is null) continue;
		foreach (parameter; fp.dynarray.slice(inputs.related))
			if (parameter == entity && scan.levelContaining(entity) == index) return true;
	}
	return false;
}

// Whether a parameter of a function type in level `index` is named `name` (R-Param), which the lexical search does not see.
private bool isParameterOf(ref Scan scan, size_t index, doir.core.strings.StringId name) {
	if (!scan.paramHoldingReady && !scan.indexParamHolders()) return scan.isParameterByWalking(index, name);
	const found = fp.hashtable.find(ByHoldingName(), scan.paramHolding, name);
	return found !is null && (found.levels & (1UL << index)) != 0;
}

// Whether the whole dotted `name` resolves inside level `index` from `entity`.
private bool declaredWithinPath(ref Scan scan, ecrs.registry.EntityId entity, size_t index, doir.core.strings.StringId name) {
	const text = doir.core.strings.text(*scan.strings, name);
	ecrs.registry.EntityId at = entity;
	foreach (climb; 0 .. 4096) {
		const parent = ecrs.context.findComponent!(doir.core.components.ast.Parent)(*scan.store, at);
		if (parent is null) return false;
		at = parent.parent;
		if (levelOfRoot(*scan.tower, at) != fp.pointer.notFound && at != scan.tower.levels[index].root) return false;
		ecrs.registry.EntityId[16] merged;
		foreach (block; scan.mergedWith(at, merged))
			if (scan.findPath(block, text).declaration != ecrs.registry.invalidEntity) return true;
		if (at == scan.tower.levels[index].root) return false;
	}
	return false;
}

private bool chooseJitBackend(ref Scan scan) {
	auto chosen = fp.dynarray.slice(scan.tower.jitBackends);
	if (chosen.length == 0) return true;
	size_t selected = chosen[0];
	foreach (candidate; chosen) {
		if (candidate == 0)
			return scan.fail(scan.tower.levels[0].root, "T-Value: compiler.jit_backend cannot select compiler.levels.builtin", "pass a backend level made with compiler.levels.make");
		if (candidate != selected) {
			immutable doir.core.diagnostics.Related[2] related = [
				doir.core.diagnostics.Related([scan.tower.levels[selected].site != ecrs.registry.invalidEntity ? scan.tower.levels[selected].site : scan.tower.levels[selected].root], "first JIT backend"),
				doir.core.diagnostics.Related([scan.tower.levels[candidate].site != ecrs.registry.invalidEntity ? scan.tower.levels[candidate].site : scan.tower.levels[candidate].root], "conflicting JIT backend"),
			];
			return scan.fail(related[1].target, "T-Value: compiler.jit_backend names more than one level", "keep one compiler.jit_backend override per build", related[]);
		}
	}
	scan.tower.jitBackend = selected;
	return true;
}

private bool chooseHost(ref Scan scan) {
	if (!scan.chooseJitBackend()) return false;
	auto targets = fp.dynarray.slice(scan.tower.targets);
	auto hosts = fp.dynarray.slice(scan.tower.hosts);
	foreach (host; hosts) {
		bool isTarget = false;
		foreach (target; targets) isTarget |= target == host;
		if (!isTarget) return scan.fail(scan.tower.levels[host].site != ecrs.registry.invalidEntity ? scan.tower.levels[host].site : scan.tower.levels[host].root, "T-Value: set_host names a level that is not a target", "pass set_host a level that lowers onto compiler.levels.builtin");
	}
	if (targets.length == 1) {
		scan.tower.host = targets[0];
		return true;
	}
	if (targets.length == 0) return true;
	if (scan.tower.bundled) {
		if (hosts.length > 0) {
			immutable hostSite = scan.tower.levels[hosts[0]].site != ecrs.registry.invalidEntity ? scan.tower.levels[hosts[0]].site : scan.tower.levels[hosts[0]].root;
			immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([scan.tower.bundleSite], "bundle declared here")];
			return scan.fail(hostSite, "O-Bundle: a bundled build needs no set_host, since each slice is the host of its own artifact", "remove set_host when using compiler.levels.bundle", related[]);
		}
		foreach (slice; fp.dynarray.slice(scan.tower.bundleSlices)) {
			bool isTarget = false;
			foreach (target; targets) isTarget |= target == slice;
			if (!isTarget)
				return scan.fail(scan.tower.bundleSite, "O-Bundle: every bundle slice must be a target that lowers onto compiler.levels.builtin", "lower each bundled slice onto compiler.levels.builtin");
		}
		immutable bundleRoot = scan.tower.levels[scan.tower.bundleLevel].root;
		if (scan.findPath(bundleRoot, "compiler_impl.write_bundle").declaration == ecrs.registry.invalidEntity)
			return scan.fail(scan.tower.bundleSite, "O-Bundle: bundle level does not declare `compiler_impl.write_bundle`", "define `compiler_impl.write_bundle` in the bundle namespace");
		scan.tower.host = fp.pointer.notFound;
		return true;
	}
	if (hosts.length == 1) {
		scan.tower.host = hosts[0];
		return true;
	}
	doir.core.diagnostics.Related[8] related;
	size_t named = 0;
	foreach (target; targets)
		if (named < related.length) related[named++] = doir.core.diagnostics.Related([scan.tower.levels[target].site], "a target");
	if (hosts.length == 0) return scan.fail(scan.tower.levels[targets[0]].site, "T-Value: this build has several targets and set_host names none, so no target runs the program's root", "mark exactly one target with compiler.levels.set_host", related[0 .. named]);
	return scan.fail(scan.tower.levels[targets[0]].site, "T-Value: set_host names more than one target, and exactly one is the host", "keep one compiler.levels.set_host call", related[0 .. named]);
}

// Searches `target` and every non-builtin level beneath `target` (`T-Device`) for `name`.
private bool targetProvides(ref Scan scan, size_t target, const(char)[] name) {
	if (scan.findPath(scan.tower.levels[target].root, name).declaration != ecrs.registry.invalidEntity) return true;
	const below = scan.tower.levels[target].below;
	foreach (i; 1 .. fp.dynarray.size(scan.tower.levels))
		if ((below & (1UL << i)) != 0 && scan.findPath(scan.tower.levels[i].root, name).declaration != ecrs.registry.invalidEntity)
			return true;
	return false;
}

// Each target std sits over provides sig(std) (`T-Sig`) and sig(std.os) (`OS-Sig`), checked once per target across the target and its `T-Device` lower levels.
private bool signatures(ref Scan scan) {
	if (scan.tower.standard == fp.pointer.notFound) return true;
	immutable checkOs = scan.findPath(scan.tower.levels[scan.tower.standard].root, "std.os").declaration != ecrs.registry.invalidEntity;
	foreach (target; fp.dynarray.slice(scan.tower.targets)) {
		if (!(scan.tower.levels[scan.tower.standard].below & (1UL << target))) continue;
		immutable at = scan.tower.levels[target].site != ecrs.registry.invalidEntity ? scan.tower.levels[target].site : scan.tower.levels[target].root;
		foreach (name; requiredNames)
			if (!scan.targetProvides(target, name) && !scan.failMissing(at, name)) return false;
		if (!scan.targetProvides(target, "machine.u32") && !scan.targetProvides(target, "machine.u64") && !scan.failMissing(at, "machine.u32` or `machine.u64")) return false;
		if (checkOs) {
			foreach (osName; requiredOsNames)
				if (!scan.targetProvides(target, osName) && !scan.failMissingOs(at, osName)) return false;
		}
	}
	return true;
}

private bool failMissing(ref Scan scan, ecrs.registry.EntityId at, const(char)[] name) {
	auto message = fp.string.joined("T-Sig: std sits over this target, and its backend does not provide `", name, "`, which std requires of every target");
	if (message.isNull) return false;
	scope(exit) fp.string.free(message.get);
	return scan.fail(at, fp.string.slice(message.get), "declare it in the backend namespace with the shape reference/machine.doir gives it");
}

private bool failMissingOs(ref Scan scan, ecrs.registry.EntityId at, const(char)[] name) {
	auto message = fp.string.joined("OS-Sig: std.os sits over this target, and its backend does not provide `", name, "`, which std.os requires of every operating system");
	if (message.isNull) return false;
	scope(exit) fp.string.free(message.get);
	return scan.fail(at, fp.string.slice(message.get), "paste an operating system such as os/os.freestanding.doir or os/os.linux.doir matching reference/operating_system.doir");
}

// A bound function a check or pass names is frozen before it runs (L-Bind).
private bool checkBindings(ref Scan scan) {
	foreach (ref check; fp.dynarray.slice(scan.tower.checks)) {
		bool provided = false;
		const text = doir.core.strings.text(*scan.strings, check.name);
		foreach (name; providedNames) provided |= text == name;
		if (provided) continue;
		bool found = false;
		foreach (ref bound; fp.dynarray.slice(scan.tower.bound)) {
			if (bound.name != check.name) continue;
			found = true;
			if (!(scan.tower.levels[check.level].below & (1UL << bound.level))) {
				immutable doir.core.diagnostics.Related[1] related = [doir.core.diagnostics.Related([bound.site], "bound here, in a level not beneath the one it checks")];
				if (!scan.fail(check.site, "L-Bind: this check names a function whose level is not beneath the level it analyses, so it would run before its level freezes", "bind the check in a level beneath the one it analyses", related[])) return false;
			}
		}
		if (!found && !scan.fail(check.site, "L-Sema: this names no check the compiler provides or bind_pass binds", "name a check the compiler provides, such as functionArity, or bind a function under the name with compiler.levels.bind_pass")) return false;
	}
	return true;
}

// `path` relative to the directory of the file at `from`; an owned fp string, null on refusal.
private fp.string.String relativeTo(const(char)[] from, const(char)[] path) {
	size_t end = from.length;
	while (end > 0 && from[end - 1] != '/' && from[end - 1] != '\\') --end;
	fp.string.String joined;
	if (fp.string.concatenate(joined, from[0 .. end]) && fp.string.concatenate(joined, path)) return joined;
	fp.string.free(joined);
	return fp.string.String.init;
}


// --- tests -------------------------------------------------------------------

version(unittest) {
	private struct Fixture {
		ecrs.context.Context store;
		doir.core.strings.Strings strings;
		doir.core.positions.Positions positions;
		doir.core.evaluation.Evaluation evaluation;
		Tower tower;
		ecrs.registry.EntityId builtin;
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) files;
	}

	private void setUp(ref Fixture fixture, const(string)[] texts...) {
		fixture.store = ecrs.context.create();
		fixture.evaluation = doir.core.evaluation.Evaluation(&fixture.store, &fixture.strings, &fixture.positions);
		fixture.builtin = doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, "compiler : namespace = {\n\tlevels : namespace = {\n\t\tbuiltin : level\n\t}\n}\n").get.root;
		foreach (text; texts) assert(fp.dynarray.pushBack(fixture.files, doir.core.parse.parse(fixture.store, fixture.strings, fixture.positions, text).get.root), "the file parses");
	}

	private bool run(ref Fixture fixture) {
		return readTower(fixture.tower, fixture.evaluation, fixture.builtin, fp.dynarray.slice(fixture.files)) && finishTower(fixture.tower, fixture.evaluation);
	}

	private void tearDown(ref Fixture fixture) {
		free(fixture.tower);
		fp.dynarray.free(fixture.files);
		doir.core.evaluation.free(fixture.evaluation);
		doir.core.positions.free(fixture.positions);
		doir.core.strings.free(fixture.strings);
		ecrs.context.free(fixture.store);
	}

	private bool reported(ref Fixture fixture, string text) {
		foreach (ref diagnostic; fp.dynarray.slice(fixture.evaluation.diagnostics))
			if (fp.string.contains(fp.string.slice(diagnostic.message), text)) return true;
		return false;
	}

	private enum string backendsText = "machine_backend : namespace = {\n\tmachine : namespace = {\n\t\tu8 : type = compiler.base_type(e, e)\n\t}\n\tschedule : compiler.pointer_sized = 0\n}\n"
		~ "export targets : namespace = {\n\texport mizu : compiler.level = compiler.levels.make(machine_backend)\n\t_ : compiler.level = compiler.levels.lower_to(mizu, compiler.levels.builtin, machine_backend.schedule)\n"
		~ "\t_ : compiler.level = compiler.levels.lower_to(std.level, mizu, machine_backend.schedule)\n}\n";
	private enum string standardText = "std : namespace = {\n\tu8 : alias = machine.u8\n\texport level : compiler.level = compiler.levels.this_file()\n}\n";
}

@system unittest { // the conventional tower ranks builtin 0, the backends 1, std 2 and the program 3, the backend its target and host (L-Tower, T-Value)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	setUp(fixture, backendsText, standardText, "x : std.u8 = 1\n");
	assert(run(fixture), "the scan runs");
	assert(!fixture.tower.failed, "the conventional tower is well formed");
	immutable backends = levelOfRoot(fixture.tower, fixture.files[0]), standard = levelOfRoot(fixture.tower, fixture.files[1]), program = levelOfRoot(fixture.tower, fixture.files[2]);
	assert(fixture.tower.levels[0].rank == 0, "builtin ranks 0");
	assert(fixture.tower.levels[backends].rank == 1, "the backends file names only builtin");
	assert(fixture.tower.levels[standard].rank == 2, "std lowers onto the backend");
	assert(fixture.tower.levels[program].rank == 3, "the program lowers onto std");
	assert(fp.dynarray.size(fixture.tower.targets) == 1, "one target");
	assert(fixture.tower.levels[fixture.tower.host].kind == LevelKind.namespace, "the backend is the host");
	assert(fixture.tower.levels[program].below & (1UL << fixture.tower.host), "the program sees the backend beneath it");
	size_t[64] buffer;
	auto under = beneath(fixture.tower, program, buffer);
	assert(under.length == 3, "beneath the program: std, the backend and builtin");
	assert(under[0] == standard, "the highest first");
	assert(under[$ - 1] == 0, "builtin last");
}

@system unittest { // a cycle names its levels; an edge out of builtin, a duplicate edge and a make of a value are reported (L-Scan, L-Lower, T-Value)
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, backendsText ~ "_ : compiler.level = compiler.levels.lower_to(targets.mizu, std.level, machine_backend.schedule)\n", standardText);
		assert(run(fixture), "the scan runs");
		assert(fixture.tower.failed, "the cycle fails the tower");
		assert(reported(fixture, "L-Scan: the tower's edges form a cycle"), "the cycle is reported");
		assert(fp.dynarray.size(fixture.evaluation.diagnostics[0].annotations) == 2, "naming both levels on it");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, backendsText ~ "_ : compiler.level = compiler.levels.lower_to(compiler.levels.builtin, targets.mizu, machine_backend.schedule)\n", standardText);
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "L-Lower: builtin is the bottom"), "an edge out of builtin is reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, backendsText ~ "_ : compiler.level = compiler.levels.lower_to(std.level, targets.mizu, machine_backend.schedule)\n", standardText);
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "L-Lower: two edges join the same two levels"), "a duplicate edge is reported");
		assert(fp.dynarray.size(fixture.evaluation.diagnostics[0].annotations) == 1, "annotating the first");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "v : compiler.pointer_sized = 1\nt : compiler.level = compiler.levels.make(v)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "T-Value: make takes a namespace"), "a make of a value is reported");
	}
}

@system unittest { // an aliased make names no level, a make in a body is below level scope, and two backends answering `machine` are ambiguous (L-Scan)
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "b : namespace = {\n\tk : compiler.pointer_sized = 0\n}\nbuild : alias = compiler.levels.make\nt : compiler.level = build(b)\n_ : compiler.level = compiler.levels.lower_to(t, compiler.levels.builtin, b.k)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "L-Scan: this names no level"), "the aliased make is reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "b : namespace = {\n\tk : compiler.pointer_sized = 0\n}\nf : () -> compiler.level = {\n\tt : compiler.level = compiler.levels.make(b)\n}\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "below level scope"), "the make in a body is reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "a_backend : namespace = {\n\tmachine : namespace = {\n\t\tu8 : type = compiler.base_type(e, e)\n\t}\n}\nb_backend : namespace = {\n\tmachine : namespace = {\n\t\tu8 : type = compiler.base_type(e, e)\n\t}\n}\n"
			~ "a : compiler.level = compiler.levels.make(a_backend)\nb : compiler.level = compiler.levels.make(b_backend)\n_ : compiler.level = compiler.levels.lower_to(a, compiler.levels.builtin, a_backend)\n_ : compiler.level = compiler.levels.lower_to(b, compiler.levels.builtin, b_backend)\n_ : compiler.level = compiler.levels.set_host(a)\n",
			"x : machine.u8 = 1\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "L-Scan: two levels both answer this name"), "the ambiguous implicit edge is reported");
		assert(fp.dynarray.size(fixture.evaluation.diagnostics[0].annotations) == 2, "annotating both levels");
	}
}

@system unittest { // with two targets exactly one is the host; a check on builtin, and a bind_pass of a provided name, are reported (T-Value, L-Sema, L-Bind)
	enum two = "a_backend : namespace = {\n\tk : compiler.pointer_sized = 0\n}\nb_backend : namespace = {\n\tk : compiler.pointer_sized = 0\n}\n"
		~ "a : compiler.level = compiler.levels.make(a_backend)\nb : compiler.level = compiler.levels.make(b_backend)\n_ : compiler.level = compiler.levels.lower_to(a, compiler.levels.builtin, a_backend.k)\n_ : compiler.level = compiler.levels.lower_to(b, compiler.levels.builtin, b_backend.k)\n";
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two);
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "set_host names none"), "no host is reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two ~ "_ : compiler.level = compiler.levels.set_host(a)\n_ : compiler.level = compiler.levels.set_host(b)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "more than one target"), "two hosts are reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two ~ "_ : compiler.level = compiler.levels.set_host(b)\n");
		assert(run(fixture), "the scan runs");
		assert(!fixture.tower.failed, "one host is well formed");
		assert(fixture.tower.host == levelOfRoot(fixture.tower, fixture.files[0]) + 2, "set_host chooses b");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, "n : compiler.byte_pointer = \"functionArity\"\n_ : compiler.level = compiler.levels.check(compiler.levels.builtin, n)\nf : (e: compiler.pointer_sized) -> compiler.pointer_sized = {\n}\n_ : compiler.level = compiler.levels.bind_pass(f, n)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "builtin cannot be given a check"), "the check on builtin is reported");
		assert(reported(fixture, "a check or pass the compiler provides"), "the provided name is reported");
	}
}

@system unittest { // descentPath orders edges top-down from program through intermediate levels and target onto builtin (L-Lower)
	Fixture fixture;
	scope(exit) tearDown(fixture);
	enum dslText = "dsl : namespace = {\n\tsched : compiler.byte_pointer = \"\"\n\tadd_ten : (x: std.u8) -> std.u8\n}\n"
		~ "dsl_level : compiler.level = compiler.levels.make(dsl)\n"
		~ "prog_level : compiler.level = compiler.levels.this_file()\n"
		~ "_ : compiler.level = compiler.levels.lower_to(prog_level, dsl_level, dsl.sched)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(dsl_level, std.level, dsl.sched)\n";
	setUp(fixture, backendsText, standardText, dslText ~ "y : std.u8 = dsl.add_ten(1)\n");
	assert(run(fixture), "the scan runs");
	assert(!fixture.tower.failed, "a three-hop tower is well formed");
	immutable programLevel = levelOfRoot(fixture.tower, fixture.files[2]);
	fp.dynarray.DynamicArray!size_t path;
	scope(exit) fp.dynarray.free(path);
	assert(descentPath(fixture.tower, programLevel, fixture.tower.host, path), "descentPath succeeds");
	const edges = fp.dynarray.slice(path);
	assert(edges.length == 4, "four edges: program -> dsl_level -> std -> target -> builtin");
	assert(fixture.tower.edges[edges[0]].from == programLevel, "starts at program level");
	assert(fixture.tower.edges[edges[$ - 1]].from == fixture.tower.host, "ends at host target");
	assert(fixture.tower.edges[edges[$ - 1]].to == 0, "reaches builtin");
}

@system unittest { // compiler.jit_backend records one valid level override and rejects builtin or conflicting calls
	enum two = "a_backend : namespace = {\n\tk : compiler.pointer_sized = 0\n}\nb_backend : namespace = {\n\tk : compiler.pointer_sized = 0\n}\n"
		~ "a : compiler.level = compiler.levels.make(a_backend)\nb : compiler.level = compiler.levels.make(b_backend)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(a, compiler.levels.builtin, a_backend.k)\n"
		~ "_ : compiler.level = compiler.levels.lower_to(b, compiler.levels.builtin, b_backend.k)\n"
		~ "_ : compiler.level = compiler.levels.set_host(a)\n";
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two ~ "_ : compiler.level = compiler.jit_backend(b)\n");
		assert(run(fixture), "the scan runs");
		assert(!fixture.tower.failed, "a single jit_backend override is well formed");
		assert(fixture.tower.jitBackend == levelOfRoot(fixture.tower, fixture.files[0]) + 2, "jit_backend selects b");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two ~ "_ : compiler.level = compiler.jit_backend(a)\n_ : compiler.level = compiler.jit_backend(b)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "more than one level"), "conflicting jit_backend levels are reported");
	}
	{
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, two ~ "_ : compiler.level = compiler.jit_backend(compiler.levels.builtin)\n");
		assert(run(fixture), "the scan runs");
		assert(reported(fixture, "cannot select compiler.levels.builtin"), "builtin jit_backend is reported");
	}
}

@system unittest { // a refused allocation is a refusal, never a wrong tower
	foreach (limit; 0 .. 48) {
		Fixture fixture;
		scope(exit) tearDown(fixture);
		setUp(fixture, backendsText, standardText, "x : std.u8 = 1\n");
		auto previous = fp.testing.limitAllocations(limit);
		immutable ran = run(fixture);
		fp.testing.restoreAllocator(previous);
		if (ran && !fixture.evaluation.refused) assert(!fixture.tower.failed, "a tower that was read is well formed");
	}
}
